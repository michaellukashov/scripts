#!/usr/bin/env python3
"""Git repository management helpers.

Provides utilities for:
- Fetching updates from git repositories
- Managing git remotes
- Generating commit messages
- Updating file timestamps based on git history

Usage:
    python githelpers.py -vv -j4 --allow-destructive-recovery fetch <dirs...>
    python githelpers.py msg <path>
    python githelpers.py rmdead <path>
"""

from __future__ import annotations

import argparse
import concurrent.futures
import contextlib
import enum
import io
import json
import os
import re
import shlex
import shutil
import signal
import stat
import subprocess
import sys
import threading
import time
from collections.abc import Iterable

from dataclasses import dataclass, field
from functools import lru_cache
from pathlib import Path
from typing import Any, Union

from loguru import logger

# Drop loguru's default colorized stderr sink at import time: any log line
# emitted before setup_logging() (importing scripts, pytest, JobLimiter init)
# would otherwise go to it, and non-ANSI consoles render its ESC bytes as
# garbage glyphs. setup_logging() installs the real sinks.
logger.remove()


def _nonempty_lines(lines: str | Iterable[str]) -> list[str]:
    """Return stripped, non-empty lines while preserving input order."""
    source = lines.splitlines() if isinstance(lines, str) else lines
    return [line.strip() for line in source if line.strip()]


def _unique_in_order(items: Iterable[str]) -> list[str]:
    """Return unique strings in their first-seen order."""
    return list(dict.fromkeys(items))


def _joined_output(lines: str | Iterable[str]) -> str:
    """Join non-empty output lines into one displayable cause string."""
    return " ".join(_nonempty_lines(lines))


_CONSOLE_ESCAPES: dict[int, str] = {
    0x07: "\\a",
    0x08: "\\b",
    0x09: "\\t",
    0x0A: "\\n",
    0x0B: "\\v",
    0x0C: "\\f",
    0x0D: "\\r",
    0x1B: "\\e",
}
_CONSOLE_ESCAPES.update(
    {code: f"\\x{code:02x}" for code in range(0x20) if code not in _CONSOLE_ESCAPES}
)
_CONSOLE_ESCAPES.update({code: f"\\x{code:02x}" for code in range(0x7F, 0xA0)})


def _console_safe(text: str) -> str:
    """Escape control characters that render as garbage on Windows consoles.

    cp866-family consoles paint raw C0/C1 bytes as glyph cells (LF shows as
    "◙", ESC as arrow garbage). Captured git output reaches the console
    through log records and the fetch report; ``_nonempty_lines`` already
    strips line ends, this catches the rest (ESC color sequences from a
    color-forcing git config, BEL, embedded CR/LF inside one record).
    """
    return text.translate(_CONSOLE_ESCAPES)


# ENABLE_PROCESSED_OUTPUT | ENABLE_WRAP_AT_EOL_OUTPUT: the console-mode bits
# that make "\r\n" move the cursor instead of landing in the buffer as
# literal cp866 glyph cells ("♪◙").
_CONSOLE_LINE_MODE = 0x0001 | 0x0002

_k32: Any = None
_console_out_handle: int | None = None
_console_handle_checked = False


def _get_console_out_handle() -> int | None:
    """Open ``CONOUT$`` once; None when the process has no console."""
    global _k32, _console_out_handle, _console_handle_checked
    if not _console_handle_checked:
        _console_handle_checked = True
        try:
            import ctypes

            k32 = ctypes.WinDLL("kernel32", use_last_error=True)
            k32.CreateFileW.restype = ctypes.c_void_p
            k32.CreateFileW.argtypes = [
                ctypes.c_wchar_p,
                ctypes.c_uint,
                ctypes.c_uint,
                ctypes.c_void_p,
                ctypes.c_uint,
                ctypes.c_uint,
                ctypes.c_void_p,
            ]
            handle = k32.CreateFileW(
                "CONOUT$", 0x80000000 | 0x40000000, 3, None, 3, 0, None
            )
            if handle and handle != -1:
                _k32 = k32
                _console_out_handle = handle
        except Exception:
            pass  # no console (redirected, pytest, non-Windows): guard is a no-op
    return _console_out_handle


def _restore_console_line_mode() -> None:
    """Re-assert the line-mode bits on the console screen buffer.

    Something in the Far/ConEmu stack occasionally clears these bits mid-run
    (observed 01.11.2026 15:02 in a ``-vvv touch`` run). While they are
    clear, conhost stores every ``"\\r\\n"`` as literal glyph cells instead
    of moving the cursor, so records run together on one row and later
    writes leave orphaned tail fragments. One GetConsoleMode per record;
    SetConsoleMode fires only when a bit is actually missing.
    """
    handle = _get_console_out_handle()
    if handle is None or _k32 is None:
        return
    import ctypes

    mode = ctypes.c_uint()
    if not _k32.GetConsoleMode(handle, ctypes.byref(mode)):
        return
    if mode.value & _CONSOLE_LINE_MODE != _CONSOLE_LINE_MODE:
        _k32.SetConsoleMode(handle, mode.value | _CONSOLE_LINE_MODE)


def _truncate_lines(lines: list[str], limit: int = 15) -> list[str]:
    """Cap failure-report output, keeping the leading error context."""
    if len(lines) <= limit:
        return lines
    return lines[:limit] + [f"... ({len(lines) - limit} more lines)"]


def _repo_name_from_url(url: str) -> str:
    """Extract the repository name from a git remote URL."""
    name = re.split(r"[/:]", url.rstrip("/"))[-1]
    return name[:-4] if name.endswith(".git") else name


def validate_safe_path(path: str) -> bool:
    """Validate a path without restricting explicit absolute fetch roots."""
    if not path or not isinstance(path, str) or "\x00" in path:
        return False

    try:
        resolved_path = os.path.realpath(os.path.abspath(path))
        if os.path.isabs(path):
            return True

        # Relative paths may not escape the current working tree, including via
        # symlinks or junctions.
        cwd = os.path.realpath(os.getcwd())
        return os.path.commonpath(
            [os.path.normcase(cwd), os.path.normcase(resolved_path)]
        ) == os.path.normcase(cwd)
    except (OSError, ValueError):
        return False


def validate_git_remote_name(remote: str) -> bool:
    """Validate git remote name to prevent injection."""
    if not remote or not isinstance(remote, str):
        return False

    # Check length first for all names
    if len(remote) > 50:
        return False

    # Git remote names should be alphanumeric with underscores and hyphens
    return bool(re.match(r"^[a-zA-Z0-9_-]+$", remote))


def get_program_name() -> str:
    """Get the program name, resolving at runtime."""
    return os.getenv("GIT_HELPERS_NAME", sys.argv[0] or "gh")


@dataclass
class Config:
    """Configuration settings for git helpers."""

    verbosity: int = 0
    dry_run: bool = False
    jobs: int = 4  # Number of parallel workers
    git_timeout: float = 3000.0
    fetch_timeout: float = 3000.0  # Max time for fetch operation
    allow_destructive_recovery: bool = False

    def __post_init__(self) -> None:
        """Validate configuration values."""
        if self.jobs < 1:
            raise ValueError("jobs must be at least 1")
        if self.git_timeout <= 0:
            raise ValueError("git_timeout must be positive")
        if self.fetch_timeout <= 0:
            raise ValueError("fetch_timeout must be positive")


# Global config instance
config = Config()


class JobLimiter:
    """Restricts the global count of concurrent git processes to ``max_jobs``.

    Three mechanisms work together:

    1. **BoundedSemaphore** — gates subprocess launch to ``max_jobs`` slots.
    2. **ThreadPoolExecutor** — limits concurrent ``pull_and_update`` calls
       to ``max_jobs`` threads.
    3. **Thread-local depth tracking** — ``pull_and_update`` acquires a slot
       for its entire duration via the ``slot()`` context manager.  Inner
       ``execute_git_command`` calls see ``depth > 0`` and skip acquire/release.

    Runtime invariant: semaphore capacity == executor workers == max_jobs.
    """

    def __init__(self, max_jobs: int) -> None:
        self.max_jobs = max(1, int(max_jobs))
        self._semaphore = threading.BoundedSemaphore(value=self.max_jobs)
        self._executor = concurrent.futures.ThreadPoolExecutor(
            max_workers=self.max_jobs
        )
        self._slot_depth = threading.local()
        self._shutdown_lock = threading.Lock()
        self._shutdown_started = False
        # Live git-process accounting (verifies the max_jobs cap at runtime).
        self._process_lock = threading.Lock()
        self.active_processes = 0
        self.peak_processes = 0

        sem_value = getattr(self._semaphore, "_value", None)
        exec_workers = getattr(self._executor, "_max_workers", None)
        if sem_value is not None and exec_workers is not None:
            assert sem_value == exec_workers == self.max_jobs, (
                f"JobLimiter invariant violated: semaphore ({sem_value}) != "
                f"executor ({exec_workers}) != max_jobs ({self.max_jobs})"
            )
        logger.debug(
            f"JobLimiter initialized: {self.max_jobs} jobs, "
            f"semaphore={self.max_jobs} slots"
        )


    @property
    def slot_depth(self) -> int:
        """Current per-thread slot depth (0 = no slot held)."""
        return getattr(self._slot_depth, "depth", 0)

    @slot_depth.setter
    def slot_depth(self, value: int) -> None:
        self._slot_depth.depth = value

    def acquire_slot(self) -> bool:
        """Acquire a global process slot, polling for shutdown."""
        while not is_shutdown_requested():
            if self._semaphore.acquire(timeout=0.2):
                logger.debug(f"Slot acquired: {self.max_jobs} max")
                return True
        return False

    def release_slot(self) -> None:
        """Release a previously acquired global process slot."""
        self._semaphore.release()
        logger.debug(f"Slot released: {self.max_jobs} max")

    def holds_slot(self) -> bool:
        """Check if the current thread already holds a slot (depth > 0)."""
        return getattr(self._slot_depth, "depth", 0) > 0

    @contextlib.contextmanager
    def git_process(self):
        """Count one live git subprocess and guard the max_jobs cap.

        Incremented around each git subprocess launch. Because every worker
        holds exactly one slot and runs its git commands sequentially, the
        live count can never exceed ``max_jobs``; a broken slot discipline
        raises RuntimeError (an assert would be stripped by ``python -O``),
        and the counter is always restored so one trip cannot corrupt
        the accounting.
        """
        with self._process_lock:
            self.active_processes += 1
            self.peak_processes = max(self.peak_processes, self.active_processes)
            live = self.active_processes
        try:
            if live > self.max_jobs:
                raise RuntimeError(
                    f"concurrent git processes ({live}) "
                    f"exceed max_jobs ({self.max_jobs})"
                )
            yield
        finally:
            with self._process_lock:
                self.active_processes -= 1

    @contextlib.contextmanager
    def slot(self):
        """Context manager: acquire slot, increment depth, yield, release.

        Usage::

            with _job_limiter.slot():
                # all execute_git_command calls inside skip acquire/release
                pull_and_update_inner(path, fetch_root)

        Does nothing (yields without acquiring) if shutdown prevents acquisition.
        """
        if not self.acquire_slot():
            yield
            return
        self.slot_depth = self.slot_depth + 1
        try:
            yield
        finally:
            self.slot_depth = self.slot_depth - 1
            self.release_slot()

    def submit(self, fn, *args, **kwargs):
        """Submit a callable to the shared thread pool executor."""
        return self._executor.submit(fn, *args, **kwargs)

    def shutdown(self) -> None:
        """Shut down the executor at most once, waiting for active tasks."""
        with self._shutdown_lock:
            if self._shutdown_started:
                return
            self._shutdown_started = True
        self._executor.shutdown(wait=True, cancel_futures=True)
        logger.debug("JobLimiter executor shut down")

# Global job limiter (initialized in main)
_job_limiter: JobLimiter | None = None

_job_limiter_cleanup_lock = threading.Lock()


def _shutdown_job_limiter(expected: JobLimiter | None = None) -> None:
    """Shut down the active limiter once and clear the global reference."""
    global _job_limiter
    with _job_limiter_cleanup_lock:
        limiter = _job_limiter
        if limiter is None:
            return
        if expected is not None and limiter is not expected:
            logger.debug("Skipping stale job limiter cleanup callback")
            return
        limiter.shutdown()
        if _job_limiter is limiter:
            _job_limiter = None

# Global shutdown flag (set on Ctrl-C)
_shutdown_event = threading.Event()

def request_shutdown() -> None:
    """Request graceful shutdown across all worker threads."""
    _shutdown_event.set()


def is_shutdown_requested() -> bool:
    """Check if shutdown was requested."""
    return _shutdown_event.is_set()


def is_fetch_timeout_reached(start_time: float, timeout: float) -> bool:
    """Check if fetch timeout has been reached.

    Args:
        start_time: The start time of the fetch operation.
        timeout: Maximum elapsed time in seconds before timeout.

    Returns:
        True if timeout has been reached, False otherwise.
    """
    return (time.time() - start_time) >= timeout


def _has_fetch_timed_out(fetch_start_time: float | None) -> bool:
    """Return True if a fetch with this start_time has exceeded fetch_timeout.

    A None start_time means no timeout check is performed (returns False).
    """
    return (
        fetch_start_time is not None
        and is_fetch_timeout_reached(fetch_start_time, config.fetch_timeout)
    )


def _should_continue_fetch(fetch_start_time: float | None) -> bool:
    """Return True if a fetch loop iteration should proceed.

    Returns False if shutdown was requested or the fetch has timed out.
    """
    return not is_shutdown_requested() and not _has_fetch_timed_out(fetch_start_time)


def _terminate_process(process: subprocess.Popen, cwd: str | None = None) -> None:
    """Terminate a subprocess and its children.

    On Windows, uses ``taskkill /T /F`` to kill the entire process tree.
    On Unix, uses ``terminate()`` (SIGTERM) then ``kill()`` (SIGKILL).
    After termination, cleans up stale .git lock files if ``cwd`` is provided.
    """
    if process.poll() is not None:
        return

    if sys.platform == "win32":
        pid = process.pid
        try:
            subprocess.run(
                ["taskkill", "/T", "/F", "/PID", str(pid)],
                capture_output=True, text=True,
                encoding="utf-8", errors="replace", timeout=5,
            )
            logger.debug(f"taskkill /T /F /PID {pid}")
        except Exception as e:
            logger.warning(f"taskkill failed for PID {pid}: {e}")
            with contextlib.suppress(Exception):
                process.kill()
        with contextlib.suppress(Exception):
            process.wait(timeout=3)
    else:
        try:
            process.terminate()
            process.wait(timeout=2)
        except Exception:
            with contextlib.suppress(Exception):
                process.kill()

    if cwd:
        _cleanup_git_locks(cwd)


def _remove_readonly(func, path: str, _exc_info) -> None:
    """``shutil.rmtree`` onexc callback: clear the read-only bit and retry."""
    os.chmod(path, stat.S_IWRITE)
    func(path)


def _cleanup_git_locks(cwd: str | None) -> None:
    """Remove stale .git lock files after a forced process kill.

    When a git process is killed mid-operation, it may leave behind lock
    files (index.lock, HEAD.lock, packed-refs.lock, etc.) that block
    subsequent git commands. This function removes them defensively.

    Args:
        cwd: Working directory of the killed process. The .git directory
            is searched starting from here, walking up to the repo root.
    """
    if not cwd:
        return

    current = os.path.abspath(cwd)
    for _ in range(20):
        git_path = os.path.join(current, ".git")
        if os.path.isdir(git_path) or os.path.isfile(git_path):
            lock_count = 0
            try:
                for entry in os.scandir(git_path):
                    if entry.name.endswith(".lock") and entry.is_file():
                        try:
                            os.remove(entry.path)
                            lock_count += 1
                            logger.debug(f"Removed stale lock: {entry.path}")
                        except OSError:
                            pass  # lock still held — skip silently
            except OSError:
                pass
            if lock_count > 0:
                logger.info(f"Cleaned up {lock_count} stale lock file(s) in {git_path}")
            return

        parent = os.path.dirname(current)
        if parent == current:
            break
        current = parent




def execute_shell_command(
    cmd: str, cwd: str | None = None, log_errors: bool = True
) -> tuple[list[str], int]:
    """Execute a shell command and return its output and return code.

    Args:
        cmd: Command to execute.
        cwd: Working directory for the command.

    Returns:
        Tuple of (output lines, return code). The call blocks until the
        process completes, except when shutdown is requested (returns
        ([], 130)) or an exception is raised (returns ([], -1)).
    """

    if config.dry_run:
        logger.info(f"[DRY RUN] {cmd}")
        return [], 0

    # Security validation
    if not cmd or not isinstance(cmd, str):
        logger.error(f"Invalid command: {cmd}")
        return [], -1

    # Canary for accidental shell interpretation; commands run through
    # shlex.split + shell=False, so these are literal argv characters.
    # Only NTFS-illegal filename chars are kept: filename-legal metachars
    # ($ ; & `) would false-positive reject legit paths, as parens did.
    dangerous_chars = [">", "<", "|"]
    if any(char in cmd for char in dangerous_chars):
        logger.error(f"Command contains dangerous characters: {cmd}")
        return [], -1

    process: subprocess.Popen | None = None
    path_display = cwd or "current directory"
    try:
        env = {
            **os.environ,
            "GIT_TERMINAL_PROMPT": "0",
            "GIT_ASKPASS": "",
            "GCM_INTERACTIVE": "never",
            # Abort HTTP transfers stalled under 1 KB/s for 30s — otherwise a
            # blackholed host burns the whole per-command timeout.
            "GIT_HTTP_LOW_SPEED_LIMIT": "1000",
            "GIT_HTTP_LOW_SPEED_TIME": "30",
        }
        process = subprocess.Popen(
            shlex.split(cmd),
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            cwd=cwd,
            text=True,
            encoding="utf-8",
            errors="replace",
            env=env,
            shell=False,
        )

        command_start = time.monotonic()
        communications_timeout = 0.5
        try:
            while True:
                try:
                    stdout_text, _ = process.communicate(timeout=communications_timeout)
                    output = stdout_text.splitlines(keepends=True) if stdout_text else []
                    if process.returncode != 0 and log_errors:
                        # One log record per failure: embedded newlines make
                        # the console render the message as multiple broken
                        # lines (URL fragments reorder mid-line).
                        # Plumbing flags (credential/submodule config) add
                        # ~55 chars of noise to every logged command; log
                        # the meaningful command only.
                        display_cmd = cmd.replace(
                            "-c credential.askPass=false ", ""
                        ).replace("-c submodule.recurse=false ", "")
                        error_msg = _joined_output(output) or "no output"
                        logger.error(f"{path_display}: {display_cmd}: {error_msg}")
                    return output, process.returncode
                except subprocess.TimeoutExpired:
                    if is_shutdown_requested():
                        _terminate_process(process, cwd)
                        return [], 130
                    if time.monotonic() - command_start >= config.git_timeout:
                        logger.error(
                            f"{path_display}: command timed out after "
                            f"{config.git_timeout:.1f}s: {cmd}"
                        )
                        _terminate_process(process, cwd)
                        return [], 124
        except (KeyboardInterrupt, Exception):
            if process.poll() is None:
                _terminate_process(process, cwd)
            raise
    except Exception as e:
        logger.error(f"{path_display}: {cmd}: {e}")
        return [], -1


def execute_git_command(
    path: str, args: str, log_errors: bool = True
) -> tuple[list[str], int]:
    """Execute a Git command in the specified directory.

    If the current thread already holds a slot (via ``_job_limiter.holds_slot()``),
    acquisition is skipped — this lets ``pull_and_update`` hold one slot for
    its entire duration while its helper functions run without competing
    for additional slots.

    Args:
        path: Directory where the Git command will be executed.
        args: Git command arguments.

    Returns:
        Tuple of (output lines, return code).
    """
    if is_shutdown_requested():
        return [], 130

    # Capture the limiter once: acquire/release must pair on the same instance
    # even if the global is swapped or cleared mid-command.
    limiter = _job_limiter
    need_slot = limiter is not None and not limiter.holds_slot()

    if need_slot and not limiter.acquire_slot():
        return [], 130

    try:
        if not validate_safe_path(path):
            logger.error(f"Invalid path provided: {path}")
            return [], -1

        if config.verbosity >= 3:
            logger.debug(f"git {args} [cwd={os.path.abspath(path)}]")

        git_cmd = f"git -c credential.askPass=false {args}"
        cwd = os.path.abspath(path)
        if limiter is None:
            return execute_shell_command(git_cmd, cwd=cwd, log_errors=log_errors)
        with limiter.git_process():
            return execute_shell_command(git_cmd, cwd=cwd, log_errors=log_errors)
    finally:
        if need_slot and limiter is not None:
            limiter.release_slot()


def get_first_git_output_line(path: str, git_cmd: str) -> str:
    """Execute git command and return first output line or empty string.

    Args:
        path: Path to Git repository.
        git_cmd: Git command to execute.

    Returns:
        First output line stripped, or empty string on error.
    """
    output, return_code = execute_git_command(path, git_cmd)
    return output[0].strip() if return_code == 0 and output else ""


def get_current_branch(path: str) -> str:
    """Get the current branch name for the Git repository at the specified path.

    Args:
        path: Path to the Git repository.

    Returns:
        Current branch name or empty string if not found.
    """
    return get_first_git_output_line(path, "rev-parse --abbrev-ref HEAD")


def get_head_commit_hash(path: str) -> str:
    """Get the current HEAD commit hash for the Git repository at the specified path.

    Args:
        path: Path to the Git repository.

    Returns:
        HEAD commit hash or empty string if not found.
    """
    return get_first_git_output_line(path, "rev-parse HEAD")


def list_remotes(path: str) -> list[str]:
    """Get the list of remote repositories for the Git repository at the specified path.

    Args:
        path: Path to the Git repository.

    Returns:
        List of remote repository names.
    """
    output, return_code = execute_git_command(path, "remote")
    return _nonempty_lines(output) if return_code == 0 else []


def get_remote_branches(path: str, remote: str) -> list[str]:
    """Get the list of branches for a specific remote in the Git repository.

    Uses local tracking refs (refs/remotes/<remote>/) which are updated after fetch/pull.

    Args:
        path: Path to the Git repository.
        remote: Remote name.

    Returns:
        List of branch names for the specified remote.
    """
    # Use git branch -r to get remote tracking branches (simpler, no % format)
    if not validate_git_remote_name(remote):
        return []

    output, return_code = execute_git_command(path, "branch -r")

    if return_code != 0 or not output:
        return []

    # Parse branch names - filter to this remote only
    prefix = f"{remote}/"
    branches = []
    for line in _nonempty_lines(output):
        # Skip HEAD lines and error lines
        if line.startswith("fatal") or line.startswith("error") or "HEAD" in line:
            continue
        # Filter to our remote
        if line.startswith(prefix):
            branch_name = line[len(prefix):].strip()
            if branch_name and not branch_name.startswith("HEAD"):
                branches.append(branch_name)

    return _unique_in_order(branches)


def get_remote_tags(path: str, remote: str) -> list[str]:
    """Get the list of tags for a specific remote in the Git repository.

    Uses ls-remote to query the remote directly (not local cache).
    This ensures we get the current state after fetch/pull.

    Args:
        path: Path to the Git repository.
        remote: Remote name.

    Returns:
        List of tag names for the specified remote.
    """
    output, return_code = execute_git_command(
        path,
        f"ls-remote --tags {shlex.quote(remote)}",
        log_errors=False,  # dead remote is handled by recovery, not this probe
    )
    if return_code != 0 or not output:
        return []

    # Parse tag names from ls-remote output
    # Format: <hash>\trefs/tags/<tagname>
    tags = []
    for line in _nonempty_lines(output):
        # Skip lines without refs/tags/
        if "refs/tags/" not in line:
            continue
        # Extract tag name after refs/tags/
        parts = line.split("refs/tags/")
        if len(parts) > 1:
            tag_name = parts[1].strip()
            # Remove ^{} suffix for dereferenced tags
            if tag_name.endswith("^{}"):
                tag_name = tag_name[:-3]
            if tag_name:
                tags.append(tag_name)

    return _unique_in_order(tags)


def get_branch_remote(path: str, branch: str) -> str | None:
    """Get the remote that the given branch tracks using git config.

    Args:
        path: Path to the Git repository.
        branch: Branch name (e.g., 'lmv/dev').

    Returns:
        Remote name (e.g., 'lmv') or None if not found.
    """
    # Use git config to get the remote for this branch
    # This handles branch names with slashes like "lmv/dev"
    output, return_code = execute_git_command(
        path,
        f"config branch.{branch}.remote",
        log_errors=False,  # rc=1 just means the branch tracks nothing
    )
    if return_code == 0 and output and output[0].strip():
        return output[0].strip()
    return None


def get_remote_url(path: str, remote: str) -> str:
    """Get the URL of a git remote.

    Args:
        path: Path to the Git repository.
        remote: Remote name.

    Returns:
        Remote URL or empty string if not found.
    """
    output, return_code = execute_git_command(
        path, f"remote get-url {remote}"
    )
    if return_code == 0 and output:
        return output[0].strip()
    return ""


def get_system_temp_dir() -> str:
    """Get the system temporary directory."""
    return (
        os.getenv("TEMP")
        or os.getenv("TMP")
        or ("/tmp" if sys.platform != "win32" else "C:/")
    )


_CONSOLE_IO_TYPE = getattr(io, "_WindowsConsoleIO", None)


def _is_windows_console_stream(stream: object) -> bool:
    """Return True only for a real Win32 console output handle.

    A console consumes CRLF natively.  A pseudo-terminal (msys/mintty, WSL
    interop, a CI pty) reports ``isatty() == True`` but forwards raw bytes, so
    a CR written there reaches the terminal as a control glyph — under an
    ONLCR pty a CRLF becomes ``\\r\\r\\n``.  The console is distinguishable by
    its buffer type, not by ``isatty()``.
    """
    buffer = getattr(stream, "buffer", None)
    return _CONSOLE_IO_TYPE is not None and isinstance(buffer, _CONSOLE_IO_TYPE)


def configure_stdout_newlines() -> None:
    """Force LF line endings on stdout/stderr everywhere but a Win32 console.

    Text-mode writes translate ``\\n`` to ``os.linesep`` unless the stream is
    reconfigured with ``newline="\\n"``.  Redirected output (a file, a pipe)
    and pseudo-terminals are consumed by another tool or terminal, so they
    stay LF and never show a stray CR glyph.  A real Win32 console is the
    exception: it needs CRLF to return the cursor to column zero.
    """
    for stream in (sys.stdout, sys.stderr):
        reconfigure = getattr(stream, "reconfigure", None)
        if reconfigure is None:
            continue  # a replaced stream (pytest capture) may not support it
        try:
            if not _is_windows_console_stream(stream):
                reconfigure(newline="\n")
        except (OSError, ValueError, TypeError):
            pass  # closed or detached stream: keep the platform default


def _write_console_line(message: str) -> None:
    """Console loguru sink: escape control chars, keep one line per record.

    Loguru delivers the formatted record with a trailing newline; everything
    before it goes through ``_console_safe`` so embedded CR/LF or ESC bytes
    from git output can never reach the terminal as raw control bytes. The
    mode guard runs first: a cleared ``ENABLE_PROCESSED_OUTPUT`` would turn
    this record's own line ending into glyph cells.
    """
    _restore_console_line_mode()
    body = message[:-1] if message.endswith("\n") else message
    sys.stdout.write(_console_safe(body) + "\n")
    sys.stdout.flush()


def setup_logging() -> None:
    """Configure logging based on verbosity settings."""
    temp_dir = get_system_temp_dir()
    log_file_path = os.path.join(temp_dir, "githelpers.log")

    logger.remove()

    # Log markers (start/end time) always go to file regardless of level
    logger_format = "{time:DD.MM.YYYY HH:mm:ss} | {level: <7} | {line: >4} | {message}"

    # Always log errors to file
    # newline="\n": loguru forwards this to open(), so the log stays LF-only
    # instead of taking the platform default (CRLF on Windows).
    logger.add(
        log_file_path,
        rotation="100 KB",
        retention="7 days",
        level="ERROR",
        format=logger_format,
        newline="\n",
    )

    # Add stdout logging for verbosity >= 1
    if config.verbosity >= 1:
        # DEBUG level (-vvv) shows git commands
        log_level = "DEBUG" if config.verbosity >= 3 else "INFO"
        logger.add(
            _write_console_line,
            level=log_level,
            format=logger_format,
            # Never colorize the console sink: a TTY is not proof of ANSI
            # support (classic Windows consoles in the cp866 family render
            # the ESC sequences as garbage glyphs like ♪◙ even when
            # colorize=None auto-detects "terminal" and turns color on).
            colorize=False,
        )

    # Write start time marker directly to file (always, regardless of level)
    _write_log_marker(log_file_path, "start")


def _write_log_marker(log_file_path: str, marker_type: str) -> None:
    """Write start/end marker directly to log file.

    Args:
        log_file_path: Path to the log file.
        marker_type: 'start' or 'end'.
    """
    try:
        with open(log_file_path, "a", encoding="utf-8", newline="\n") as f:
            f.write(
                f"============ {time.strftime('%d.%m.%Y %H:%M:%S')} | {marker_type} ============\n"
            )
    except Exception:
        pass  # Silently ignore file write errors




# Pre-compiled regex patterns for git status parsing
STATUS_PATTERNS = {
    "changed": re.compile(r"^\s+modified:\s+(.*)$"),
    "renamed": re.compile(r"^\s+renamed:\s+(.*)$"),
    "added": re.compile(r"^\s+new\sfile:\s+(.*)$"),
    "deleted": re.compile(r"^\s+deleted:\s+(.*)$"),
}

# Directories to skip during directory tree traversal
_SKIP_DIRS = {
    ".git", "node_modules", "__pycache__",
    ".venv", "venv", "build", "dist",
}


def get_status_summary(path: str) -> str:
    """Get a summary message of the current git status.

    Args:
        path: Path to Git repository.

    Returns:
        Summary string of git status changes.
    """
    output, _ = execute_git_command(path, "status")
    status = {"changed": [], "renamed": [], "added": [], "deleted": []}

    for line in output:
        for key, pattern in STATUS_PATTERNS.items():
            if match := pattern.match(line):
                status[key].append(match.group(1))

    parts = []
    for status_type, files_list in status.items():
        if files_list:
            parts.append(f"{status_type}: {' '.join(files_list)}")
    return " ".join(parts).strip()


@lru_cache(maxsize=512)
def find_git_repository_root(path: str) -> str:
    """Find the root directory of a Git repository.

    Args:
        path: Starting path to search from.

    Returns:
        Git repository root directory or empty string if not found.
    """
    # Validate path
    if not validate_safe_path(path):
        return ""

    abs_path = os.path.abspath(path)

    if os.path.isdir(abs_path):
        git_path = os.path.join(abs_path, ".git")
        if os.path.isdir(git_path) or os.path.isfile(git_path):
            return abs_path

        parent = os.path.dirname(abs_path)
        if len(parent) > 3 and parent != abs_path:
            result = find_git_repository_root(parent)
            if result:
                return result

    return ""


def generate_commit_message(path: str) -> None:
    """Generate a commit message file based on git status.

    Args:
        path: Path to generate commit message for.
    """
    root = find_git_repository_root(path)
    if not root:
        logger.error(f"Not a git repo: {path}")
        return

    temp_file_path = os.path.join(get_system_temp_dir(), "COMMITMESSAGE")
    current_msg = get_status_summary(root)
    old_content = ""

    if os.path.isfile(temp_file_path):
        with open(temp_file_path, encoding="utf-8") as file:
            old_content = "".join(
                line for line in file if not re.match(r"^changed:\s+", line)
            )

    # newline="\n": keep the message file LF-only.  git's own stripspace
    # cleanup tolerates CR, but a CR-free file is what the editors that
    # also touch this path expect.
    with open(temp_file_path, "w", encoding="utf-8", newline="\n") as file:
        if current_msg:
            file.write(current_msg + "\n")
        if old_content:
            file.write(old_content)
        # Prevent empty commit message: list added files or use fallback
        if not current_msg and not old_content:
            # Try to get list of added/staged files
            added_output, _ = execute_git_command(root, "status --porcelain")
            added_files = []
            for line in added_output:
                line = line.strip()
                # Match staged new files (A  or A?) and untracked files (??)
                if line.startswith("A ") or line.startswith("A?") or line.startswith("??"):
                    file_path = line[3:].strip()
                    if file_path:
                        added_files.append(file_path)
            if added_files:
                file.write(f"Added files: {', '.join(added_files)}\n")
            else:
                file.write("Update files\n")


def remove_redundant_remotes(path: str) -> None:
    """Remove remotes that are identical to origin.

    Args:
        path: Path to Git repository.
    """
    root = find_git_repository_root(path)
    if not root or not os.path.isdir(root):
        return

    remote_list = list_remotes(root)
    if not remote_list or "origin" not in remote_list:
        if config.verbosity >= 2:
            logger.info(f"no origin: {root}")
        return

    origin_branches = set(get_remote_branches(root, "origin"))

    for remote in remote_list:
        if remote == "origin":
            continue

        # Validate remote name
        if not validate_git_remote_name(remote):
            logger.warning(f"Invalid remote name skipped: {remote}")
            continue

        # Get branches for this remote (already stripped of remote prefix)
        branch_names = get_remote_branches(root, remote)

        ahead = 0
        for branch_name in branch_names:
            if not branch_name or branch_name not in origin_branches:
                continue

            # Validate branch name
            if not re.match(r"^[a-zA-Z0-9/_-]+$", branch_name):
                logger.warning(f"Invalid branch name skipped: {branch_name}")
                continue

            output, return_code = execute_git_command(
                root,
                f"rev-list --count origin/{branch_name}..{remote}/{branch_name}",
            )
            if return_code == 0 and output:
                try:
                    ahead += int(output[0].strip() or 0)
                except (ValueError, IndexError) as e:
                    logger.debug(f"Failed to parse commit count for {branch_name}: {e}")

        if ahead == 0:
            logger.info(f"{remote} same as origin")
            execute_git_command(root, f"remote remove {shlex.quote(remote)}")


def get_file_last_commit_timestamp(repo_root: str, file_path: str) -> float | None:
    """Get the last commit timestamp for a specific file.

    Args:
        repo_root: Path to the git repository root.
        file_path: Path to the file (relative to repo_root).

    Returns:
        Unix timestamp as float, or None if file has no git history.
    """
    if not validate_safe_path(file_path):
        logger.error(f"Invalid path: {file_path}")
        return None

    abs_file_path = os.path.abspath(file_path)

    if not repo_root:
        logger.debug(f"No git repository found for: {file_path}")
        return None

    relative_path = os.path.relpath(abs_file_path, repo_root)
    output, _ = execute_git_command(
        repo_root, f'log -1 --format=%ct -- {shlex.quote(relative_path)}'
    )

    if output and output[0].strip():
        try:
            timestamp = float(output[0].strip())
            logger.debug(
                f"File {relative_path} has last commit at timestamp {timestamp}"
            )
            return timestamp
        except (ValueError, IndexError) as e:
            logger.debug(
                f"Failed to parse timestamp for {relative_path}: {e}"
            )
            return None

    logger.debug(f"File {relative_path} has no git history")
    return None


def update_parent_directory_timestamps(
    file_path: str, commit_timestamp: float, repo_root: str
) -> None:
    """Update modification times for all parent directories of a file.

    Args:
        file_path: Path to the changed file
        commit_timestamp: Timestamp from the latest commit
        repo_root: Path to the git repository root
    """
    logger.debug(f"Starting parent directory timestamp update for: {file_path}")

    # Validate path
    if not validate_safe_path(file_path):
        logger.error(
            f"Invalid path provided for parent directory timestamp update: {file_path}"
        )
        return

    abs_file_path = os.path.abspath(file_path)

    # Start from the file's directory and go up to repo root
    current_dir = os.path.dirname(abs_file_path)
    abs_repo_root = os.path.abspath(repo_root)

    # Track which directories we update for logging
    updated_dirs = []

    while True:
        # Skip if current directory is the repo root or above
        if current_dir == abs_repo_root or len(current_dir) < len(abs_repo_root):
            logger.debug(f"Reached repository root: {abs_repo_root}")
            break

        # Skip if directory doesn't exist
        if not os.path.isdir(current_dir):
            logger.debug(f"Skipping non-existent directory: {current_dir}")
            break

        # Update directory timestamp
        try:
            os.utime(current_dir, (commit_timestamp, commit_timestamp))
            updated_dirs.append(current_dir)
            logger.debug(f"Updated parent directory timestamp: {current_dir}")
        except (OSError, PermissionError) as e:
            logger.warning(
                f"Failed to update timestamp for directory {current_dir}: {e}"
            )
            # Continue with parent directories even if one fails

        # Move to parent directory
        parent_dir = os.path.dirname(current_dir)
        if parent_dir == current_dir:
            # Reached filesystem root
            logger.debug("Reached filesystem root")
            break
        current_dir = parent_dir

    logger.debug(
        f"Updated {len(updated_dirs)} parent directory timestamps for file: {file_path}"
    )

_EMPTY_TREE_SHA = "4b825dc642cb6eb9a060e54bf8d69288fbee4904"
_WRITE_PROTECT_ABORT_THRESHOLD = 10
# Tags are fetched in a separate best-effort step after pull, so the pull
# command itself does not pass --tags.  Separating the two avoids the
# false-positive ERROR log when a local tag that upstream moved is rejected
# ("would clobber existing tag"): git pull exits non-zero on clobber while
# git fetch --tags exits 0.  Fetch commands in recovery paths still pass
# --tags explicitly where they appear.
_TAGS_FLAG = "--tags"


def update_file_timestamps_from_diff(
    repo_path: str, before_hash: str, after_hash: str
) -> None:
    """Update timestamps for files changed between two commits.

    Also updates timestamps for all parent directories of changed files
    to ensure nested directory structures reflect the latest changes.

    Args:
        repo_path: Path to the git repository root.
        before_hash: Commit hash before pull.
        after_hash: Commit hash after pull.
    """
    abs_repo_path = os.path.abspath(repo_path)
    repo_root = find_git_repository_root(abs_repo_path)

    if not repo_root:
        logger.debug(f"No git repository found for: {repo_path}")
        return

    diff_output, _ = execute_git_command(
        repo_path, f"diff --name-only {before_hash} {after_hash}"
    )

    if not diff_output:
        logger.debug(
            f"No files changed between {before_hash} and {after_hash}"
        )
        return

    files = [f.strip() for f in diff_output if f.strip()]
    logger.debug(f"Found {len(files)} changed files to update timestamps")

    updated_count = 0
    skipped_count = 0
    error_count = 0
    write_protect_hits = 0

    for i, file_rel in enumerate(files):
        full_path = os.path.join(abs_repo_path, file_rel)

        if os.path.isdir(full_path):
            logger.debug(f"Skipping directory: {file_rel}")
            skipped_count += 1
            continue

        if not os.path.exists(full_path):
            logger.debug(f"Skipping deleted file: {file_rel}")
            skipped_count += 1
            continue

        if i > 0 and i % 10 == 0:
            logger.debug(f"Processed {i}/{len(files)} files")

        timestamp = get_file_last_commit_timestamp(repo_root, full_path)

        if timestamp is not None:
            try:
                os.utime(full_path, (timestamp, timestamp))
                logger.debug(f"Updated timestamp for: {file_rel}")
                updated_count += 1

                # Update parent directory timestamps for nested directories
                update_parent_directory_timestamps(full_path, timestamp, repo_root)
            except (OSError, PermissionError) as e:
                logger.warning(
                    f"Failed to update timestamp for {file_rel}: {e}"
                )
                error_count += 1
                # WinError 19 (write-protected media) means the volume is
                # read-only: skip the rest instead of failing per file.
                if getattr(e, "winerror", None) == 19:
                    write_protect_hits += 1
                    if write_protect_hits >= _WRITE_PROTECT_ABORT_THRESHOLD:
                        remaining = len(files) - i - 1
                        logger.warning(
                            f"Write-protected media while updating timestamps for "
                            f"{repo_path}; skipping remaining {remaining} files"
                        )
                        return
                else:
                    write_protect_hits = 0
        else:
            logger.debug(f"No timestamp available for: {file_rel}")
            skipped_count += 1

    logger.info(
        f"File timestamps updated for {repo_path}: {updated_count} files, {skipped_count} skipped, {error_count} errors"
    )


def update_directory_timestamps(
    repo_path: str, commit_time: float, fetch_root: str
) -> None:
    """Update modification times for directories from repo to fetch root.

    Args:
        repo_path: Path to the git repository root.
        commit_time: Timestamp from the latest commit.
        fetch_root: The root directory where fetch command was called.
    """
    abs_repo = os.path.abspath(repo_path)
    abs_fetch_root = os.path.abspath(fetch_root)

    # Start from repo path and go up to fetch root
    current_path = abs_repo
    while True:
        if os.path.isdir(current_path):
            try:
                os.utime(current_path, (commit_time, commit_time))
                if config.verbosity >= 2:
                    logger.debug(f"Updated timestamp: {current_path}")
            except (OSError, PermissionError) as e:
                logger.warning(
                    f"Cannot update timestamp for {current_path}: {e}"
                )

        # Stop if we've reached the fetch root or can't go further up
        if current_path == abs_fetch_root:
            break
        parent = os.path.dirname(current_path)
        if parent == current_path or len(parent) < len(abs_fetch_root):
            break
        current_path = parent


def sync_repository_timestamps(
    repo_path: str,
    before_hash: str,
    after_hash: str,
    fetch_root: str | None,
) -> None:
    """Synchronize repository and changed-file timestamps after a pull."""
    commit_output, _ = execute_git_command(repo_path, "log -1 --format=%ct")
    if commit_output:
        try:
            commit_timestamp = int(commit_output[0].strip())
            root = fetch_root if fetch_root else repo_path
            update_directory_timestamps(repo_path, commit_timestamp, root)
        except ValueError:
            logger.warning(f"Failed to parse commit timestamp for {repo_path}")
    else:
        logger.warning(f"Failed to get commit timestamp for {repo_path}")

    update_file_timestamps_from_diff(repo_path, before_hash, after_hash)


class SkipReason(enum.Enum):
    """Reason a repository pull was skipped (not an error)."""

    TIMEOUT = "timeout"
    SHUTDOWN = "shutdown"
    DETACHED_HEAD = "detached_head"
    NO_LIMITER = "no_limiter"


@dataclass
class UpToDate:
    """Pull succeeded, repository was already up to date."""


@dataclass(frozen=True)
class DiffStats:
    """File and line counts for a repository diff."""

    added_files: int = 0
    deleted_files: int = 0
    changed_files: int = 0
    insertions: int = 0
    deletions: int = 0

    @property
    def total_files(self) -> int:
        """Total files touched by the diff (added + deleted + changed)."""
        return self.added_files + self.deleted_files + self.changed_files


@dataclass
class Updated:
    """Pull succeeded and the repository advanced to a new commit."""

    before: str
    after: str
    switched_from: str | None
    remote_name: str
    branch_name: str
    change_stats: DiffStats | None = None


@dataclass
class Skipped:
    """Pull was skipped for a non-error reason."""

    reason: SkipReason


@dataclass
class Failed:
    """Pull failed and could not be recovered."""

    reason: str
    output: list[str]


PullOutcome = Union[UpToDate, Updated, Skipped, Failed]


@dataclass(frozen=True)
class _GithubBind:
    """Result of binding a GitHub remote during recovery."""

    url: str
    added: bool  # True when a new remote was created (vs repointing an existing one)


@dataclass
class FetchStats:
    """Aggregated statistics from a fetch operation.

    Thread-safe: uses a lock to protect concurrent record() calls from
    executor worker threads. Tracks per-repo outcomes and skip reason
    breakdowns.
    """

    updated: int = 0
    up_to_date: int = 0
    skipped: int = 0
    failed: int = 0
    skipped_reasons: dict[SkipReason, int] = field(default_factory=dict)
    new_remotes: list[tuple[str, str, str]] = field(default_factory=list)
    _lock: threading.Lock = field(default_factory=threading.Lock, repr=False)
    _outcomes: dict[str, PullOutcome] = field(default_factory=dict, repr=False)

    def record(self, path: str, outcome: PullOutcome) -> None:
        """Record a pull outcome for the given repository path.

        Args:
            path: Path to the repository.
            outcome: The PullOutcome from PullCoordinator.pull().
        """
        with self._lock:
            self._outcomes[path] = outcome
            if isinstance(outcome, Updated):
                self.updated += 1
            elif isinstance(outcome, UpToDate):
                self.up_to_date += 1
            elif isinstance(outcome, Skipped):
                self.skipped += 1
                reason_counts = self.skipped_reasons
                reason_counts[outcome.reason] = reason_counts.get(outcome.reason, 0) + 1
            elif isinstance(outcome, Failed):
                self.failed += 1

    def record_new_remote(self, path: str, remote_name: str, url: str) -> None:
        """Record a remote added by missing-repository recovery."""
        with self._lock:
            self.new_remotes.append((path, remote_name, url))

    @property
    def total(self) -> int:
        """Total number of repositories processed."""
        return self.updated + self.up_to_date + self.skipped + self.failed

    def _get_outcomes_sorted(self) -> list[tuple[str, PullOutcome]]:
        """Return outcomes sorted by path (for stable display)."""
        with self._lock:
            return sorted(self._outcomes.items())


class PullCoordinator:
    """Coordinate a single repository pull with error recovery and timestamp sync.

    This is the deepened interface for the pull operation (Architecture Review
    Candidate 5). All error recovery, before-state capture, change logging,
    and timestamp synchronization are private implementation details behind
    one public method: :meth:`pull`.

    The initial version wraps existing module globals (``config``,
    ``_job_limiter``, ``_shutdown_event``) and module-level functions
    (``execute_git_command``, ``get_current_branch``, etc.). When Candidates
    1/2/4 land, the constructor will accept injected dependencies.
    """

    def __init__(self, stats: FetchStats | None = None) -> None:
        """Store the optional FetchStats collector for recovery reporting."""
        self.stats = stats

    def pull(self, path: str, fetch_root: str | None = None) -> PullOutcome:
        """Pull changes from remote and return the outcome.

        Uses ``git pull --no-rebase`` (merge strategy, no rebase), then
        updates populated submodules via a separate ``submodule update``
        command so the jobs cap counts every top-level git invocation,
        and finally fetches remote tags in a best-effort step.
        Acquires a process slot via ``_job_limiter.slot()`` for its entire
        duration, so all helper git commands share one slot.

        Args:
            path: Path to Git repository.
            fetch_root: The root directory where fetch command was called.

        Returns:
            A :data:`PullOutcome` describing the result.
        """

        start_time = time.time()
        logger.debug(f"Starting pull with timeout {config.fetch_timeout}s: {path}")

        if _has_fetch_timed_out(start_time):
            logger.info(f"Fetch timeout reached, stopping: {path}")
            return Skipped(reason=SkipReason.TIMEOUT)

        if not validate_safe_path(path):
            logger.error(f"Invalid path: {path}")
            return Failed(reason="invalid_path", output=[])

        if is_shutdown_requested():
            return Skipped(reason=SkipReason.SHUTDOWN)

        limiter = _job_limiter
        if limiter is None:
            return Skipped(reason=SkipReason.NO_LIMITER)

        with limiter.slot():
            branch_name = get_current_branch(path)

            if branch_name == "HEAD":
                logger.warning(f"detached HEAD, skipping: {path}")
                return Skipped(reason=SkipReason.DETACHED_HEAD)

            remote_list = list_remotes(path)
            if not remote_list:
                logger.warning(f"no remote configured for {path}, searching GitHub")
                no_remote_bind = self._bind_github_remote(path, "", branch_name)
                if no_remote_bind is None:
                    return Failed(
                        reason="no_remote",
                        output=["no remote configured; no GitHub candidate shares history"],
                    )
                if no_remote_bind.added and self.stats is not None:
                    self.stats.record_new_remote(path, "github", no_remote_bind.url)
                remote_list = list_remotes(path)

            tracked_remote = get_branch_remote(path, branch_name)
            if tracked_remote and tracked_remote in remote_list:
                remote_name = tracked_remote
            else:
                remote_name = next((r for r in remote_list if r), None)
            if not remote_name or not validate_git_remote_name(remote_name):
                logger.error(f"invalid remote: {path}")
                return Failed(reason="invalid_remote", output=[])

            before_hash = get_head_commit_hash(path)
            original_branch_name = branch_name

            remote_tags_before: set[str] = set()
            remote_branches_before: set[str] = set()
            if config.verbosity >= 1:
                remote_state = self._capture_remote_state(path, remote_name)
                remote_tags_before, remote_branches_before = remote_state

            if config.verbosity >= 3:
                remote_url = get_remote_url(path, remote_name)
                if remote_url:
                    logger.debug(f"{path}: remote={remote_name} ({remote_url})")
                else:
                    logger.debug(f"{path}: remote={remote_name}")

            logger.debug(
                f"Executing pull with merge strategy (--no-rebase, "
                f"submodules updated separately) from remote={remote_name}, "
                f"branch={branch_name}"
            )
            output, return_code = execute_git_command(
                path,
                f"-c submodule.recurse=false pull --no-rebase "
                f"{shlex.quote(remote_name)} {shlex.quote(branch_name)}",
                log_errors=False,
            )
            if return_code == 0:
                # Submodule recursion moved out of the pull: one git command
                # can internally fan out child processes that bypass the
                # jobs cap, so each submodule step runs as its own counted
                # top-level command.
                self._update_submodules_separately(path)

            if return_code != 0:
                error_result = self._handle_pull_error(
                    path, remote_name, branch_name, output
                )
                if isinstance(error_result, Failed):
                    cause = _joined_output(error_result.output) or "no Git error output"
                    logger.error(
                        f"Pull failed for {path}: {error_result.reason}: {cause}"
                    )
                    return error_result
                # Recovery succeeded — update branch_name from the outcome
                if isinstance(error_result, Updated):
                    branch_name = error_result.branch_name
                    output = [f"Successfully switched to branch {branch_name}"]
                else:
                    # UpToDate after recovery
                    branch_name = original_branch_name

            # Pull succeeded (either originally or after recovery)
            after_hash = get_head_commit_hash(path)
            switched_from = original_branch_name if branch_name != original_branch_name else None

            # Empty before_hash = unborn HEAD before the recovery pull;
            # diff against the empty tree so the arrival counts as Updated.
            diff_base = before_hash or _EMPTY_TREE_SHA
            if after_hash and diff_base != after_hash:
                change_stats = self._log_pull_changes(
                    path, remote_name, branch_name, diff_base, after_hash
                )
                if not isinstance(change_stats, DiffStats):
                    change_stats = None
                self._apply_pull_timestamps(
                    path, diff_base, after_hash, fetch_root
                )
                result = Updated(
                    before=before_hash,
                    after=after_hash,
                    switched_from=switched_from,
                    remote_name=remote_name,
                    branch_name=branch_name,
                    change_stats=change_stats,
                )

            else:
                result = UpToDate()

            if config.verbosity >= 1:
                self._log_new_remote_items(
                    path, remote_name, remote_tags_before, remote_branches_before
                )

            self._fetch_remote_tags(path, remote_name)

            return result

    def _handle_pull_error(
        self,
        path: str,
        remote_name: str,
        branch_name: str,
        error_output: str | list[str],
    ) -> PullOutcome:
        output_lines = _nonempty_lines(error_output)
        error_text = _joined_output(output_lines).lower()

        # Submodule failures can contain misleading superproject remote errors.
        if self._is_submodule_failure(error_text):
            return self._recover_submodule_failure(
                path, remote_name, branch_name, output_lines, error_text
            )

        if "repository not found" in error_text or re.search(
            r"remote '[^']+' not found"
            r"|no such remote"
            r"|does not appear to be a git repository",
            error_text,
        ):
            return self._recover_missing_remote(
                path, remote_name, branch_name, output_lines
            )

        if (
            "unmerged files" in error_text
            or "not concluded your merge" in error_text
        ):
            return self._recover_unmerged_files_error(
                path, remote_name, branch_name, output_lines
            )

        if "unresolved conflict" in error_text or "rebase in progress" in error_text:
            return self._recover_rebase_conflict(
                path, remote_name, branch_name, output_lines
            )

        if "couldn't find remote ref" in error_text:
            return self._recover_missing_remote_ref(
                path, remote_name, branch_name, output_lines
            )

        if "could not apply" in error_text:
            return self._recover_apply_error(
                path, remote_name, branch_name, output_lines
            )

        if "invalid path" in error_text:
            # A reset cannot repair an upstream path invalid on this platform.
            logger.error(f"Upstream path is invalid on this platform: {path}")
            return Failed(
                reason="unmergeable_path", output=_truncate_lines(output_lines)
            )

        if "would be overwritten by merge" in error_text:
            return self._recover_local_changes(
                path, remote_name, branch_name, output_lines
            )

        if "automatic merge failed" in error_text or "merge conflict" in error_text:
            return self._recover_merge_conflict(
                path, remote_name, branch_name, output_lines
            )

        if "refusing to merge unrelated histories" in error_text:
            return self._recover_unrelated_histories(
                path, remote_name, branch_name, output_lines
            )

        if ".lock" in error_text and (
            "another git process" in error_text or "may be stale" in error_text
        ):
            return self._recover_stale_lock(path, remote_name, branch_name, output_lines)

        reason = self._classify_terminal_error(error_text) or "pull_error"
        return Failed(reason=reason, output=_truncate_lines(output_lines))

    def _recover_unmerged_files_error(
        self,
        path: str,
        remote_name: str,
        branch_name: str,
        output_lines: list[str],
    ) -> PullOutcome:
        logger.warning(f"Unmerged files detected in {path}, attempting reset")
        # Interrupted rebases leave a stale directory that must be removed first.
        if not self._remove_rebase_merge_dir(path):
            return Failed(
                reason="rebase_merge_dir", output=_truncate_lines(output_lines)
            )
        pull_output, pull_return_code = self._reset_and_pull(
            path, remote_name, branch_name
        )
        if pull_return_code == 0:
            return UpToDate()
        return Failed(
            reason="unmerged_files",
            output=_truncate_lines(output_lines + _nonempty_lines(pull_output)),
        )

    def _recover_rebase_conflict(
        self,
        path: str,
        remote_name: str,
        branch_name: str,
        output_lines: list[str],
    ) -> PullOutcome:
        if not config.allow_destructive_recovery:
            logger.error(f"Destructive recovery disabled for rebase conflict: {path}")
            return Failed(
                reason="rebase_conflict", output=_truncate_lines(output_lines)
            )
        logger.warning(f"Rebase conflict detected in {path}, attempting abort and reset")
        execute_git_command(path, "rebase --abort")
        pull_output, pull_return_code = self._reset_and_pull(
            path, remote_name, branch_name
        )
        if pull_return_code == 0:
            return UpToDate()
        return Failed(
            reason="rebase_conflict",
            output=_truncate_lines(output_lines + _nonempty_lines(pull_output)),
        )

    def _recover_missing_remote_ref(
        self,
        path: str,
        remote_name: str,
        branch_name: str,
        output_lines: list[str],
    ) -> PullOutcome:
        logger.warning(
            f"Remote ref not found for {branch_name} in {path}, "
            "trying alternative branches"
        )
        result = self._try_alternative_branches(path, remote_name, branch_name)
        if result is not None:
            return result
        logger.error(f"No suitable branch found for {path}")
        return Failed(
            reason="no_suitable_branch", output=_truncate_lines(output_lines)
        )

    def _recover_apply_error(
        self,
        path: str,
        remote_name: str,
        branch_name: str,
        output_lines: list[str],
    ) -> PullOutcome:
        if not config.allow_destructive_recovery:
            logger.error(f"Destructive recovery disabled for apply error: {path}")
            return Failed(
                reason="branch_reset_required",
                output=_truncate_lines(output_lines),
            )
        logger.warning(f"Apply error detected in {path}, attempting branch reset")
        return self._reset_branch_to_remote(
            path, remote_name, branch_name, "branch_reset_failed", output_lines
        )

    def _recover_local_changes(
        self,
        path: str,
        remote_name: str,
        branch_name: str,
        output_lines: list[str],
    ) -> PullOutcome:
        logger.warning(f"Local changes block merge in {path}, resetting and retrying")
        pull_output, pull_return_code = self._reset_and_pull(
            path, remote_name, branch_name
        )
        if pull_return_code == 0:
            return UpToDate()
        combined_output = output_lines + _nonempty_lines(pull_output)
        if config.allow_destructive_recovery:
            logger.warning(
                f"Local changes still block {path}; resetting to "
                f"{remote_name}/{branch_name} (discards local changes)"
            )
            return self._reset_branch_to_remote(
                path,
                remote_name,
                branch_name,
                "local_changes",
                combined_output,
            )
        return Failed(
            reason="local_changes", output=_truncate_lines(combined_output)
        )

    def _recover_merge_conflict(
        self,
        path: str,
        remote_name: str,
        branch_name: str,
        output_lines: list[str],
    ) -> PullOutcome:
        logger.warning(f"Merge conflict in {path}, resetting and retrying")
        pull_output, pull_return_code = self._reset_and_pull(
            path, remote_name, branch_name
        )
        if pull_return_code == 0:
            return UpToDate()
        combined_output = output_lines + _nonempty_lines(pull_output)
        if config.allow_destructive_recovery:
            logger.warning(
                f"Committed divergence in {path}; resetting to "
                f"{remote_name}/{branch_name} (discards local commits)"
            )
            return self._reset_branch_to_remote(
                path,
                remote_name,
                branch_name,
                "merge_conflict",
                combined_output,
            )
        return Failed(
            reason="merge_conflict", output=_truncate_lines(combined_output)
        )

    def _recover_unrelated_histories(
        self,
        path: str,
        remote_name: str,
        branch_name: str,
        output_lines: list[str],
    ) -> PullOutcome:
        if not config.allow_destructive_recovery:
            logger.error(
                f"Destructive recovery disabled for unrelated histories: {path}"
            )
            return Failed(
                reason="unrelated_histories", output=_truncate_lines(output_lines)
            )
        logger.warning(
            f"Unrelated histories in {path}, resetting branch to "
            f"{remote_name}/{branch_name}"
        )
        return self._reset_branch_to_remote(
            path, remote_name, branch_name, "unrelated_histories", output_lines
        )

    def _recover_stale_lock(
        self,
        path: str,
        remote_name: str,
        branch_name: str,
        output_lines: list[str],
    ) -> PullOutcome:
        if not self._remove_stale_locks(path, output_lines):
            return Failed(reason="stale_lock", output=_truncate_lines(output_lines))
        logger.warning(f"Removed stale lock(s) in {path}, retrying pull")
        pull_output, pull_return_code = execute_git_command(
            path,
            f"-c submodule.recurse=false pull --no-rebase "
            f"{shlex.quote(remote_name)} "
            f"{shlex.quote(branch_name)}",
        )
        if pull_return_code != 0:
            return Failed(
                reason="stale_lock",
                output=_truncate_lines(output_lines + _nonempty_lines(pull_output)),
            )
        self._update_submodules_separately(path)
        return UpToDate()

    def _reset_branch_to_remote(
        self,
        path: str,
        remote_name: str,
        branch_name: str,
        reason: str,
        output_lines: list[str],
    ) -> PullOutcome:
        """Hard-reset the local branch to ``<remote>/<branch>`` via ``checkout -f -B``.

        Shared by the apply-error, unrelated-histories, merge-conflict, and
        local-changes destructive paths (all gated behind
        ``--allow-destructive-recovery``), so the checkout is forced: local
        modifications and conflicting untracked files are discarded to adopt the
        upstream tip. On success, also hard-syncs submodules to the adopted
        gitlinks (best-effort). Returns UpToDate on success, or Failed otherwise.
        """
        remote_branch = f"{remote_name}/{branch_name}"
        checkout_output, checkout_code = execute_git_command(
            path,
            f"-c submodule.recurse=false checkout -f -B {shlex.quote(branch_name)} "
            f"{shlex.quote(remote_branch)}",
        )
        if checkout_code == 0:
            self._reset_submodules(path)
            return UpToDate()
        logger.error(f"Branch reset failed: {_joined_output(checkout_output)}")
        # If the checkout failed due to filesystem write-protection, classify
        # specifically so the census doesn't lump it under the original reason.
        checkout_text = " ".join(checkout_output).lower()
        classified = self._classify_terminal_error(checkout_text)
        if classified:
            return Failed(
                reason=classified,
                output=_truncate_lines(output_lines + _nonempty_lines(checkout_output)),
            )
        return Failed(
            reason=reason,
            output=_truncate_lines(output_lines + _nonempty_lines(checkout_output)),
        )

    def _update_submodules_separately(self, path: str) -> None:
        """Update populated submodules as their own counted git commands.

        Runs after a successful superproject pull. Each ``submodule``
        invocation is a separate top-level command, so the jobs cap counts
        it; like the recovery path it keeps ``--init`` off (dead or private
        submodules stay untouched) and never fails the pull.
        """
        if config.dry_run:
            logger.info(f"[DRY RUN] submodule update --recursive in {path}")
            return
        # `submodule status` prints one line per CONFIGURED submodule —
        # a synced one prints ' <sha> <name> (heads/...)', an uninitialized
        # one prints '-<sha> <name>'; empty output means none are configured
        # (verified empirically on git 2.56.0.windows.2).
        # Best-effort probe: log_errors=False keeps the shared runner from
        # printing a raw command ERROR for a repo whose gitlink has no
        # .gitmodules entry — `submodule status` then exits 128 with "no
        # submodule mapping found in .gitmodules for path 'X'" (gsd-2's
        # mintlify-docs/docs), which is a repo-state fact, not a fetch failure.
        status_out, status_rc = execute_git_command(
            path, "submodule status", log_errors=False
        )
        if status_rc == 0 and not _nonempty_lines(status_out):
            # No submodules configured: skip the update (and the message —
            # "Submodules updated" on a submodule-less repo is noise).
            return
        if status_rc != 0:
            logger.debug(
                f"submodule status failed in {path}: "
                f"{_joined_output(status_out)[:200]}"
            )
        out, rc = execute_git_command(
            path, "submodule update --recursive"
        )
        if rc != 0:
            # No --force: uncommitted submodule changes must survive a
            # normal fetch (destructive sync is gated behind
            # --allow-destructive-recovery, as in _reset_submodules).
            error_text = _joined_output(out).lower()
            if self._is_submodule_failure(error_text):
                logger.warning(
                    f"submodule fetch failed in {path}: "
                    f"{_joined_output(out)[:200]}"
                )
            else:
                logger.warning(
                    f"submodule update incomplete in {path} "
                    f"(dirty or broken submodule skipped): "
                    f"{_joined_output(out)[:200]}"
                )
        else:
            # Only a readable probe licenses the claim: git can exit 0 from
            # `submodule update` while skipping an unmapped gitlink, so a
            # failed status probe makes "updated" a guess, not a report.
            if status_rc == 0:
                logger.info(f"Submodules updated in {path}")

    def _reset_submodules(self, path: str) -> None:
        """Best-effort hard-sync of *already-initialized* submodules to the gitlinks.

        Runs after a destructive branch reset so checked-out submodule working
        trees match the adopted upstream. Deliberately omits ``--init``: a
        recovery must not newly clone submodules, since repos like
        GameNetworkingSockets keep private/unclonable submodules (partner, ps5,
        xboxone) uninitialized on purpose — re-initializing them would retry a
        failing clone every run. First-time init is left to the next normal
        recursive pull. Never fails the recovery: a dead/broken submodule is
        logged and skipped — the superproject reset is the goal.
        """
        if config.dry_run:
            logger.info(f"[DRY RUN] submodule sync/update --force in {path}")
            return
        sync_out, sync_rc = execute_git_command(path, "submodule sync --recursive")
        if sync_rc != 0:
            logger.warning(
                f"submodule sync failed in {path}: "
                f"{_joined_output(sync_out)[:200]}"
            )
        upd_out, upd_rc = execute_git_command(
            path, "submodule update --recursive --force"
        )
        if upd_rc != 0:
            logger.warning(
                f"submodule update incomplete in {path} "
                f"(dead/broken submodule skipped): "
                f"{_joined_output(upd_out)[:200]}"
            )
        else:
            logger.info(f"Submodules reset to superproject gitlinks in {path}")

    @staticmethod
    def _is_submodule_failure(error_text: str) -> bool:
        """True when a submodule is the fatal cause, not a superproject error.

        Keys only on fatal submodule markers — never the benign "Fetching
        submodule" progress line, which every recursive pull prints and which
        would otherwise preempt superproject recovery (couldn't-find-remote-ref,
        merge conflict, unrelated histories) for any submodule-bearing repo.
        """
        return (
            "could not access submodule" in error_text
            or "fetched in submodule path" in error_text
            or "errors during submodule fetch" in error_text
        )

    def _recover_submodule_failure(
        self,
        path: str,
        remote_name: str,
        branch_name: str,
        output_lines: list[str],
        error_text: str,
    ) -> PullOutcome:
        """Retry the superproject pull without submodule recursion.

        A single dead or force-pushed submodule must not block the superproject
        from syncing. If the no-recurse retry still fails, re-dispatch its error
        through ``_handle_pull_error`` so a superproject-level cause (unrelated
        histories, merge conflict, lock) reaches its own handler — the retry
        output carries no submodule markers, so this cannot re-enter here.
        """
        logger.warning(
            f"Submodule fetch failed in {path}; retrying superproject "
            "without submodule recursion"
        )
        pull_out, pull_rc = execute_git_command(
            path,
            f"-c submodule.recurse=false pull --no-rebase --no-recurse-submodules "
            f"{shlex.quote(remote_name)} {shlex.quote(branch_name)}",
        )
        if pull_rc == 0:
            self._update_submodules_separately(path)
            return UpToDate()
        retry_text = _joined_output(pull_out).lower()
        if pull_out and not self._is_submodule_failure(retry_text):
            redispatched = self._handle_pull_error(
                path, remote_name, branch_name, pull_out
            )
            if not (
                isinstance(redispatched, Failed)
                and redispatched.reason == "pull_error"
            ):
                return redispatched
        reason = self._classify_terminal_error(error_text) or "submodule_fetch"
        return Failed(
            reason=reason,
            output=_truncate_lines(output_lines + _nonempty_lines(pull_out)),
        )

    @staticmethod
    def _classify_terminal_error(error_text: str) -> str:
        """Map an unrecoverable pull error to a specific reason, or "" if unknown."""
        if (
            "badtimezone" in error_text
            or "fsck error" in error_text
            or "invalid index-pack" in error_text
            or "object corrupt" in error_text
        ):
            return "corrupt_pack"
        if (
            "could not read username" in error_text
            or "terminal prompts disabled" in error_text
            or "authentication failed" in error_text
        ):
            return "auth_required"
        if (
            "not our ref" in error_text
            or "did not contain" in error_text
            or "did not send all necessary objects" in error_text
        ):
            return "submodule_missing_ref"
        if "unable to create" in error_text and "permission denied" in error_text:
            return "fs_locked"
        if "unable to unlink" in error_text and "permission denied" in error_text:
            return "fs_locked"
        return ""

    def _remove_stale_locks(self, path: str, output_lines: list[str]) -> bool:
        """Remove the exact ``*.lock`` files named in a git lock-contention error.

        Only paths quoted in the error are touched. Returns True when at least
        one lock was removed (or would be, under ``--dry-run``).
        """
        locks = re.findall(r"'([^']+\.lock)'", _joined_output(output_lines))
        removed = False
        for lock in locks:
            lock_path = lock if os.path.isabs(lock) else os.path.join(path, lock)
            lock_path = os.path.normpath(lock_path)
            if not os.path.isfile(lock_path):
                continue
            if config.dry_run:
                logger.info(f"[DRY RUN] rm {lock_path}")
                removed = True
                continue
            try:
                os.remove(lock_path)
            except OSError as e:
                logger.error(f"Failed to remove lock {lock_path}: {e}")
                continue
            logger.info(f"Removed stale lock: {lock_path}")
            removed = True
        return removed

    def _try_alternative_branches(
        self, path: str, remote_name: str, branch_name: str
    ) -> PullOutcome | None:
        """Switch to a usable branch when the current one is missing on the remote.

        Prefers the remote's real default branch (``ls-remote --symref HEAD``),
        which handles non-standard default names, then falls back to common
        names already present in local tracking.

        Returns:
            A :data:`PullOutcome` on success, or ``None`` if no suitable
            branch was found.
        """
        default = self._remote_default_branch(path, remote_name)
        if default and default != branch_name:
            result = self._checkout_remote_branch(
                path, remote_name, default, branch_name, fetch=True
            )
            if result is not None:
                return result

        alternatives = [
            alt for alt in ["main", "master", "develop", "dev"] if alt != branch_name
        ]
        remote_branches = get_remote_branches(path, remote_name)
        if not remote_branches:
            return None

        # get_remote_branches already strips the remote prefix.
        available = list(remote_branches)
        target_branch = next(
            (alt for alt in alternatives if alt in available),
            None,
        )
        if target_branch is None:
            if config.verbosity >= 1:
                logger.debug(
                    f"No main/master branch on {remote_name} for {path}; "
                    f"available={available}"
                )
            return None

        return self._checkout_remote_branch(
            path, remote_name, target_branch, branch_name
        )

    @staticmethod
    def _remote_default_branch(path: str, remote_name: str) -> str:
        """Return the remote's default branch via ``ls-remote --symref <remote> HEAD``."""
        output, code = execute_git_command(
            path, f"ls-remote --symref {shlex.quote(remote_name)} HEAD"
        )
        if code != 0:
            return ""
        for line in output:
            match = re.match(r"ref:\s+refs/heads/(\S+)\s+HEAD", line.strip())
            if match:
                return match.group(1)
        return ""

    def _checkout_remote_branch(
        self,
        path: str,
        remote_name: str,
        target_branch: str,
        original_branch: str,
        fetch: bool = False,
    ) -> PullOutcome | None:
        """Create/reset a local branch to the fetched tip; optionally fetch it first.

        With ``fetch=True`` the checkout source is ``FETCH_HEAD`` so recovery
        works even under a narrow (``--single-branch``) refspec where
        ``<remote>/<target>`` is never created locally. Without a fresh fetch,
        the pre-existing ``<remote>/<target>`` tracking ref is used.
        """
        source = f"{remote_name}/{target_branch}"
        if fetch:
            _, fetch_code = execute_git_command(
                path,
                f"-c submodule.recurse=false fetch {_TAGS_FLAG} {shlex.quote(remote_name)} "
                f"{shlex.quote(target_branch)}",
            )
            if fetch_code != 0:
                return None
            source = "FETCH_HEAD"
        logger.info(f"Switching to branch {target_branch} for {path}")
        checkout = (
            f"-c submodule.recurse=false checkout -B {shlex.quote(target_branch)} "
            f"{shlex.quote(source)}"
        )
        checkout_output, checkout_code = execute_git_command(path, checkout)
        if checkout_code != 0 and config.allow_destructive_recovery and (
            "would be overwritten" in _joined_output(checkout_output).lower()
            or "local changes" in _joined_output(checkout_output).lower()
        ):
            # Local modifications / conflicting untracked files block the switch;
            # force it to adopt upstream (discards local changes).
            logger.warning(
                f"Local changes block switch to {target_branch} in {path}; "
                "forcing (discards local changes)"
            )
            checkout_output, checkout_code = execute_git_command(
                path,
                f"-c submodule.recurse=false checkout -f -B "
                f"{shlex.quote(target_branch)} {shlex.quote(source)}",
            )
            if checkout_code == 0:
                self._reset_submodules(path)
        if checkout_code == 0:
            # Point the new branch at its remote so later runs skip recovery
            # (checkout from FETCH_HEAD leaves no upstream otherwise).
            branch_key = shlex.quote(f"branch.{target_branch}.remote")
            merge_key = shlex.quote(f"branch.{target_branch}.merge")
            merge_ref = shlex.quote(f"refs/heads/{target_branch}")
            execute_git_command(path, f"config {branch_key} {shlex.quote(remote_name)}")
            execute_git_command(path, f"config {merge_key} {merge_ref}")
            return Updated(
                before="",
                after="",
                switched_from=original_branch,
                remote_name=remote_name,
                branch_name=target_branch,
            )

    def _recover_missing_remote(
        self, path: str, remote_name: str, branch_name: str, output_lines: list[str]
    ) -> PullOutcome:
        """Bind a GitHub remote sharing history, then retry the pull."""
        logger.debug(
            f"Origin is dead for {path}, searching GitHub for a repo sharing its history"
        )
        bind = self._bind_github_remote(path, remote_name, branch_name)
        if bind is None:
            return Failed(
                reason="repository_not_found", output=_truncate_lines(output_lines)
            )
        pull_out, pull_rc = execute_git_command(
            path,
            f"-c submodule.recurse=false pull --no-rebase github "
            f"{shlex.quote(branch_name)}",
        )
        if pull_rc != 0:
            return Failed(
                reason="repository_not_found",
                output=_truncate_lines(output_lines + _nonempty_lines(pull_out)),
            )
        head_ref = shlex.quote(f"refs/heads/{branch_name}")
        _, branch_rc = execute_git_command(path, f"rev-parse --verify {head_ref}")
        if branch_rc != 0:
            # Unborn branch: the pull was a no-op, so create the local branch
            # from the fetched github ref or the config written above binds
            # nothing.
            logger.warning(
                f"Local branch {branch_name} missing in {path}, "
                f"creating it from github/{branch_name}"
            )
            create_out, create_rc = execute_git_command(
                path, f"reset --hard github/{shlex.quote(branch_name)}"
            )
            if create_rc != 0:
                return Failed(
                    reason="branch_create_failed",
                    output=_truncate_lines(output_lines + _nonempty_lines(create_out)),
                )
        if bind.added and self.stats is not None:
            self.stats.record_new_remote(path, "github", bind.url)
        self._update_submodules_separately(path)
        return UpToDate()

    def _bind_github_remote(
        self,
        path: str,
        remote_name: str,
        branch_name: str,
    ) -> "_GithubBind | None":
        """Bind the most recently pushed GitHub repo sharing history as ``github``.

        Searches via ``gh`` using the dead remote's repo name (falling back to
        the directory name) and keeps only candidates whose history contains the
        repo's last-seen remote commit. Returns a ``_GithubBind``, or None when no
        history-sharing candidate exists.
        """
        if shutil.which("gh") is None:
            logger.error(f"gh CLI not available, cannot search for repo: {path}")
            return None
        existing_remotes = list_remotes(path)
        remote_url = (
            get_remote_url(path, remote_name)
            if remote_name and remote_name in existing_remotes
            else ""
        )
        project_name = (
            _repo_name_from_url(remote_url)
            if remote_url
            else os.path.basename(os.path.abspath(path))
        )
        search_output, search_code = execute_shell_command(
            f"gh search repos {shlex.quote(project_name)} "
            "--limit 10 --json fullName,url,pushedAt"
        )
        candidates: list[dict] = []
        if search_code == 0 and search_output:
            try:
                candidates = json.loads("\n".join(search_output))
            except json.JSONDecodeError:
                logger.debug(f"Unparseable gh search output for {project_name}")
        if not candidates:
            logger.debug(f"No GitHub candidates for {project_name!r}: {path}")
            return None
        anchor_sha = ""
        if remote_name:
            sha_output, sha_code = execute_git_command(
                path, f"rev-parse refs/remotes/{remote_name}/{branch_name}"
            )
            if sha_code == 0 and sha_output:
                anchor_sha = sha_output[0].strip()
        if not anchor_sha:
            sha_output, sha_code = execute_git_command(path, "rev-parse HEAD")
            if sha_code == 0 and sha_output:
                anchor_sha = sha_output[0].strip()
        matches = (
            [
                c
                for c in candidates
                if c.get("fullName")
                and self._repo_contains_commit(c["fullName"], anchor_sha)
            ]
            if anchor_sha
            else []
        )
        if not matches:
            logger.debug(f"No GitHub repo sharing history with {path}")
            return None
        match = max(matches, key=lambda c: c.get("pushedAt", ""))
        url = match.get("url", "")
        if not url:
            return None
        logger.warning(f"Binding github remote for {path}: {url}")
        remote_cmd = (
            "remote set-url" if "github" in existing_remotes else "remote add"
        )
        added = remote_cmd == "remote add"
        add_output, add_code = execute_git_command(
            path, f"{remote_cmd} github {shlex.quote(url)}"
        )
        if add_code != 0:
            logger.error(f"Failed to add github remote: {_joined_output(add_output)}")
            return None
        branch_key = shlex.quote(f"branch.{branch_name}.remote")
        merge_key = shlex.quote(f"branch.{branch_name}.merge")
        merge_ref = shlex.quote(f"refs/heads/{branch_name}")
        execute_git_command(path, f"config {branch_key} github")
        execute_git_command(path, f"config {merge_key} {merge_ref}")
        fetch_out, fetch_rc = execute_git_command(path, f"-c submodule.recurse=false fetch {_TAGS_FLAG} github")
        if fetch_rc != 0:
            logger.error(
                f"Fetch from new github remote failed for {path}: "
                f"{_joined_output(fetch_out)}"
            )
            return None
        return _GithubBind(url=url, added=added)

    @staticmethod
    def _repo_contains_commit(full_name: str, sha: str) -> bool:
        """True when the GitHub repo's history contains the given commit."""
        _, rc = execute_shell_command(
            f"gh api repos/{shlex.quote(full_name)}/commits/{shlex.quote(sha)}"
            " --silent",
            log_errors=False,  # a probe miss (404/422) is an expected outcome
        )
        return rc == 0

    def _remove_rebase_merge_dir(self, path: str) -> bool:
        """Remove a stale ``.git/rebase-merge`` directory left by an interrupted rebase.

        Resolves the real git dir first — worktrees keep it outside ``path``.
        Returns True when the directory is gone, False on failure.
        """
        git_dir_output, git_dir_code = execute_git_command(path, "rev-parse --git-dir")
        if git_dir_code != 0 or not git_dir_output:
            logger.error(f"Cannot resolve git directory for {path}")
            return False
        git_dir = git_dir_output[0].strip()
        if not os.path.isabs(git_dir):
            git_dir = os.path.join(path, git_dir)
        rebase_merge_dir = os.path.join(git_dir, "rebase-merge")
        if not os.path.isdir(rebase_merge_dir):
            return True
        if config.dry_run:
            logger.info(f"[DRY RUN] rm -rf {rebase_merge_dir}")
            return True
        try:
            shutil.rmtree(rebase_merge_dir, onexc=_remove_readonly)
        except OSError as e:
            logger.error(f"Failed to remove {rebase_merge_dir}: {e}")
            return False
        logger.info(f"Removed stale rebase-merge directory: {rebase_merge_dir}")
        return True

    def _reset_and_pull(
        self, path: str, remote_name: str, branch_name: str
    ) -> tuple[list[str], int]:
        """Reset --hard HEAD, then pull --no-rebase --tags on success.

        A failed retry is reset again so the repo is never left mid-merge.
        Returns the pull output and return code on a successful reset, or
        ([], 1) if the reset failed.
        """
        reset_output, reset_code = execute_git_command(
            path, "reset --hard --recurse-submodules HEAD"
        )
        if reset_code != 0:
            # A conflicted/corrupt .gitmodules or a broken submodule defeats
            # the submodule-aware reset; the plain reset skips .gitmodules
            # parsing and submodule recursion entirely.
            logger.warning(
                f"Submodule-aware reset failed for {path}, retrying plain reset"
            )
            reset_output, reset_code = execute_git_command(
                path, "-c submodule.recurse=false reset --hard HEAD"
            )
        if reset_code == 0:
            logger.info(f"Reset successful, retrying pull for {path}")
            pull_output, pull_code = execute_git_command(
                path,
                f"-c submodule.recurse=false pull --no-rebase {_TAGS_FLAG} "
                f"{shlex.quote(remote_name)} {shlex.quote(branch_name)}",
            )
            if pull_code != 0:
                logger.warning(f"Retry pull failed for {path}, resetting to clean state")
                execute_git_command(
                    path, "-c submodule.recurse=false reset --hard HEAD"
                )
            else:
                # The reset above ran before the pull, so submodules still
                # point at the old gitlink; sync them to the pulled tip.
                self._update_submodules_separately(path)
            return pull_output, pull_code
        logger.error(f"Reset failed for {path}: {_joined_output(reset_output)}")
        return [], 1

    def _capture_remote_state(
        self, path: str, remote_name: str
    ) -> tuple[set[str], set[str]]:
        """Return (tags, branches) currently advertised by the remote."""
        return (
            set(get_remote_tags(path, remote_name)),
            set(get_remote_branches(path, remote_name)),
        )

    def _log_pull_changes(
        self,
        path: str,
        remote_name: str,
        branch_name: str,
        before_hash: str,
        after_hash: str,
    ) -> DiffStats:
        """Log and return a one-line summary of changes pulled."""
        name_status_output, _ = execute_git_command(
            path, f"diff --name-status {before_hash} {after_hash}"
        )
        added_files = 0
        deleted_files = 0
        changed_files = 0
        for line in _nonempty_lines(name_status_output):
            status = line.split("\t", 1)[0].strip()
            if status == "A":
                added_files += 1
            elif status == "D":
                deleted_files += 1
            else:
                changed_files += 1

        diff_output, diff_rc = execute_git_command(
            path, f"diff --numstat {before_hash} {after_hash}"
        )
        insertions = deletions = 0

        if diff_rc == 0:
            for line in _nonempty_lines(diff_output):
                parts = line.split("\t")
                if len(parts) < 3:
                    continue
                try:
                    if parts[0] != "-":
                        insertions += int(parts[0])
                    if parts[1] != "-":
                        deletions += int(parts[1])
                except ValueError:
                    continue
        elif diff_output:
            logger.warning(
                f"diff --numstat failed (rc={diff_rc}) for {path}; "
                "insertions/deletions not counted"
            )

        diff_stats = DiffStats(
            added_files=added_files,
            deleted_files=deleted_files,
            changed_files=changed_files,
            insertions=insertions,
            deletions=deletions,
        )
        commit_date_output, _ = execute_git_command(
            path, 'log -1 --format="%ad" --date=format:"%Y-%m-%d %H:%M"'
        )
        commit_date = (
            commit_date_output[0].strip()
            if commit_date_output and commit_date_output[0].strip()
            else "unknown"
        )

        logger.info(
            f"updated {path} ({remote_name}, branch={branch_name or remote_name}) "
            f"- files ({diff_stats.total_files}, "
            f"+{diff_stats.added_files}, -{diff_stats.deleted_files}), "
            f"lines (+{diff_stats.insertions}, -{diff_stats.deletions}) "
            f"last commit: {commit_date}"
        )
        return diff_stats

    def _log_new_remote_items(
        self,
        path: str,
        remote_name: str,
        before_tags: set[str],
        before_branches: set[str],
    ) -> None:
        """Log any tags or branches that appeared after the fetch."""
        after_tags, after_branches = self._capture_remote_state(path, remote_name)
        new_tags = after_tags - before_tags
        new_branches = after_branches - before_branches
        if new_tags:
            logger.info(f"new tags: {', '.join(sorted(new_tags))}")
        if new_branches:
            logger.info(f"new branches: {', '.join(sorted(new_branches))}")

    def _fetch_remote_tags(self, path: str, remote_name: str) -> None:
        """Best-effort tag fetch after a successful pull.

        Fetches all remote tags separately from the pull so that tag-clobber
        rejection (``would clobber existing tag``) is handled by
        ``git fetch --tags`` which exits 0, rather than by the pull command
        which exits non-zero and produces an ERROR log entry.  The local
        tag keeps its old value on rejection (same as before).
        """
        logger.debug(f"Fetching tags from {remote_name} for {path}")
        tags_out, tags_rc = execute_git_command(
            path, f"-c submodule.recurse=false fetch --tags {shlex.quote(remote_name)}",
            log_errors=False,
        )
        if tags_rc != 0:
            # Tag clobber is benign; only log at DEBUG so the ERROR channel
            # stays clean.  A real failure (network, auth) will surface on
            # the next normal pull.
            for line in _nonempty_lines(tags_out):
                logger.debug(f"  tag fetch: {line.rstrip()}")
        elif tags_out and config.verbosity >= 1:
            for line in _nonempty_lines(tags_out):
                logger.debug(f"  tag fetch: {line.rstrip()}")

    def _apply_pull_timestamps(
        self,
        path: str,
        before_hash: str,
        after_hash: str,
        fetch_root: str | None,
    ) -> None:
        """Delegate timestamp synchronization to the repository-level seam."""
        sync_repository_timestamps(path, before_hash, after_hash, fetch_root)


def pull_and_update(
    path: str,
    fetch_root: str | None = None,
    stats: FetchStats | None = None,
) -> PullOutcome:
    """Pull changes from remote and update timestamps.

    Backward-compat shim — delegates to :class:`PullCoordinator`.
    Records the outcome to an optional :class:`FetchStats` collector.

    Args:
        path: Path to Git repository.
        fetch_root: The root directory where fetch command was called.
        stats: Optional :class:`FetchStats` collector for aggregate statistics.

    Returns:
        The :data:`PullOutcome` from :meth:`PullCoordinator.pull`.
    """
    logger.debug(f"pull_and_update shim delegating to PullCoordinator: {path}")
    result = PullCoordinator(stats).pull(path, fetch_root)
    if stats is not None:
        stats.record(path, result)
    return result


def _safe_direntry_mtime(entry: os.DirEntry[str]) -> tuple[float, str]:
    try:
        return (entry.stat(follow_symlinks=False).st_mtime, entry.path)
    except OSError:
        return (0.0, entry.path)


def _process_git_repositories(
    git_repos: list[str],
    fetch_root: str,
    stats: FetchStats | None,
    fetch_start_time: float | None = None,
) -> None:
    """Submit discovered repositories for pull processing and await completion."""
    logger.debug(f"Found {len(git_repos)} git repos, submitting to executor")
    futures: list[concurrent.futures.Future[PullOutcome]] = []
    try:
        if _job_limiter is not None:
            futures = [
                _job_limiter.submit(pull_and_update, repo, fetch_root, stats)
                for repo in git_repos
                if not is_shutdown_requested()
            ]
            logger.debug(f"Submitted {len(futures)} repository pull jobs")
            pending = set(futures)
            # Bounded waits: as_completed() without timeout would block
            # until the next completion and ignore shutdown requests while
            # a worker sits in a long command timeout.
            while pending and not is_shutdown_requested():
                if _has_fetch_timed_out(fetch_start_time):
                    logger.warning("Fetch timeout reached, requesting shutdown")
                    request_shutdown()
                    break
                done, pending = concurrent.futures.wait(
                    pending,
                    timeout=0.5,
                    return_when=concurrent.futures.FIRST_COMPLETED,
                )
                for future in done:
                    exc = future.exception()
                    if exc is not None:
                        logger.error(f"pull failed: {exc}")
        else:
            for repo in git_repos:
                if is_shutdown_requested():
                    break
                pull_and_update(repo, fetch_root, stats)
    except KeyboardInterrupt:
        request_shutdown()
        for future in futures:
            future.cancel()
        raise


def process_directory_tree(
    path: str,
    fetch_root: str | None = None,
    fetch_start_time: float | None = None,
    stats: FetchStats | None = None,
) -> None:
    """Walk directory tree and process git repositories.

    Walks the directory tree **sequentially** to discover git repositories,
    then submits ``pull_and_update`` calls to the ``_job_limiter`` executor
    for parallel execution.  The walk itself never blocks on the executor,
    which eliminates the nested-submission deadlock that occurs when all
    pool threads are busy with git operations and ``submit()`` cannot
    find a free thread.

    Args:
        path: Starting path for directory walk.
        fetch_root: The root directory where fetch command was originally called.
        fetch_start_time: Start time of the fetch operation for timeout checking.
            When None, no timeout check is performed.
        stats: Optional :class:`FetchStats` collector for aggregate statistics.
    """
    if is_shutdown_requested():
        return

    if _has_fetch_timed_out(fetch_start_time):
        return

    if not validate_safe_path(path):
        logger.error(f"Invalid path: {path}")
        return

    abs_path = os.path.abspath(path)

    if fetch_root is None:
        fetch_root = abs_path

    git_repos: list[str] = []
    _collect_git_repos(abs_path, fetch_start_time, git_repos)

    if not git_repos:
        return

    _process_git_repositories(git_repos, fetch_root, stats, fetch_start_time)


def _collect_git_repos(
    abs_path: str,
    fetch_start_time: float | None,
    git_repos: list[str],
) -> None:
    """Recursively collect git repository paths (sequential walk).

    This function never submits work to an executor — it only discovers
    repos and appends them to ``git_repos``.
    """
    if is_shutdown_requested():
        return
    if _has_fetch_timed_out(fetch_start_time):
        return
    if not validate_safe_path(abs_path):
        return

    if os.path.basename(abs_path) in _SKIP_DIRS:
        return

    dotgit_path = os.path.join(abs_path, ".git")

    if os.path.isdir(dotgit_path) or os.path.isfile(dotgit_path):
        git_repos.append(abs_path)
        logger.debug(f"Discovered git repo: {abs_path}")
        return

    if not os.path.isdir(abs_path):
        return

    if len(abs_path.split(os.sep)) > 20:
        logger.warning(f"Max recursion depth reached: {abs_path}")
        return
    try:
        subdirs = sorted(
            [entry for entry in os.scandir(abs_path)
             if entry.is_dir() and entry.name not in _SKIP_DIRS],
            key=_safe_direntry_mtime,
        )
        for subdir in subdirs:
            if not _should_continue_fetch(fetch_start_time):
                break
            _collect_git_repos(subdir.path, fetch_start_time, git_repos)
    except (OSError, PermissionError) as e:
        logger.warning(f"Cannot access {abs_path}: {e}")


def _log_fetch_timeout(start_time: float, path: str) -> None:
    """Log a fetch timeout message with elapsed time."""
    elapsed = time.time() - start_time
    logger.info(f"Timeout reached after {elapsed:.1f}s, stopping fetch at: {path}")



def display_fetch_stats(
    stats: FetchStats,
    start_time: float,
    peak_processes: int = 0,
    max_jobs: int = 0,
) -> None:
    """Display fetch statistics and repositories not synchronized.

    The aggregate summary is always shown, followed by updated repositories
    when updates occurred; skipped/failed repositories are listed last.

    Args:
        stats: The :class:`FetchStats` collector populated during the fetch.
        start_time: Epoch time when the fetch began (from time.time()).
        peak_processes: Highest observed count of concurrent git processes.
        max_jobs: The configured concurrency cap for this run.
    """
    elapsed = time.time() - start_time

    def _print(*args: object) -> None:
        # Guard per line: the report prints after the workers are gone, but a
        # mode flip between lines would still garble the remaining report.
        _restore_console_line_mode()
        print(*args)

    # Aggregate summary — always visible
    _print(
        f"Fetch complete: {stats.total} repos processed "
        f"({stats.updated} updated, {stats.up_to_date} up-to-date, "
        f"{stats.skipped} skipped, {stats.failed} failed) "
        f"in {elapsed:.1f}s "
        f"[peak git procs {peak_processes}/{max_jobs}]"
    )

    # Updated repositories — always visible when changes were pulled
    if stats.updated > 0:
        _print()
        _print("Updated repositories:")
        for path, outcome in stats._get_outcomes_sorted():
            if isinstance(outcome, Updated):
                detail = f"  {path}: {outcome.before[:8]} -> {outcome.after[:8]}"
                if outcome.change_stats is not None:
                    changes = outcome.change_stats
                    detail += (
                        f" files ({changes.total_files}, "
                        f"+{changes.added_files}, -{changes.deleted_files}); "
                        f"lines (+{changes.insertions}, -{changes.deletions})"
                    )
                _print(detail)

    if stats.new_remotes:
        _print()
        _print("New remotes added:")
        for path, remote_name, url in stats.new_remotes:
            _print(f"  {path}: {remote_name} -> {url}")

    # Problematic repositories — listed after the updated ones
    unsynchronized = [
        (path, outcome)
        for path, outcome in stats._get_outcomes_sorted()
        if isinstance(outcome, (Skipped, Failed))
    ]
    if unsynchronized:
        _print()
        _print("Not synchronized repositories:")
        for path, outcome in unsynchronized:
            if isinstance(outcome, Skipped):
                _print(f"  {path}: skipped ({outcome.reason.value})")
            else:
                cause = _joined_output(outcome.output) or "no Git error output"
                cause = _console_safe(cause)
                _print(f"  {path}: failed ({outcome.reason}): {cause}")


def fetch_git_updates(paths: list[str]) -> None:
    """Fetch updates for all git repositories in the given paths.

    Args:
        paths: List of paths to search for Git repositories.
    """
    stats = FetchStats()
    start_time = time.time()

    try:
        for path in paths:
            if not _should_continue_fetch(start_time):
                _log_fetch_timeout(start_time, path)
                break

            if not os.path.isdir(path):
                logger.warning(f"Not a directory: {path}")
            else:
                try:
                    process_directory_tree(path, None, start_time, stats)
                except Exception as e:
                    logger.error(f"Failed to process {path}: {e}")

            if _has_fetch_timed_out(start_time):
                _log_fetch_timeout(start_time, path)
                break
    finally:
        peak_processes = _job_limiter.peak_processes if _job_limiter else 0
        _shutdown_job_limiter()

    display_fetch_stats(stats, start_time, peak_processes, config.jobs)


def build_parser() -> argparse.ArgumentParser:
    """Build the command-line parser without parsing process arguments."""
    parser = argparse.ArgumentParser(prog=get_program_name())
    subparsers = parser.add_subparsers(dest="cmd", required=True)

    fetch_parser = subparsers.add_parser(
        "fetch", help="Fetch updates for Git repositories"
    )
    fetch_parser.add_argument(
        "paths", nargs="*", help="Paths to search for Git repositories"
    )
    fetch_parser.add_argument(
        "--fetch-timeout",
        type=float,
        default=None,
        help="Timeout for fetch operation in seconds",
    )

    msg_parser = subparsers.add_parser("msg", help="Generate commit message")
    msg_parser.add_argument("path", help="Path to generate commit message for")

    rmdead_parser = subparsers.add_parser("rmdead", help="Remove identical remotes")
    rmdead_parser.add_argument("path", help="Path to Git repository")

    parser.add_argument("-v", action="count", default=0, help="Increase verbosity")
    parser.add_argument("-j", type=int, default=4, help="Number of parallel jobs")
    parser.add_argument("--dry", action="store_true", help="Dry run mode")
    parser.add_argument(
        "--timeout",
        type=float,
        default=30.0,
        help="Per-command Git timeout in seconds",
    )
    parser.add_argument(
        "--allow-destructive-recovery",
        action="store_true",
        help="Allow reset/checkout recovery that can discard local changes",
    )
    return parser


def main() -> None:
    """Main entry point for the git helpers CLI."""
    parser = build_parser()
    args = parser.parse_args()

    config.verbosity = args.v
    config.dry_run = args.dry
    config.jobs = max(1, args.j)
    config.git_timeout = args.timeout
    config.allow_destructive_recovery = args.allow_destructive_recovery
    # Set up sinks BEFORE the JobLimiter logs its init line: loguru's
    # default stderr sink is colorized, and classic consoles (cp866, no
    # ANSI) render its ESC bytes as garbage glyphs.
    setup_logging()
    global _job_limiter
    limiter = JobLimiter(config.jobs)
    _job_limiter = limiter

    def _handle_sigint(signum: int, frame: object | None) -> None:
        """Signal handler for Ctrl-C to propagate shutdown to workers."""
        request_shutdown()
        raise KeyboardInterrupt

    signal.signal(signal.SIGINT, _handle_sigint)

    import atexit

    atexit.register(_shutdown_job_limiter, limiter)

    if args.cmd == "msg":
        generate_commit_message(args.path)
    elif args.cmd == "rmdead":
        remove_redundant_remotes(args.path)
    elif args.cmd == "fetch":
        if args.fetch_timeout is not None:
            config.fetch_timeout = args.fetch_timeout
        fetch_git_updates(args.paths or [])
    else:
        parser.print_help()

    temp_dir = get_system_temp_dir()
    log_file_path = os.path.join(temp_dir, "githelpers.log")
    _write_log_marker(log_file_path, "end")



if __name__ == "__main__":
    if isinstance(sys.stdout, io.TextIOWrapper):
        sys.stdout.reconfigure(errors="replace")
    configure_stdout_newlines()
    temp_dir = get_system_temp_dir()
    log_file_path = os.path.join(temp_dir, "githelpers.log")

    try:
        main()
    except KeyboardInterrupt:
        request_shutdown()
        logger.info("shutdown")
        _write_log_marker(log_file_path, "end")
        sys.exit(130)
    except Exception:
        logger.exception("error")
        _write_log_marker(log_file_path, "end")
        sys.exit(1)
