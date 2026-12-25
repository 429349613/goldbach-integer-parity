"""Shared rules for public archive names, idea IDs, and local file access."""
from __future__ import annotations

from pathlib import Path
import re
import stat

GID_PATTERN = r"g-[a-z0-9]+(?:-[a-z0-9]+)*"
_GID_RE = re.compile(GID_PATTERN)


def valid_login(value: str) -> bool:
    """A GitHub login consists of 1–39 ASCII alphanumerics and single hyphens."""
    return (isinstance(value, str) and 1 <= len(value) <= 39
            and re.fullmatch(r"[A-Za-z0-9]+(?:-[A-Za-z0-9]+)*", value) is not None)


def valid_gid(value: str) -> bool:
    """A stable idea reference ID is lowercase ASCII words joined by single hyphens."""
    return isinstance(value, str) and _GID_RE.fullmatch(value) is not None


def _is_link_info(info) -> bool:
    return bool(
        stat.S_ISLNK(info.st_mode)
        or (getattr(info, "st_file_attributes", 0) & stat.FILE_ATTRIBUTE_REPARSE_POINT)
    )


def ordinary_path(path: Path, root: Path | None = None) -> bool:
    """Allow missing output paths, but reject links inside the checked root.

    When *root* is supplied, only components strictly below *root* are inspected
    so OS-level ancestor symlinks (e.g. macOS ``/var -> /private/var`` or a repo
    cloned inside a symlinked/junctioned workspace) do not trigger false failures.
    Avoids ``Path.resolve()`` so Windows 8.3 short paths remain accepted.
    """
    if ".." in path.parts:
        return False
    abs_path = path.absolute()
    if root is not None:
        abs_root = root.absolute()
        if not abs_path.is_relative_to(abs_root):
            return False
        cur = abs_root
        for part in abs_path.relative_to(abs_root).parts:
            cur = cur / part
            try:
                info = cur.lstat()
            except FileNotFoundError:
                break
            if _is_link_info(info):
                return False
        return True

    for part in (*reversed(abs_path.parents), abs_path):
        try:
            info = part.lstat()
        except FileNotFoundError:
            continue
        if _is_link_info(info):
            return False
    return True
