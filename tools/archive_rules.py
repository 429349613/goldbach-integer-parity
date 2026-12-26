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


def is_link(path: Path) -> bool:
    """Return True if *path* itself is a symlink or Windows reparse point."""
    return _is_link_info(path.lstat())


def ordinary_path(path: Path, root: Path | None = None) -> bool:
    """Allow missing output paths, but reject links inside the checked root.

    When *root* is supplied, only components strictly below *root* are inspected
    so OS-level ancestor symlinks (e.g. macOS ``/var -> /private/var`` or a repo
    cloned inside a symlinked/junctioned workspace) do not trigger false failures.
    Avoids ``Path.resolve()`` on checked subcomponents so Windows 8.3 short paths
    remain accepted while internal links are still caught.
    """
    if ".." in path.parts:
        return False
    abs_path = path.absolute()
    if root is not None:
        abs_root = root.absolute()
        base = None
        if abs_path.is_relative_to(abs_root):
            base = abs_root
        else:
            try:
                resolved_root = abs_root.resolve()
            except OSError:
                return False
            for anc in (abs_path, *abs_path.parents):
                try:
                    info = anc.lstat()
                except FileNotFoundError:
                    continue
                if _is_link_info(info):
                    continue
                try:
                    if anc.resolve() == resolved_root:
                        base = anc
                        break
                except OSError:
                    continue
        if base is None:
            return False
        cur = base
        for part in abs_path.relative_to(base).parts:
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
