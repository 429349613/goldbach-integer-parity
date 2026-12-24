"""Shared rules for public archive names and local file access."""
from pathlib import Path
import re
import stat


def valid_login(value: str) -> bool:
    """A GitHub login consists of 1–39 ASCII alphanumerics and single hyphens."""
    return (isinstance(value, str) and 1 <= len(value) <= 39
            and re.fullmatch(r"[A-Za-z0-9]+(?:-[A-Za-z0-9]+)*", value) is not None)


def ordinary_path(path: Path) -> bool:
    """Allow missing output paths, but reject links anywhere in the path.

    Comparing resolved path spellings would reject ordinary Windows 8.3 names.
    Check each existing component before descending, including dangling links.
    """
    path = path.absolute()
    for part in (*reversed(path.parents), path):
        try:
            info = part.lstat()
        except FileNotFoundError:
            continue
        if (stat.S_ISLNK(info.st_mode)
                or getattr(info, "st_file_attributes", 0) & stat.FILE_ATTRIBUTE_REPARSE_POINT):
            return False
    return True
