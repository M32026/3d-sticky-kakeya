"""Resolve the current checkout's public GitHub URL for the blueprint."""

import os
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def repository_url() -> str:
    slug = os.environ.get("GITHUB_REPOSITORY")
    if not slug:
        origin = subprocess.run(["git", "remote", "get-url", "origin"], cwd=ROOT,
                                capture_output=True, text=True, check=False)
        match = re.fullmatch(r"(?:https://github\.com/|git@github\.com:|ssh://git@github\.com/)"
                             r"([^/]+/[^/]+?)(?:\.git)?/?", origin.stdout.strip())
        if origin.returncode or not match:
            raise ValueError("Cannot determine GitHub repository from origin; set GITHUB_REPOSITORY=owner/repo")
        slug = match[1]
    if not re.fullmatch(r"[A-Za-z0-9-]+/[A-Za-z0-9_.-]+", slug) or slug.split("/")[1] in (".", ".."):
        raise ValueError("GITHUB_REPOSITORY must be a GitHub owner/repo name")
    return f"https://github.com/{slug}"


def ProcessOptions(options, document):
    """Set the same leanblueprint metadata as \\github when plasTeX loads this package."""
    document.userdata["project_github"] = repository_url()
