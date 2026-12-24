"""Repository links follow the Actions checkout or the local origin."""

import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import atlas_render
import projectrepo


class ProjectRepositoryTests(unittest.TestCase):
    def test_actions_repository_drives_project_but_not_mathlib_links(self):
        for slug in ("upstream/project", "contributor/project"):
            with self.subTest(slug=slug), patch.dict(os.environ, GITHUB_REPOSITORY=slug), \
                 patch.object(subprocess, "run", side_effect=AssertionError("unexpected git lookup")):
                repository = projectrepo.repository_url()
                revision = "a" * 40
                self.assertEqual(atlas_render.source_url({"module": "Example.Main", "line": 12}, repository, revision),
                                 f"https://github.com/{slug}/blob/{revision}/Example/Main.lean#L12")
                mathlib = atlas_render.source_url({"module": "Mathlib.Init"}, repository, revision)
                self.assertRegex(mathlib, r"^https://github\.com/leanprover-community/mathlib4/blob/[0-9a-f]{40}/Mathlib/Init\.lean$")
                self.assertNotIn(revision, mathlib)

    def test_local_origin_is_normalized_without_publishing_private_urls(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(projectrepo, "ROOT", Path(tmp)), \
             patch.dict(os.environ, GITHUB_REPOSITORY=""):
            subprocess.run(["git", "init", "--quiet"], cwd=tmp, check=True)
            with self.assertRaisesRegex(ValueError, "GITHUB_REPOSITORY"):
                projectrepo.repository_url()
            for origin in ("https://github.com/local/project", "https://github.com/local/project.git",
                           "git@github.com:local/project.git", "ssh://git@github.com/local/project.git"):
                with self.subTest(origin=origin):
                    subprocess.run(["git", "config", "remote.origin.url", origin], cwd=tmp, check=True)
                    self.assertEqual(projectrepo.repository_url(), "https://github.com/local/project")
            subprocess.run(["git", "config", "remote.origin.url", "https://secret@github.com/local/project"],
                           cwd=tmp, check=True)
            with self.assertRaises(ValueError) as error:
                projectrepo.repository_url()
            self.assertNotIn("secret", str(error.exception))
