"""Exercise the rational upper bound without writing into the checkout."""
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

SCRIPTS = Path(__file__).resolve().parent
CERT = Path("PetzPinching/LimitBoundCert.lean")


class RationalCertificates(unittest.TestCase):
    def test_limit_bound(self):
        with TemporaryDirectory() as work:
            generated = Path(work) / CERT
            generated.parent.mkdir()
            subprocess.run([sys.executable, SCRIPTS / "limit_bound.py"], cwd=work, check=True)
            self.assertEqual(generated.read_bytes(), (SCRIPTS.parent / CERT).read_bytes())

    def test_disabled_assertions(self):
        for flags, env in [(["-O"], {}), ([], {"PYTHONOPTIMIZE": "1"})]:
            with self.subTest(flags=flags, env=env), TemporaryDirectory() as work:
                generated = Path(work) / CERT
                generated.parent.mkdir()
                run = subprocess.run([sys.executable, *flags, SCRIPTS / "limit_bound.py"], cwd=work,
                                     env={**os.environ, **env}, capture_output=True, text=True)
                self.assertNotEqual(run.returncode, 0)
                self.assertIn("assertions enabled", run.stderr)
                self.assertEqual(run.stdout, "")
                self.assertFalse(generated.exists())


if __name__ == "__main__":
    unittest.main()
