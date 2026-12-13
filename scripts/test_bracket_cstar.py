"""Regression checks for the independent integer enclosure of c*."""
from pathlib import Path
import runpy
import subprocess
import sys
import unittest

SCRIPT = Path(__file__).with_name("bracket_cstar.py")
CORE = runpy.run_path(str(SCRIPT))


class BracketTests(unittest.TestCase):
    def test_dyadic_powers(self):
        scale = CORE["S"]
        for x in (0, scale//3, scale, 17*scale):
            for n in (2, 4, 16, 64):
                for j in range(n+1):
                    lo, hi = CORE["power"](x, j, n)
                    target = x**j * scale**(n-j)
                    self.assertLessEqual(lo**n, target)
                    self.assertLessEqual(target, hi**n)

    def test_sine_mesh(self):
        lo, hi = CORE["sine_table"](64)
        scale = CORE["S"]
        self.assertEqual((lo[0], hi[0], lo[-1], hi[-1]), (0, 0, scale, scale))
        for i in range(65):
            self.assertLessEqual(lo[i]**2 + lo[-1-i]**2, scale**2)
            self.assertGreaterEqual(hi[i]**2 + hi[-1-i]**2, scale**2)
        self.assertLessEqual(2*lo[32]**2, scale**2)
        self.assertGreaterEqual(2*hi[32]**2, scale**2)

    def check_rejected_in_every_mode(self, source):
        for mode in ("-B", "-O", "-OO"):
            with self.subTest(mode=mode):
                run = subprocess.run([sys.executable, "-I", mode, "-"],
                                     input=source, capture_output=True, text=True)
                self.assertEqual((run.returncode, run.stdout, run.stderr), (1, "", ""))

    def test_rejects_false_check_in_every_mode(self):
        source = SCRIPT.read_text()
        target = "require(upper*DEN <= HIGH*2*n*ANGLES)"
        self.assertEqual(source.count(target), 1)
        for mutation in ("require(False)", "upper = 2*n*ANGLES\n    " + target):
            with self.subTest(mutation=mutation):
                self.check_rejected_in_every_mode(source.replace(target, mutation))

    def test_rejects_impossible_lower_bound(self):
        source = SCRIPT.read_text()
        target = "LOW, HIGH, DEN = 7260, 7262, 10000"
        self.assertEqual(source.count(target), 1)
        # Raise HIGH as well so the range and upper witness still pass.
        mutated = source.replace(target, "LOW, HIGH, DEN = 7262, 7263, 10000")
        self.check_rejected_in_every_mode(mutated)


if __name__ == "__main__":
    unittest.main()
