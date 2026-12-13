"""Exercise the README guard on strings. Only the real examples go to Lean."""
from pathlib import Path
import re
import runpy
import unittest

readme_examples = runpy.run_path(str(Path(__file__).with_name("readme_examples.py")))["readme_examples"]

README = (Path(__file__).resolve().parents[1] / "README.md").read_bytes().decode("utf-8")
BLOCKS = re.findall(r"^```lean\n.*?^```$", README, re.M | re.S)


class ReadmeExamples(unittest.TestCase):
    def test_reviewed_examples(self):
        self.assertEqual(len(BLOCKS), 2)
        sources = tuple(b.removeprefix("```lean\n").removesuffix("```") for b in BLOCKS)
        self.assertEqual(readme_examples(README), sources)
        self.assertEqual(readme_examples("Introduction\n\n" + README), sources)

    def test_changed_examples(self):
        for index, block in enumerate(BLOCKS):
            prefix, _, application = block.partition("#check ")
            term = application.splitlines()[-2].strip()
            trivial = prefix + "#check True"
            changes = {
                "vacuous": trivial + "\n```",
                "line comment": trivial + f" -- := {term}\n```",
                "block comment": prefix + "/-\n#check " + application.replace("\n```", "\n-/\n```"),
                "extra example": trivial + "\n\n#check " + application,
                "changed check": block.replace(term, " " + term),
                "wrong import": block.replace("import PetzPinching", "import Other"),
                "extra assumption": prefix + "#check (extra : True) " + application,
                "extra import": block.replace("\n\n", "\nimport Mathlib\n\n", 1),
                "hidden": "<!--\n" + block + "\n-->",
                "nested": "~~~text\n" + block + "\n~~~",
                "replaced": BLOCKS[(index + 1) % len(BLOCKS)],
                "missing": "",
                "duplicated": block + "\n\n" + block,
            }
            for label, replacement in changes.items():
                with self.subTest(term=term, change=label):
                    with self.assertRaises(SystemExit):
                        readme_examples(README.replace(block, replacement))

    def test_unsupported_extra_fences(self):
        quoted = "\n".join("> " + line for line in BLOCKS[0].splitlines())
        for extra in (quoted, "~~~ Lean4\n#check True\n~~~"):
            with self.subTest(extra=extra), self.assertRaises(SystemExit):
                readme_examples(README + "\n" + extra + "\n")


if __name__ == "__main__":
    unittest.main()
