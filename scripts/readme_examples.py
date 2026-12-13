"""Check the two complete Lean examples, including imports, before compiling them."""
from hashlib import sha256
from pathlib import Path
import re
import subprocess

# Pin the exact UTF-8 fenced blocks in reading order.
README_BLOCKS = (
    "ae8639d833c6b5df0d05450df26741686c20dcd727655cab30b7bf8b74088451",
    "70a790837a98b19896fd215f1ec1f514129bd925739b70249d65c8078a89bc58",
)


def readme_examples(readme):
    """Return the original sources in pin order."""
    # Count even quoted or unsupported Lean fences. Only extract top-level
    # examples, skipping HTML comments and other fenced snippets.
    fences = re.findall(r"(?:`{3,}|~{3,})[ \t]*lean4?\b", readme, re.I)
    blocks = re.finditer(
        r"<!--.*?(?:-->|\Z)|^(?P<fence>`{3,}|~{3,})(?P<lang>[^\n]*)\n"
        r"(?P<source>.*?)^(?P=fence)$", readme, re.M | re.S)
    examples = [block for block in blocks if block["lang"] == "lean"]
    if len(fences) != 2 or len(examples) != 2:
        raise SystemExit("Expected exactly two Lean blocks in README.md.")
    sources = {}
    for block in examples:
        source = block["source"]
        if "/-" in source or not re.search(r"^#check\b", source, re.M):
            raise SystemExit("Expected a #check in each README.md block.")
        sources[sha256(block[0].encode("utf-8")).hexdigest()] = source
    if tuple(sources) != README_BLOCKS:
        raise SystemExit("Unexpected Lean example or import in README.md.")
    return tuple(sources[digest] for digest in README_BLOCKS)


if __name__ == "__main__":
    readme = Path("README.md").read_bytes().decode("utf-8")
    for source in readme_examples(readme):
        subprocess.run(["lake", "env", "lean", "-DautoImplicit=false",
                        "-DwarningAsError=true", "--stdin"], input=source, text=True, check=True)
    print("Compiled both README usage examples.")
