"""Build or verify the source-only archives for the two all-peg proofs."""
import argparse
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT / "output/review"


def read(name):
    return (ROOT / name).read_text(encoding="utf-8")


def sources(potential=False):
    modules = set()
    todo = ["HanoiPotentialExact", "HanoiPotentialFormula"] if potential else ["HanoiAllExact"]
    while todo:
        name = todo.pop()
        if name in modules:
            continue
        modules.add(name)
        path = f"lean/{name}.lean"
        text = read(path)
        todo.extend(re.findall(r"^import (Hanoi\w+)", text, re.MULTILINE))
        yield path, text
    if potential:
        extras = ("checks/CheckPotential.lean", "checks/ReplayPotentialKernel.lean",
                  "docs/potential-lean.md", "docs/en/potential-lean.md")
    else:
        extras = ("checks/CheckAllExact.lean", "checks/CheckAllPegWitness.lean",
                  "checks/ReplayAllKernel.lean", "docs/all-peg-lean.md", "docs/en/all-peg-lean.md")
    for name in ("lean-toolchain", "lake-manifest.json", *extras):
        yield name, read(name)
    config, _ = read("lakefile.toml").split("roots = ", 1)
    yield "lakefile.toml", config + "roots = " + json.dumps(sorted(modules)) + "\n"
    if potential:
        yield "README.md", """# Static potential proof of Frame–Stewart and Grosu in Lean 4.19.0

[日本語](docs/potential-lean.md) · [English](docs/en/potential-lean.md) · [Potential](lean/HanoiPotential.lean) · [Final statements](lean/HanoiPotentialExact.lean)

~~~sh
lake build HanoiPotentialExact HanoiPotentialFormula
lake env lean checks/CheckPotential.lean
lake env lean --run checks/ReplayPotentialKernel.lean
~~~

This source archive contains all transitive Hanoi imports. The kernel check verifies the new proof without allowing the old doubling theorem or either old exactness result as a dependency.
"""
        return
    yield "README.md", """# Frame–Stewart and Grosu in Lean 4.19.0

[English](docs/en/all-peg-lean.md) · [日本語](docs/all-peg-lean.md) · [Theorems](lean/HanoiAllExact.lean)

~~~sh
lake build HanoiAllExact
lake env lean checks/CheckAllExact.lean
lake env lean --run checks/ReplayAllKernel.lean
~~~

This archive includes the transitive Lean imports for HanoiAllExact.
The Lake library roots are restricted to these modules.
[Full repository](https://github.com/agolkjaoi/five-peg-frame-stewart)
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--potential", action="store_true",
                        help="Select the main potential proof. The default retains the v1.0.0 workflow.")
    parser.add_argument("--check", action="store_true", help="Compare all archived files with the sources.")
    args = parser.parse_args()
    archive = OUTPUT / ("frame_stewart_potential_lean.zip" if args.potential else "frame_stewart_all_lean.zip")
    files = {name: text.encode("utf-8") for name, text in sources(args.potential)}
    if args.check:
        with ZipFile(archive) as z:
            if sorted(z.namelist()) != sorted(files):
                raise SystemExit("Archive file list differs from the source set")
            for name, data in files.items():
                if z.read(name) != data:
                    raise SystemExit(f"Content differs in {name}")
    else:
        archive.parent.mkdir(parents=True, exist_ok=True)
        with ZipFile(archive, "w") as z:
            for name, data in sorted(files.items()):
                item = ZipInfo(name, (2026, 12, 16, 0, 0, 0))
                item.create_system = 3
                item.external_attr = 0o100644 << 16
                z.writestr(item, data, compress_type=ZIP_DEFLATED, compresslevel=9)
    print(f"{archive.name}  {len(files)} files  {archive.stat().st_size} bytes")
    print(f"SHA-256 {hashlib.sha256(archive.read_bytes()).hexdigest()}")


if __name__ == "__main__":
    main()
