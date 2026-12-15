"""Make a source-only verification archive from the HanoiAllExact imports."""
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED
import hashlib
import json
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
ENTRY = "HanoiAllExact"
ARCHIVE = ROOT / "output/review/frame_stewart_all_lean.zip"


def read(name):
    return (ROOT / name).read_text(encoding="utf-8")


def sources():
    modules = set()
    todo = [ENTRY]
    while todo:
        name = todo.pop()
        if name in modules:
            continue
        modules.add(name)
        path = f"lean/{name}.lean"
        text = read(path)
        todo.extend(re.findall(r"^import (Hanoi\w+)", text, re.MULTILINE))
        yield path, text
    for name in ("lean-toolchain", "lake-manifest.json",
                 "checks/CheckAllExact.lean", "checks/CheckAllPegWitness.lean",
                 "checks/ReplayAllKernel.lean", "docs/all-peg-lean.md",
                 "docs/en/all-peg-lean.md"):
        yield name, read(name)
    config, _ = read("lakefile.toml").split("roots = ", 1)
    yield "lakefile.toml", config + "roots = " + json.dumps(sorted(modules)) + "\n"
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
    files = {name: text.encode("utf-8") for name, text in sources()}
    if sys.argv[1:] == ["--check"]:
        with ZipFile(ARCHIVE) as z:
            if sorted(z.namelist()) != sorted(files):
                raise SystemExit("Archive file list differs from the source set")
            for name, data in files.items():
                if z.read(name) != data:
                    raise SystemExit(f"Content differs in {name}")
    elif not sys.argv[1:]:
        ARCHIVE.parent.mkdir(parents=True, exist_ok=True)
        with ZipFile(ARCHIVE, "w") as z:
            for name, data in sorted(files.items()):
                item = ZipInfo(name, (2026, 12, 16, 0, 0, 0))
                item.create_system = 3
                item.external_attr = 0o100644 << 16
                z.writestr(item, data, compress_type=ZIP_DEFLATED, compresslevel=9)
    else:
        raise SystemExit("Usage: python checks/pack-all-lean.py [--check]")
    print(f"{ARCHIVE.name}  {len(files)} files  {ARCHIVE.stat().st_size} bytes")
    print(f"SHA-256 {hashlib.sha256(ARCHIVE.read_bytes()).hexdigest()}")


if __name__ == "__main__":
    main()
