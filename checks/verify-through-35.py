"""Reproduce the finite certificate and the numerical consequences of the proof."""

import argparse
import gzip
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


SOURCE = Path(__file__).resolve().parent / "fs-through-35"
INSTANCE = "continue_sat_event4_11"
CONTROL = "continue_sat_control4_10"
PROOF_HASH = "c418498e6577e05d5bd064abc8f053be00a885d21c8d960ebbfe69554975f35e"


def verify_files():
    manifest = json.loads((SOURCE / "manifest.json").read_text(encoding="utf-8"))
    for name, entry in manifest.items():
        data = (SOURCE / name).read_bytes()
        assert len(data) == entry["bytes"], name
        assert hashlib.sha256(data).hexdigest() == entry["sha256"], name


def run_python(work, script, *args):
    return subprocess.check_output(
        [sys.executable, str(SOURCE / script), *args], cwd=work, text=True
    )


def verify_formula(work):
    run_python(work, "continue_sat_cap3_event_encoder.py", "4", "11", "regen", "-1", "minimal")
    original = SOURCE / (INSTANCE + ".cnf")
    generated = (work / "regen.cnf").read_bytes().replace(b"\r\n", b"\n")
    assert generated == original.read_bytes()
    assert generated.splitlines()[0] == b"p cnf 864 12370"

    # The archived metadata predates three optional switches in the generator.
    metadata = json.loads((SOURCE / (INSTANCE + ".meta.json")).read_text())
    metadata.update(supported=False, padded=False, counts=None)
    assert metadata == json.loads((work / "regen.meta.json").read_text())
    shutil.copy(SOURCE / (CONTROL + ".meta.json"), work)
    replay = run_python(work, "continue_sat_event_replay.py", CONTROL, str(SOURCE / (CONTROL + ".out")))
    assert json.loads(replay) == json.loads((SOURCE / (CONTROL + ".witness.json")).read_text())
    print("CNF reproduced. The ten-disk positive control replayed successfully.", flush=True)


def verify_proof(work, checker):
    proof = work / "event.drat"
    with gzip.open(SOURCE / (INSTANCE + ".drat.gz"), "rb") as src, proof.open("wb") as dest:
        shutil.copyfileobj(src, dest)
    digest = hashlib.sha256()
    with proof.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    assert digest.hexdigest() == PROOF_HASH
    result = subprocess.run(
        [checker, str(SOURCE / (INSTANCE + ".cnf")), str(proof)],
        stdout=subprocess.PIPE, text=True, check=True
    )
    print(result.stdout)
    if "s VERIFIED" not in result.stdout.splitlines():
        raise RuntimeError("DRAT checker did not confirm the proof")


def check_next_case():
    # For a 36-disk transfer, the evacuated 35 disks occupy one to three
    # groups. The four-peg group uses Bousch's tower theorem in this step.
    costs = {3: [2**n - 1 for n in range(36)]}
    for pegs in (4, 5):
        row = [0]
        for n in range(1, 36):
            row.append(min(2 * row[k] + costs[pegs - 1][n - k] for k in range(n)))
        costs[pegs] = row

    candidates = []
    for first in range(1, 36):
        for second in range(36 - first):
            third = 35 - first - second
            if third and not second:
                continue
            sizes = (first, second, third)
            deleted = sum(costs[p][n] // 2 for p, n in zip((5, 4, 3), sizes))
            # The last three-peg transfer of third-1 disks remains in the
            # essential path. Each move beyond four is additional slack.
            excess = sum(max(0, 2**i - 4) for i in range(third - 1))
            evacuation = deleted + (4 * 36 - 50) + excess - 1
            assert evacuation >= 187
            if evacuation < 191:
                candidates.append(sizes)
    assert candidates == [(20, 11, 4), (21, 10, 4)]
    print("36 disks: lower bound 375. Remaining rank-group sizes:", candidates)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checker", default="drat-trim", help="path to the drat-trim executable")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run Python with assertions enabled")
    verify_files()
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        verify_formula(work)
        verify_proof(work, args.checker)
        rows = json.loads(run_python(work, "verify_fs_through_35_values.py"))
        assert rows == json.loads((SOURCE / "five_peg_35_values.json").read_text())
        print("The lower and upper bounds agree for every size from 1 through 35.")
    check_next_case()


if __name__ == "__main__":
    main()
