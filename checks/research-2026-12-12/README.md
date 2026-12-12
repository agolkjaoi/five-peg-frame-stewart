# Checks accompanying the 2026-12-12 five-peg research note

The mathematical proof is in `five_peg_research_2026-12-12_ja.md`.
These finite checks do not replace the proofs and do not settle the Frame–Stewart conjecture.

## Main construction

Run `python3 essential_transfer_probe.py` using Python 3.
Only the Python standard library is required. The fixed random seed is 20261212.
The included JSON is the recorded result for 4 and 5 pegs, evacuation sizes 1 through 9, 100 shortest-path samples per case (samples may repeat).

## Second-bottom suffix

`cutoff_suffix_probe.cpp` is an independent C++ BFS experiment for the second-bottom configurations described in the research note.
Compile using a C++17 compiler. The optional first argument is the maximum disk count (default 10); 13 reproduces all 78 cases and needs substantially more memory than the first cases. The packaged version uses multiplication for signed state offsets and checks the refined bound explicitly.
`cutoff_whole_suffix_probe.cjs` is an exploratory arithmetic check that imports the repository's existing checker. Pass the path to `checks/verify-five-peg-cutoff.cjs` in a checkout of commit bfa3cfd85d85e7ba447dd559857dd95277a021f9 as its first argument. The default is `five-peg-frame-stewart/checks/verify-five-peg-cutoff.cjs` relative to the current directory. It is not a standalone certificate or a new cutoff result.

## Inconclusive cap-three experiment

`finite_essential_sat_probe.py` encodes an essential Hanoi path with a move cap per disk as DIMACS CNF. `finite_essential_sat_replay.py` independently replays a SAT model.
The four included cap-three search logs ended in INDETERMINATE due to a CPU limit. They are not UNSAT proofs.
`sat4_10_control_probe.witness.json` is a replay-validated 4-peg, 10-disk, 14-move positive control.
The local solver used was MiniSat from its official repository, https://github.com/niklasso/minisat . The solver and its build outputs are not bundled.

No Lean formalization of the new lemmas is included. The original repository was read without modifying its tracked files.
