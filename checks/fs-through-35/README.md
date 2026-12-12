# Five-peg Frame–Stewart optimality through 35 disks

The complete Japanese proof is `five_peg_fs_through_35_ja.md`.
The core new finite lemma is the impossibility of a four-peg, eleven-disk essential path with each disk moving one to three times.
The 35-disk proof uses no previous large five-peg search and no Bousch distance theorem. The separate cutoff improvement to 23,657 reuses the existing repository's cutoff proof.

## Check the existing finite certificate

The verified CNF is `continue_sat_event4_11.cnf`.
The proof is stored losslessly as `continue_sat_event4_11.drat.gz`.
Decompress it, then run a compiled drat-trim:

```sh
gzip -dk continue_sat_event4_11.drat.gz
drat-trim continue_sat_event4_11.cnf continue_sat_event4_11.drat
```

Expected result: `s VERIFIED`.

The original checker log is `continue_sat_event4_11_drat_check.log`.
The solver log is `continue_sat_event4_11_cadical.log`.
The detailed English mathematical reduction, CNF specification, hashes, pinned tool commits and regeneration commands are in `continue_sat_cap3_verified.md`.

Tools used:

- CaDiCaL: https://github.com/arminbiere/cadical, commit `e4d9bd93af444c6575a908a24da2c4130cb2a1c7`.
- drat-trim: https://github.com/marijnheule/drat-trim, commit `2e3b2dc0ecf938addbd779d42877b6ed69d9a985`.

The tools' source trees and binaries are not bundled. Build them using their own instructions. The proof check does not require rerunning the SAT solver. The mathematical translation to CNF is audited in prose; it is not Lean formalized.

## Regenerate exactly the verified CNF

```sh
python3 continue_sat_cap3_event_encoder.py 4 11 regenerated -1 minimal
```

The SHA-256 of `regenerated.cnf` must be
`e9a3c961e7128e6c57932c345c57cba163ee201c56e6d8418d2f0340a21a3b90`.
No other experimental generator option is needed or used.

The four-peg ten-disk positive control is included with its model and witness. To reconstruct and independently simulate it:

```sh
python3 continue_sat_event_replay.py continue_sat_control4_10 continue_sat_control4_10.out
```

## Arithmetic and the general transfer lemma

```sh
python3 verify_fs_through_35_values.py
python3 essential_transfer_probe.py
```

The first checks the arithmetic matching the proved affine lower bounds to the FS recurrence. It does not by itself prove a Hanoi lower bound.
The second replays the general path transformation in 1,800 sampled shortest evacuation paths; its general proof is in Appendix A of the Japanese report.

## Reproduce the separate one-disk cutoff improvement

Use a checkout of https://github.com/agolkjaoi/five-peg-frame-stewart at commit
`bfa3cfd85d85e7ba447dd559857dd95277a021f9`.
The bundled generator creates modified copies outside that checkout:

```sh
python3 continue_gamma_cutoff_prepare.py --repo /absolute/path/to/five-peg-frame-stewart --out /absolute/path/to/comparison-output
node /absolute/path/to/comparison-output/continue_gamma_cutoff_base.cjs --endpoint
node /absolute/path/to/comparison-output/continue_gamma_cutoff_two.cjs --endpoint
node /absolute/path/to/comparison-output/continue_gamma_cutoff_new.cjs --endpoint --level52
node /absolute/path/to/comparison-output/continue_gamma_cutoff_search.cjs
```

Expected: the original and `two` versions leave 23,658; the new version excludes it. The downward search returns `true` at 23,657 and `false` at 23,656. The resulting upper bound on a first counterexample is 23,657, using the previous proof for the other levels. This is not a full rerun of all 4,044 certified levels.

Comparison notes, essential arrays and original endpoint logs are included. The original repository's code is not bundled; it is read from the pinned checkout.

## Status of unsuccessful additional checks

Two additional formulations of the four-peg eleven-disk problem hit their 300-second limits and remain UNKNOWN. They add no UNSAT result. Their incomplete proof files are excluded from this package. The certified result above is the original event CNF plus its successfully checked DRAT proof.

`manifest.json` records SHA-256 hashes of the bundled files. All new mathematical claims and their remaining limitations are stated in the Japanese report.
