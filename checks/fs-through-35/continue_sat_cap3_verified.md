# Four-peg cap-three essential paths: independently checked UNSAT

## Statement and scope

There is no legal four-peg Hanoi path on eleven disks, with arbitrary initial and final configurations, in which every disk moves between one and three times. Consequently every four-peg essential path whose per-disk move counts are at most three contains at most ten disks. Projecting any putative larger example onto eleven disks preserves legality and the move counts of those disks.

This is a computer-assisted result: the mathematical reduction and CNF encoding below are proved in prose; the resulting propositional UNSAT certificate was checked independently by `drat-trim`. The claim is not that a proof assistant has formalized the reduction.

For the verified instance, **no `supported`, `padded`, or `counts=` option was used**. Those options in the experimental generator concern other searches.

## The only mathematical normalizations

If a cap-three essential path exists, choose one of minimum total length among all such paths on these disks, with initial and final configurations free.

1. Suppose disk d moves at least twice. Let its first move have destination B. Before that move, some larger disk must have a move touching B. Otherwise put d at B initially and delete its first move. Before the omitted move, larger-disk moves remain legal because none touches B; smaller-disk moves are unaffected by the position of d. After the omission, all disk positions agree with the original path. Disk d still moves, so this is a shorter essential cap-three path, a contradiction.
2. By reversing time, after d's last move some larger-disk move must touch the source of that last move.
3. The largest disk therefore moves exactly once. The second largest also moves exactly once: if it repeated, the unique largest-disk event would have to occur both before its first move and after its last move, which is impossible.
4. The disks performing the globally first and last moves each move exactly once. Otherwise delete that first or last move and change the free initial or final configuration accordingly.
5. Reverse time, if necessary, so the largest disk moves before the second largest. Rename pegs so the largest move is 0 to 1. At that event the second largest has not moved and is off pegs 0 and 1, so rename its initial peg 2. Its destination is one of 0, 1, 3; all three are allowed.

All statements refer to the same globally shortest cap-three essential path, so no sequential-normalization compatibility assumption is needed.

## Event encoding

The nine smaller disks each have three event slots; the two largest have one. There are 29 slots in total. Every disk's first slot is active. Later slots are optional and activity is a prefix. A disk has one-hot peg variables before and after each of its slots. An active slot changes the peg; an inactive slot preserves it.

A Boolean variable represents the ordering of each pair of slots on distinct disks. Slots of a single disk are in their natural order. For every triple, two clauses prohibit the two directed three-cycles. A tournament with no directed three-cycle is a strict total order. All inactive slots follow all active slots; inactive slots are sorted by their fixed indices. This convention removes only artificial inactive-slot permutations.

For an active event e of disk d and each smaller disk s, exactly one stage j of s is determined by the total order: s's first j slots precede e, and its remaining slots follow e. Conditional clauses prohibit the peg of s at stage j from being either the source or the destination of e. These are exactly the Hanoi legality conditions; larger disks impose no condition.

The `minimal` option additionally encodes normalization 4. If d repeats, another disk's first event must precede d's first event. Every active optional event must have some other active event after it. Thus neither the first nor last globally moved disk repeats.

### Completeness

Take the shortest path normalized above. Assign its actual moves to the corresponding slots, make remaining slots inactive, append inactive slots in index order, and assign all peg and order variables according to that extended sequence. All one-hot, activity, order, symmetry, legality and minimality clauses hold. Auxiliary variables witnessing later active events can be set using an actual later event. Therefore a genuine counterexample would satisfy the CNF.

### Soundness and positive controls

Conversely, a satisfying model orders the active slots into a legal essential path by the legality clauses. `continue_sat_event_replay.py` independently reconstructs and simulates that physical path. The four-peg ten-disk positive control was SAT and replayed as a legal 19-move path. A separate five-peg twenty-disk control with ten one-move and ten two-move disks was SAT and replayed as a legal 30-move path. These controls are checks of the implementation, not replacements for the completeness argument.

## Verified files and exact outcome

| Item | Result |
|---|---|
| Generator invocation | `python continue_sat_cap3_event_encoder.py 4 11 continue_sat_event4_11 -1 minimal` |
| Formula | 864 variables, 12,370 clauses |
| Solver | CaDiCaL, commit `e4d9bd93af444c6575a908a24da2c4130cb2a1c7` |
| Solver result | `s UNSATISFIABLE`, exit code 20 |
| Solver wall time | 102.37 seconds |
| Binary DRAT proof | 127,856,528 bytes |
| Independent checker | drat-trim, commit `2e3b2dc0ecf938addbd779d42877b6ed69d9a985` |
| Checker result | `s VERIFIED`, exit code 0 |
| Checker time | 112.242 seconds |
| Core verification | 1,146,647 lemmas, 43,299,235 resolution steps, zero RAT lemmas |

CNF SHA-256:

```text
e9a3c961e7128e6c57932c345c57cba163ee201c56e6d8418d2f0340a21a3b90
```

Uncompressed proof SHA-256:

```text
c418498e6577e05d5bd064abc8f053be00a885d21c8d960ebbfe69554975f35e
```

Frozen generator SHA-256:

```text
075ea4814c7ad4661f3a5100ab8f09657fb9afd6eda28f78b0f4062cfb77ec4b
```

Compressed proof SHA-256 (`continue_sat_event4_11.drat.gz`, approximately 62 MiB):

```text
88d2b591b97fd888b90c45198cb7ce3483cf0d4f0f2345e30abbece51c0778e8
```

The current generator was used to regenerate `continue_sat_reproduce4_11.cnf`; its SHA-256 equals the originally verified CNF exactly.

To check the existing certificate:

```bash
./continue_sat_drat_trim/drat-trim continue_sat_event4_11.cnf continue_sat_event4_11.drat
```

To regenerate and solve:

```bash
python continue_sat_cap3_event_encoder.py 4 11 continue_sat_reproduce4_11 -1 minimal
./continue_sat_cadical/build/cadical -t 300 continue_sat_reproduce4_11.cnf continue_sat_reproduce4_11.drat
./continue_sat_drat_trim/drat-trim continue_sat_reproduce4_11.cnf continue_sat_reproduce4_11.drat
```

The original logs are `continue_sat_event4_11_cadical.log` and `continue_sat_event4_11_drat_check.log`. The proof is also supplied as a losslessly compressed `.drat.gz` file.

## Additional searches: time limits, not UNSAT results

Two further searches were performed after the verified result: an event encoding with the `minimal` clauses removed (558 variables, 11,740 clauses), and a separate time-indexed encoding (2,741 variables, 23,169 clauses) with only the largest disk normalized to one move, using 31 time slots. Both reached their 300-second wall-time limit without deciding SAT or UNSAT. These are **UNKNOWN**, and their partial proof files are not UNSAT certificates. Their logs are `continue_sat_plain4_11_cadical.log` and `continue_sat_time4_11_cadical.log`.

Earlier MiniSat output files named `continue_sat_event4_11.out` and `continue_sat_event4_11.log` also contain an inconclusive timed-out search. They must not be confused with the independently verified CaDiCaL and drat-trim logs named above.
