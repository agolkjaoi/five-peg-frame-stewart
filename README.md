# The five-peg Frame–Stewart conjecture

**English** · [日本語](README.ja.md)

How many moves does it take to transfer a tower of $n$ disks between two of five pegs? One move takes the top disk from one peg and puts it on another, always with smaller disks above larger ones. Let $H_5(n)$ be the minimum over all legal transfers and $F_5(n)$ the number of moves given by the best Frame–Stewart split. The conjecture says $H_5(n)=F_5(n)$ for every $n$. The construction gives the upper bound. This project studies the lower bound.

## Results and open questions

| Result | Evidence and scope |
| --- | --- |
| **21 through 26 disks** | The notes and finite searches give minimum transfer lengths of **127, 143, 159, 175, 191 and 207** moves, respectively. For 26 disks, a 103-move evacuation gives a 207-move transfer. A separate search and argument exclude evacuations of 102 moves or fewer. [Proof outline and reproduction guide](docs/en/finite-search.md) |
| **11,478,429,700 disks** | Assuming Bousch’s four-peg distance theorem (Theorem 2.9), Lean proves that **if the conjecture fails, its smallest counterexample is at most this size**. Lower bounds for every size through the cutoff would therefore settle all sizes. That finite check is open. [The exact theorem and its assumption](docs/en/cutoff.md#the-lean-theorem) |
| **27 through 23,658 disks** | The manuscript bounds the size of a *smallest* counterexample by checking levels 52 through 4095 and the portions of levels 50 and 51 above 23,658 disks. This cutoff still needs a Lean proof. The cases in this interval remain open in the project, starting with 27 disks. [How the smaller cutoff is computed](docs/en/cutoff.md#the-smaller-cutoff) |

If a smallest counterexample has 23,654 through 23,658 disks, each of the three evacuation destinations must hold at least 21 disks from the small group. This group consists of the smallest final bottom disk and all disks smaller than it. [Cutoffs by final configuration](docs/en/cutoff.md#how-many-pegs-hold-small-disks-at-the-end)

## Reproduce the checks

From the repository root, with Lean 4.19.0 (pinned in [lean-toolchain](lean-toolchain)) and Node.js installed, run

~~~sh
lake build
node checks/verify26-witness.cjs
node checks/verify-five-peg-cutoff.cjs 52 52
~~~

The build checks the 21 Lean modules. The second command replays the 103-move witness. The third checks level 52 and repeats the size calculation using levels 50 and 51. Omit the two arguments to check all 4,044 levels from 52 through 4095. For the 26-disk lower bound, you can replay the final search from the supplied data or regenerate the intermediate sets. [Finite search instructions](docs/en/finite-search.md#reproduce-the-26-disk-result)

## Read the proofs

- **Review the Lean result.** Start with the statement about the smallest counterexample, then follow its dependencies back to Bousch. The guide explains how the proof derives Grosu’s lower bounds and handles both the saturated and interior cases. [Cutoff proof guide](docs/en/cutoff.md)
- **Review the computations.** The guide explains evacuation, why the search may delete a disk, and what each part of the 26-disk check establishes. [Finite search guide](docs/en/finite-search.md)
- **Explore a particular argument.** The English guide gives the question and result of every Japanese research note, with links to the detailed derivations. [Guide to the research notes](docs/en/README.md)

The [Lean sources](lean/), [Node.js and C++ checkers](checks/), and [compressed search data](data/) are included here. AI assisted with the arguments, implementation and writing. The manuscript and computations await independent reproduction and peer review.
