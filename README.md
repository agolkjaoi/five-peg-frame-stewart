# The five-peg Frame–Stewart conjecture

**English** · [日本語](README.ja.md)

How many moves does it take to transfer a tower of $n$ disks between two of five pegs? One move takes the top disk from one peg and puts it on another, always with smaller disks above larger ones. Let $H_5(n)$ be the minimum over all legal transfers and $F_5(n)$ the number of moves given by the best Frame–Stewart split. The conjecture says $H_5(n)=F_5(n)$ for every $n$. The construction gives the upper bound. This project studies the lower bound.

## Results and open questions

| Result | Evidence and scope |
| --- | --- |
| **Grosu’s five-peg conjecture** | A [computer-assisted manuscript](docs/en/grosu-gaps.md) bounds the first failure for paths with free endpoints by **1,140 disks**. Lean checks the cut and reinsertion lemmas. The finite range remains open. |
| **Optimal through 35 disks** | A four-peg, eleven-disk UNSAT certificate and the same-size transfer inequality give **223 moves at 27 disks** and **351 at 35**. The path-to-CNF reduction is a manuscript argument. [Proof and reproduction](docs/en/through-35.md) · [Certificate](checks/fs-through-35/) |
| **21 through 26 disks** | The notes and finite searches give minimum transfer lengths of **127, 143, 159, 175, 191 and 207** moves, respectively. For 26 disks, a 103-move evacuation gives a 207-move transfer. A separate search and argument exclude evacuations of 102 moves or fewer. [Proof outline and reproduction guide](docs/en/finite-search.md) |
| **11,478,429,700 disks** | Assuming Bousch’s four-peg distance theorem (Theorem 2.9), Lean proves that **if the conjecture fails, its smallest counterexample is at most this size**. Lower bounds for every size through the cutoff would therefore settle all sizes. That finite check is open. [The exact theorem and its assumption](docs/en/cutoff.md#the-lean-theorem) |
| **36 and 37 disks** | The manuscript obtains **383 and 415 moves** by tracking one virtual disk. The checker tests the arithmetic and a finite model with at most three representatives. The path reductions still need formal verification. [Proof and reproduction](docs/en/five-peg-36-37.md) |
| **38 disks** | The manuscript obtains **447 moves**. A finite model with up to five representatives reduces the last cases to a 20-disk evacuation with prescribed move counts. [Proof and checks](docs/en/five-peg-38.md) |
| **39 disks and beyond** | The manuscript gives **479 moves at 39 disks** and $H_5(n)\ge24n-457$ for $n\ge39$. Lean verifies [a general bound on moves between selected boards](lean/HanoiSnapshots.lean) and its six-board case. The full proof awaits independent review and formal verification. [Proof and checks](docs/en/five-peg-snapshots.md) |
| **All-size recursion** | $H_5(n)\ge\max(24n-489,32n-889)$. Extract a short subsequence from three large disks and track small disks off a destination peg. [Proof and remaining gap](docs/en/five-peg-slope24.md) |
| **40 through 23,652 disks** | Remaining interval for a first failure of the Frame–Stewart tower transfer conjecture from the manuscript and integer checks. The numerical cutoff still needs a Lean proof. [Through 39](docs/en/five-peg-snapshots.md) · [Combined cutoff](docs/en/cutoff.md#combining-the-four-peg-certificate-with-loop-erasure) |

The lower bound $\Gamma_5(n)\ge 4n-50$ counts the pegs missed by disks that move at most three times. Combining it with loop erasure in the larger disks' projected path lowers the previous cutoff of 23,653 by one. [Integer checker](checks/verify-five-peg-cutoff.cjs)

The earlier argument gives $H_p(n)\ge 4\Gamma_p(n)-2p+1$ for $p\ge3$. Here $\Gamma_p(n)$ is the shortest path moving every disk at least once with both endpoints free. This transfers the new bound to the tower at the same disk count. [English derivation](docs/en/README.md#essential-paths-at-the-same-disk-count) · [Original Japanese note](checks/research-2026-12-12/five_peg_research_2026-12-12_ja.md)

For arbitrary sizes, it would suffice to show that some shortest evacuation has a destination where every disk that visits it also finishes. The new structural notes explain this criterion, exhibit a 188-move counterexample to a bound using peak occupancy, and rule out six fixed block strategies at every size. [Global approaches and experiments](checks/global-routes/)

For fixed $p\ge5$, a manuscript argument excludes a first failure at all sufficiently large disk counts, assuming optimality on $p-1$ pegs. It does not compute the general cutoff. The gathering, tracking and blocked-peg constructions have Lean proofs. [Fixed-peg finite reduction](docs/en/general-peg-essential.md)

A separate argument reduces the conjecture for **all peg counts** to a relative lower bound along one sequence of transfers with $m+3$ pegs. A single counterexample saves a positive fraction of the FS cost on every sufficiently large member of the sequence. Lean verifies the finite propagation inequality and the implication $\Gamma_5(42)\ge146\Rightarrow H_5(27)=223$. The limiting argument is in the manuscript. Both the general relative lower bound and the 146-move lower bound remain open. [Proof and the 27-disk example](docs/en/general-peg-propagation.md)

For essential paths with free endpoints, put $J=\binom{p+1}3$. Each of the first **three** disks beyond $J$ adds exactly four moves for every $p\ge4$. At the third offset the exact costs on five, six and seven pegs are 42, 67 and 103. The manuscript reduces the third offset to boards with at most six pegs and uses finite proofs checked by Lean's LRAT checker. The new four-peg certificate raises the lower bound at 42 disks to **$118\le\Gamma_5(42)\le146$**. At arbitrary offsets the slope-four lower bound holds whenever the missing-single pairs and unused triples are pairwise disjoint. [Proofs and certificate checks](docs/en/general-peg-short-trips.md)

For **every $p\ge3$**, Lean verifies FS optimality through **$\binom{p+1}{3}$ disks**. The proof counts the moves needed to evacuate a tower onto $q$ prescribed pegs. Beyond this range, any first counterexample must satisfy a further condition. For each occupied final peg $C$, disks ending outside $C$ must at some instant occupy every non-source peg. The instant can differ for each $C$. [Evacuation bound and first-counterexample condition](docs/en/general-peg-evacuation.md)

The manuscript extends optimality to **$\binom{p+1}{3}+5$ disks for every $p\ge3$**, giving $H_6(40)=289$ and $H_7(61)=431$. With $J=\binom{p+1}{3}$ it gives $H_p(J+e)\ge F_p(J)+12e+4\min(e,5)$ for all $e\ge0$. The induction uses Bousch's four-peg result and the project's five-peg bounds. Lean verifies the cut, matching, peg replay and tracking lemmas, including the simultaneous replacement of several two-move visits by direct moves. The general interval count and the final induction are manuscript proofs. [Fifth disk and a split test at any level](docs/en/general-peg-fifth-disk.md) · [First four disks beyond the boundary](docs/en/general-peg-outside-intervals.md)

At any FS level, consider the large moves needed before a given peg can finish receiving large disks. Moves using disjoint pegs may be postponed. If that history leaves two or more pegs available, fictitious small disks can wait on several pegs at once. This gives a lower bound on the actual large moves and excludes one class of candidates at six pegs and 41 disks. Lean checks the reordering and the lower bound for arbitrary peg and disk counts. [Proof, first-counterexample condition and 41-disk example](docs/en/general-peg-move-order.md)

## Reproduce the checks

For the [1,140-disk bound](docs/en/grosu-gaps.md), run these Python 3 checks from the repository root. The first two cover earlier cut and weight estimates. The last reruns the checks for the [1,771-disk bound](docs/en/grosu-levels.md) before checking the new intervals. The path arguments and the infinite tail are in the manuscripts.

~~~sh
python checks/verify-grosu-cut.py
python checks/verify-grosu-switch.py
python checks/verify-grosu-gaps.py
~~~

To reproduce the 35-disk argument, use Python 3 and the pinned drat-trim checker. The remaining Python scripts use the Python standard library. [Requirements and commands](docs/en/through-35.md#reproduction-and-scope)

~~~sh
python checks/verify-through-35.py --checker /path/to/drat-trim
python checks/verify-five-peg-36-37.py
python checks/verify-five-peg-slope24.py
python checks/verify-five-peg-38.py
python checks/verify-five-peg-39.py
python checks/verify-five-peg-snapshots.py
~~~

From the repository root, with Lean 4.19.0 (pinned in [lean-toolchain](lean-toolchain)) and Node.js installed, run

~~~sh
lake build
node checks/verify26-witness.cjs
node checks/verify-five-peg-cutoff.cjs 52 52
~~~

The build checks the 36 Lean modules. The second command replays the 103-move witness. The third checks level 52 and repeats the size calculation using levels 50 and 51. Omit the two arguments to check all 4,044 levels from 52 through 4095. For the 26-disk lower bound, you can replay the final search from the supplied data or regenerate the intermediate sets. [Finite search instructions](docs/en/finite-search.md#reproduce-the-26-disk-result)

## Read the proofs

- **Review the Lean result.** Start with the statement about the smallest counterexample, then follow its dependencies back to Bousch. The guide explains how the proof derives Grosu’s lower bounds and handles both the saturated and interior cases. [Cutoff proof guide](docs/en/cutoff.md)
- **Review the computations.** The guide explains evacuation, why the search may delete a disk, and what each part of the 26-disk check establishes. [Finite search guide](docs/en/finite-search.md)
- **Explore a particular argument.** The English guide gives the question and result of every Japanese research note, with links to the detailed derivations. [Guide to the research notes](docs/en/README.md)

The [Lean sources](lean/), [Node.js and C++ checkers](checks/), and [compressed search data](data/) are included here. AI assisted with the arguments, implementation and writing. The manuscript and computations await independent reproduction and peer review.
