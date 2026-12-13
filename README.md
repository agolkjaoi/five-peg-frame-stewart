# Five-peg Frame–Stewart optimality in Lean

**English** · [日本語](README.ja.md)

[**The main theorem**](lean/HanoiReplayFiveExact.lean) proves that the minimum number of legal moves between two distinct tower pegs is $H_5(n)=F_5(n)$ for **every** $n\ge0$. It also gives $4\Gamma_5(n)=F_5(n)+9$ for $n\ge4$. Here $\Gamma_5$ minimizes the length of a path that moves every disk at least once, with both endpoints free.

| Lean theorem in `Hanoi.Replay` | What it proves |
| --- | --- |
| `five_exact` | A legal transfer of exactly $F_5(n)$ moves exists for any two distinct pegs. Every legal transfer between them takes at least that many moves. |
| `five_essential_exact` | An essential path attains the stated cost. Every essential path satisfies the matching lower bound. |
| `five_distance` | The minimum tower distance in the project's general notation is `Propagation.distance 2 n = frameFive n`. The index is the peg count minus three. |

## Verify the result

From a fresh checkout with [Lean 4.19.0](lean-toolchain), run

~~~sh
lake build HanoiReplayFiveExact
lake env lean checks/CheckFivePeg.lean
lake env lean --run checks/ReplayFiveKernel.lean
~~~

The [statement check](checks/CheckFivePeg.lean) prints the move rules and theorem types, proves that the split costs satisfy the usual minimum recurrences, and reports the axioms. Both main theorems use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel check](checks/ReplayFiveKernel.lean) rechecks the proof declarations over a fresh Lean environment with `Init` and `Std`. The proof requires no finite search, numerical cutoff or external mathematical hypothesis.

[**How to review the proof**](docs/en/five-exact.md) · [Mathematical argument](docs/en/grosu-replay.md) · [Four-peg results](lean/HanoiReplayFourExact.lean)

The Lean proof cuts a path into two parts and replays subsequences of peg pairs. Induction on the slope of the lower bound allows arbitrary replay sizes. The manuscript also discusses a stronger restriction on these sizes. Independent review of the formal statement and the exposition is welcome.

**Successive clearings.** [`five_successive`](lean/HanoiReplaySuccessive.lean) gives $4R_5(L)\ge F_5(L+4)-7$ for every $L\ge0$ by adding four larger disks. Run `lake build HanoiReplaySuccessive` for this corollary.

## Other research questions

| Question | Where to start |
| --- | --- |
| Can a finite word problem suffice? | The earlier [conjecture P](docs/en/grosu-subwords.md) requires at most **212 active disks per arm**. This counts disks in an auxiliary problem. P remains open. |
| How far does replay extend? | The [general reduction](docs/en/general-peg-replay.md) gives a sufficient inequality $Q_p$. Under the lower-peg assumptions, [ordered projections](docs/en/replay-layers.md) cover zero or one shared disk. A [counterexample](docs/en/replay-layers.md#4-why-the-original-v3-is-false) rules out the unrestricted auxiliary lemma $V_3$. |
| What remains on six pegs? | With exactly two shared disks, the [conditional argument](docs/en/two-shared.md) leaves an alternating pattern of peg ownership. This case and the general problem with more shared disks remain open. |

## Earlier bounds and finite searches

These independent arguments document how the search range shrank before the all-size proof. Verification notes in this section concern the specific earlier methods.

| Result | Evidence and scope |
| --- | --- |
| **Grosu’s five-peg conjecture** | A [computer-assisted manuscript](docs/en/grosu-gaps.md) bounds the first failure for paths with free endpoints by **1,140 disks**. Lean checks the cut and reinsertion lemmas. The all-size proof covers this entire range. |
| **Successive clearings** | For $R_5(L)$, the cost of clearing $(0,4),(0,3),(0,2),(0,1)$ in order, the [first failure](docs/en/gap-bounds.md) of $4R_5(L)\ge F_5(L+4)-7$ would have at most **1,326 disks**. |
| **Optimal through 35 disks** | A four-peg, eleven-disk UNSAT certificate and the same-size transfer inequality give **223 moves at 27 disks** and **351 at 35**. The path-to-CNF reduction is a manuscript argument. [Proof and reproduction](docs/en/through-35.md) · [Certificate](checks/fs-through-35/) |
| **21 through 26 disks** | The notes and finite searches give minimum transfer lengths of **127, 143, 159, 175, 191 and 207** moves, respectively. For 26 disks, a 103-move evacuation gives a 207-move transfer. A separate search and argument exclude evacuations of 102 moves or fewer. [Proof outline and reproduction guide](docs/en/finite-search.md) |
| **11,478,429,700 disks** | [Lean proves](lean/HanoiReplayCutoff.lean) without any external mathematical assumption that **if the conjecture fails, its smallest counterexample is at most this size**. The replay proof bypasses this finite check. [The two proofs of the cutoff](docs/en/cutoff.md#the-lean-theorem) |
| **36 and 37 disks** | The manuscript obtains **383 and 415 moves** by tracking one virtual disk. The checker tests the arithmetic and a finite model with at most three representatives. The path reductions still need formal verification. [Proof and reproduction](docs/en/five-peg-36-37.md) |
| **38 disks** | The manuscript obtains **447 moves**. A finite model with up to five representatives reduces the last cases to a 20-disk evacuation with prescribed move counts. [Proof and checks](docs/en/five-peg-38.md) |
| **39 disks and beyond** | The manuscript gives **479 moves at 39 disks** and $H_5(n)\ge24n-457$ for $n\ge39$. Lean verifies [a general bound on moves between selected boards](lean/HanoiSnapshots.lean) and its six-board case. The full proof awaits independent review and formal verification. [Proof and checks](docs/en/five-peg-snapshots.md) |
| **All-size recursion** | $H_5(n)\ge\max(24n-489,32n-889)$. Extract a short subsequence from three large disks and track small disks off a destination peg. [Proof and remaining gap](docs/en/five-peg-slope24.md) |
| **40 through 23,652 disks** | Earlier candidate interval for a first failure of the Frame–Stewart tower transfer conjecture from the manuscript and integer checks. The numerical cutoff still needs a Lean proof. [Through 39](docs/en/five-peg-snapshots.md) · [Combined cutoff](docs/en/cutoff.md#combining-the-four-peg-certificate-with-loop-erasure) |

The lower bound $\Gamma_5(n)\ge 4n-50$ counts the pegs missed by disks that move at most three times. Combining it with loop erasure in the larger disks' projected path lowers the previous cutoff of 23,653 by one. [Integer checker](checks/verify-five-peg-cutoff.cjs)

The earlier argument gives $H_p(n)\ge 4\Gamma_p(n)-2p+1$ for $p\ge3$. Here $\Gamma_p(n)$ is the shortest path moving every disk at least once with both endpoints free. This transfers the new bound to the tower at the same disk count. [English derivation](docs/en/README.md#essential-paths-at-the-same-disk-count) · [Original Japanese note](checks/research-2026-12-12/five_peg_research_2026-12-12_ja.md)

For arbitrary sizes, it would suffice to show that some shortest evacuation has a destination where every disk that visits it also finishes. The structural notes explain this criterion, exhibit a 188-move counterexample to a bound using peak occupancy, and rule out six fixed block strategies at every size. [Global approaches and experiments](checks/global-routes/)

For fixed $p\ge5$, a manuscript argument excludes a first failure at all sufficiently large disk counts, assuming optimality on $p-1$ pegs. It does not compute the general cutoff. The gathering, tracking and blocked-peg constructions have Lean proofs. [Fixed-peg finite reduction](docs/en/general-peg-essential.md)

A separate argument reduces the conjecture for **all peg counts** to a relative lower bound along one sequence of transfers with $m+3$ pegs. A single counterexample saves a positive fraction of the FS cost on every sufficiently large member of the sequence. Lean verifies the finite propagation inequality and the implication $\Gamma_5(42)\ge146\Rightarrow H_5(27)=223$. The limiting argument is in the manuscript. The general relative bound remains open. [The new proof](checks/CheckFivePeg.lean) gives the exact value $\Gamma_5(42)=146$. [Proof and the 27-disk example](docs/en/general-peg-propagation.md)

For essential paths with free endpoints, put $J=\binom{p+1}3$. Each of the first **three** disks beyond $J$ adds exactly four moves for every $p\ge4$. At the third offset the exact costs on five, six and seven pegs are 42, 67 and 103. The manuscript reduces the third offset to boards with at most six pegs and uses finite proofs checked by Lean's LRAT checker. The four-peg certificate alone gives **$118\le\Gamma_5(42)\le146$**. At arbitrary offsets the slope-four lower bound holds whenever the missing-single pairs and unused triples are pairwise disjoint. [Proofs and certificate checks](docs/en/general-peg-short-trips.md)

For **every $p\ge3$**, Lean verifies FS optimality through **$\binom{p+1}{3}$ disks**. The proof counts the moves needed to evacuate a tower onto $q$ prescribed pegs. Beyond this range, any first counterexample must satisfy a further condition. For each occupied final peg $C$, disks ending outside $C$ must at some instant occupy every non-source peg. The instant can differ for each $C$. [Evacuation bound and first-counterexample condition](docs/en/general-peg-evacuation.md)

The manuscript extends optimality to **$\binom{p+1}{3}+5$ disks for every $p\ge3$**, giving $H_6(40)=289$ and $H_7(61)=431$. With $J=\binom{p+1}{3}$ it gives $H_p(J+e)\ge F_p(J)+12e+4\min(e,5)$ for all $e\ge0$. The induction uses Bousch's four-peg result and the project's five-peg bounds. Lean verifies the cut, matching, peg replay and tracking lemmas, including the simultaneous replacement of several two-move visits by direct moves. The general interval count and the final induction are manuscript proofs. [Fifth disk and a split test at any level](docs/en/general-peg-fifth-disk.md) · [First four disks beyond the boundary](docs/en/general-peg-outside-intervals.md)

At any FS level, consider the large moves needed before a given peg can finish receiving large disks. Moves using disjoint pegs may be postponed. If that history leaves two or more pegs available, fictitious small disks can wait on several pegs at once. This gives a lower bound on the actual large moves and excludes one class of candidates at six pegs and 41 disks. Lean checks the reordering and the lower bound for arbitrary peg and disk counts. [Proof, first-counterexample condition and 41-disk example](docs/en/general-peg-move-order.md)

## Reproduce earlier checks

For the [1,140-disk bound](docs/en/grosu-gaps.md), run these Python 3 checks from the repository root. The first two cover earlier cut and weight estimates. The last reruns the checks for the [1,771-disk bound](docs/en/grosu-levels.md) before checking the new intervals. The path arguments and the infinite tail are in the manuscripts.

~~~sh
python checks/verify-grosu-cut.py
python checks/verify-grosu-switch.py
python checks/verify-grosu-gaps.py
~~~

For the [successive clearing bound](docs/en/gap-bounds.md), run `python checks/verify-gap-bounds.py`. This includes the checks for the [earlier 5,843-disk bound](docs/en/r5-cutoff.md). The last gap in the auxiliary table is at $N=1330$, corresponding to $L=N-4=1326$.

The following replay tests use the Python standard library (tested on Python 3.10, assertions enabled). They check scalar identities, concrete replays, sampled cuts and the obstruction to $V_3$. Their scope is described in the [research guide](docs/en/README.md#replay-and-shared-disks).

~~~sh
python checks/verify-grosu-subwords.py
python checks/verify-grosu-replay.py
python checks/verify-general-replay.py
python checks/verify-replay-layers.py
python checks/verify-virtual-obstruction.py
python checks/verify-two-shared.py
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

The build checks all Lean modules listed in [lakefile.toml](lakefile.toml). The second command replays the 103-move witness. The third checks level 52 and repeats the size calculation using levels 50 and 51. Omit the two arguments to check all 4,044 levels from 52 through 4095. For the 26-disk lower bound, you can replay the final search from the supplied data or regenerate the intermediate sets. [Finite search instructions](docs/en/finite-search.md#reproduce-the-26-disk-result)

## Read the proofs

The [illustrated Japanese guide](output/pdf/five-peg-large-cutoff-guide-ja.pdf) explains the original 11,478,429,700-disk theorem in 17 pages, with links to the Lean sources at the cited revision. The [English cutoff guide](docs/en/cutoff.md) also describes the later numerical refinements.

- **Review the earlier cutoff.** Start with the statement about the smallest counterexample, then follow its dependencies back to the four-peg replay theorem. The guide explains how the proof derives Grosu’s lower bounds and handles both the saturated and interior cases. [Cutoff proof guide](docs/en/cutoff.md)
- **Review the computations.** The guide explains evacuation, why the search may delete a disk, and what each part of the 26-disk check establishes. [Finite search guide](docs/en/finite-search.md)
- **Explore a particular argument.** The English guide gives the question and result of every Japanese research note, with links to the detailed derivations. [Guide to the research notes](docs/en/README.md)

The [Lean sources](lean/), [Node.js and C++ checkers](checks/), and [compressed search data](data/) are included here. AI assisted with the arguments, implementation and writing. Independent reproduction and review of the formalization, manuscripts and computations are welcome.
