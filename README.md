# Frame–Stewart optimality for every peg count in Lean

**English** · [日本語](README.ja.md)

[**Main proof guide**](docs/en/potential-lean.md) · [Theorems](lean/HanoiPotentialExact.lean) · [Source-only verification ZIP](output/review/frame_stewart_potential_lean.zip) · [Statement check](checks/CheckPotential.lean) · [Kernel replay](checks/ReplayPotentialKernel.lean)

For **every $p\ge3$ and $n\ge0$**, the minimum number of moves between towers on any two distinct pegs equals the Frame–Stewart recurrence. The minimum $\Gamma_p(n)$ for moving every disk at least once, with both endpoints free, is also determined.

$$
H_p(n)=F_p(n),\qquad
\Gamma_p(n)=
\begin{cases}
n & n<p-1,\\
(F_p(n)+2p-1)/4 & n\ge p-1.
\end{cases}
$$

## Main proof using the first and last moves of the smallest disk

Let $W$ record the unordered pair of pegs used at each move. For a fixed weight $v=2^t$, minimize the word length plus a correction over partitions of $W$ to obtain $\Phi(W)$. When the smallest disk moves at least once, deleting all of its moves gives a word $W'$. The [key lemma `phi_drop`](lean/HanoiPotential.lean) proves

$$
\Phi(W')+2v\le\Phi(W).
$$

Choose an optimal partition before deletion. The first and last intervals in which the smallest disk moves contribute $v$ each, even when both payments come from the same interval. After deletion the induced partition gives an upper bound on the new minimum. The [proof guide](docs/en/potential-lean.md) explains how this doubles the weight in the essential-path lower bound.

In [`Hanoi.Replay.AllPegWitness.Potential`](lean/HanoiPotentialExact.lean), `frame_stewart_exact` and `grosu_exact` give attaining legal paths and universal lower bounds. Both proofs share the [definition of $F_p$ and the uniqueness proof for the recurrence](lean/HanoiAllExact.lean).

## Verify the main proof

With [Lean 4.19.0](lean-toolchain), run these commands from the repository root or the extracted [main proof ZIP](output/review/frame_stewart_potential_lean.zip).

~~~sh
lake build HanoiPotentialExact HanoiPotentialFormula
lake env lean checks/CheckPotential.lean
lake env lean --run checks/ReplayPotentialKernel.lean
~~~

Both final theorems use only `propext`, `Classical.choice` and `Quot.sound`. [Kernel replay](checks/ReplayPotentialKernel.lean) verifies 925 declarations over `Init` and `Std`, including the recurrence, its uniqueness, the potential formula and the final theorems. It rejects dependencies on the earlier doubling theorem, boundary payments or final results. No finite search is required.

From the repository, run `python checks/pack-all-lean.py --potential --check` to compare every archived file with its source. Omit `--check` to rebuild the ZIP.

## Earlier interval induction and citation

The DOI below identifies the archived interval proof. The potential proof has its own [verification ZIP](output/review/frame_stewart_potential_lean.zip).

**Cite the verified archive** · [Zenodo v1.0.0 · DOI 10.5281/zenodo.25256920](https://doi.org/10.5281/zenodo.25256920) · [All versions](https://doi.org/10.5281/zenodo.25256919) · [Citation metadata](CITATION.cff)

[**Theorems**](lean/HanoiAllExact.lean) · [Proof guide](docs/en/all-peg-lean.md) · [Source-only verification ZIP](output/review/frame_stewart_all_lean.zip) · [Statement check](checks/CheckAllExact.lean) · [Kernel replay](checks/ReplayAllKernel.lean)

[Original manuscript and tests](output/review/frame_stewart_all_proofs.zip) · [Manuscript review and changes in the Lean argument](docs/en/all-peg-witness-review.md) · [Intermediate checks](checks/CheckAllPegWitness.lean) · [Rebuild the verification archive](checks/pack-all-lean.py)

## Earlier proofs for individual peg counts

**Six pegs in Lean** · [All sizes](lean/HanoiSixExact.lean) · [Proof and checks](docs/en/replay-switch.md) · [Earlier manuscript](docs/en/six-replay-five.md) · [Archive of the manuscript review materials](output/review/START-HERE.md)

**Earlier seven-peg manuscript** · [Manuscript and appendices](docs/seven/README.md) · [Review and sharp example for shared disks](docs/en/seven-proof-review.md) · [Conditional Lean proofs](checks/CheckSevenManuscript.lean) · [Original ZIP with checks](output/review/frame_stewart_seven_proofs.zip)

[**The five-peg proof**](lean/HanoiReplayFiveExact.lean) proves that the minimum number of legal moves between two distinct tower pegs is $H_5(n)=F_5(n)$ for **every** $n\ge0$. It also gives $4\Gamma_5(n)=F_5(n)+9$ for $n\ge4$. Here $\Gamma_5$ minimizes the length of a path that moves every disk at least once, with both endpoints free.

| Lean theorem in `Hanoi.Replay` | What it proves |
| --- | --- |
| `five_exact` | A legal transfer of exactly $F_5(n)$ moves exists for any two distinct pegs. Every legal transfer between them takes at least that many moves. |
| `five_essential_exact` | An essential path attains the stated cost. Every essential path satisfies the matching lower bound. |
| `five_distance` | The minimum tower distance in the project's general notation is `Propagation.distance 2 n = frameFive n`. The index is the peg count minus three. |

### Verify the earlier five-peg proof

From a fresh checkout with [Lean 4.19.0](lean-toolchain), run

~~~sh
lake build HanoiReplayFiveExact
lake env lean checks/CheckFivePeg.lean
lake env lean --run checks/ReplayFiveKernel.lean
~~~

The [statement check](checks/CheckFivePeg.lean) prints the move rules and theorem types, proves that the split costs satisfy the usual minimum recurrences, and reports the axioms. Both main theorems use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel check](checks/ReplayFiveKernel.lean) rechecks the proof declarations over a fresh Lean environment with `Init` and `Std`. The proof requires no finite search, numerical cutoff or external mathematical hypothesis.

[**Japanese illustrated guide (24 pages)**](output/pdf/five-peg-proof-guide-ja.pdf) · [Earlier guide via propagation (28 pages)](output/pdf/five-peg-final-proof-ja.pdf) · [**How to review the proof**](docs/en/five-exact.md) · [Mathematical argument](docs/en/grosu-replay.md) · [Four-peg results](lean/HanoiReplayFourExact.lean)

The Lean proof cuts a path into two parts and replays subsequences of peg pairs. Induction on the slope of the lower bound allows arbitrary replay sizes. The manuscript also discusses a stronger restriction on these sizes. Independent review of the formal statement and the exposition is welcome.

**Successive clearings.** [`five_successive`](lean/HanoiReplaySuccessive.lean) gives $4R_5(L)\ge F_5(L+4)-7$ for every $L\ge0$ by adding four larger disks. Run `lake build HanoiReplaySuccessive` for this corollary.

**A direct proof at the same disk count.** The [24-page guide](output/pdf/five-peg-proof-guide-ja.pdf) and its [Lean check](checks/CheckFiveDirect.lean) combine the lower bound on essential paths with a [comparison valid on any number of pegs](lean/HanoiTowerClip.lean). For $n\ge4$ the endpoints of this chain agree.

$$
F_5(n)+9\le 4\Gamma_5(n)\le H_5(n)+9\le F_5(n)+9.
$$

For example, $\Gamma_5(27)\ge58$ gives $H_5(27)\ge223$. To verify this route, run `lake build HanoiTowerClip` and `lake env lean checks/CheckFiveDirect.lean`. The [two-peg parking theorem](docs/en/five-exact.md#parking-on-two-prescribed-pegs) also holds for every five-peg tower size.

## Earlier results beyond five pegs

The bounds and computational assumptions below refer to the earlier approaches. The all-peg proof covers these peg counts and disk counts directly.

The [six-peg Lean theorems](lean/HanoiFreeConclusion.lean) cover every disk count. The [path decomposition, copying and all positive replay prices](docs/en/replay-switch.md) use only standard axioms. The initial bound uses `native_decide` to check the [five-peg certificate on 21 disks](docs/en/free-slots.md). The [kernel replay](checks/ReplaySixKernel.lean) checks both the positive prices and the implication from acceptance of any certificate to the two results. Independent review is pending.

~~~sh
lake build HanoiSixExact
lake env lean checks/CheckSixPeg.lean
lake env lean checks/CheckReplaySwitchComplete.lean
lake env lean --run checks/ReplaySixKernel.lean
~~~

| Problem | Earlier result | Evidence |
| --- | --- | --- |
| Six-peg tower transfers | $H_6(n)=F_6(n)$ for all $n\ge0$. | [`Replay.six_exact`](lean/HanoiSixExact.lean) gives a matching path for each pair and the lower bound for every legal transfer. |
| Six-peg essential paths | $\Gamma_6(n)=n$ for $n<5$ and $4\Gamma_6(n)=F_6(n)+11$ for $n\ge5$. | [`Replay.six_essential_exact`](lean/HanoiSixExact.lean) gives a lower bound and a matching legal path with free endpoints. |
| Seven-peg towers and essential paths | Through 126 disks | [Two finite searches and a Lean implication](docs/en/offset-six.md) |
| Seven-peg proof candidate | $H_7=F_7$ at every size and $4\Gamma_7=F_7+13$ for $n\ge6$ | [Lean checks the implications](docs/en/seven-proof-review.md) through 252 disks assuming the existing finite test and $Q_7(4)$, and at all sizes assuming higher replay inequalities as well. The proofs of those inequalities await review. |
| Arbitrary $p\ge5$ | Tower optimality through $\binom{p+1}{3}+9$ disks | [Manuscript with finite checks and LRAT certificates](docs/en/offset-nine.md) |

### Replay inequalities and related results

[**All positive six-peg prices**](lean/HanoiReplaySwitchComplete.lean) follow from a [sequence of copying horizons](docs/en/replay-switch.md) and a uniform estimate for high slopes. The [earlier manuscript](docs/en/six-replay-five.md) handles the upper levels differently. A [rank update on arbitrary peg counts](docs/en/replay-profile.md) gives a separate way of combining successive observations.

[**Three shared disks on six pegs**](docs/en/replay-triple.md) gives a computer-assisted manuscript proof of the replay inequality at every level $l\ge5$ for overlap three. The finite step checks 431 projections of at most four moves each. Together with the [first level](docs/en/six-price-zero.md) and smaller overlaps, the manuscript arguments require at least four shared disks in any failure. The later argument handles the remaining overlaps on paper.

[**Two shared disks on six pegs**](docs/en/replay-detour.md) gives a manuscript proof of the replay inequality at every slope for overlap two. The [Lean base case](lean/HanoiReplayDetour.lean) adds one move to $2n-\binom p2$ for each arrival of a disk on a peg it has already visited. The higher-slope argument uses a strict four-peg suffix estimate.

[**Seven pegs through 126 disks**](docs/en/offset-six.md) gives a computer-assisted proof of $\Gamma_7(n)\ge4n-133$ for every $n$, with $H_7(126)=1{,}471$ and $\Gamma_7(126)=371$. Two exhaustive searches check the five-peg, eleven-disk premise. [Lean](lean/HanoiClearPairs.lean) verifies the implication.

[**Disks making at most three moves**](docs/en/middle-triple.md) can exceed $\binom{p+1}3$ in number only if some disk visits distinct pegs $A\to B\to C\to D$, a larger disk also traverses each pair it uses, and at least one of $AC,AD,BC,BD$ has no one-move disk. [Lean gives a quantitative obstruction](lean/HanoiShortSupport.lean) for arbitrary peg counts.

[**Six-peg tower transfers through 72 disks**](docs/en/six-through-72.md) gives $H_6(71)=801$ and $H_6(72)=833$ by a manuscript argument and finite checks. Lean verifies the exact five-peg cost $\min_{a+b=m}(F_5(a)+F_4(b))$ for parking on two prescribed pegs at every size.

[**Numerical checks on six pegs**](checks/CheckReplaySwitchComplete.lean) include $H_6(3060)=18{,}808{,}833$ and $\Gamma_6(3060)=4{,}702{,}211$. The [level 8 argument](docs/en/replay-switch.md#level-8) gives $H_6(495)=65{,}537$ and $\Gamma_6(495)=16{,}387$.

[**Six pegs through 70 disks**](docs/en/free-slots.md) gives a computer-assisted proof including $H_6(70)=769$ and $\Gamma_6(70)=195$. Lean checks the five-peg exclusion using a certificate and `native_decide`. Two C programs independently test the exclusion. The general inequality $H_p(n)\ge4\Gamma_p(n)-2p+1$ is unconditional in Lean.

| Question | Where to start |
| --- | --- |
| Can a finite word problem suffice? | The earlier [conjecture P](docs/en/grosu-subwords.md) requires at most **212 active disks per arm**. This counts disks in an auxiliary problem. P remains open. |
| How far does replay extend? | The [general reduction](docs/en/general-peg-replay.md) gives a sufficient inequality $Q_p$. Under the lower-peg assumptions, [ordered projections](docs/en/replay-layers.md) cover zero or one shared disk. A [counterexample](docs/en/replay-layers.md#4-why-the-original-v3-is-false) rules out the unrestricted auxiliary lemma $V_3$. |
| What was the earlier six-peg tower cutoff? | The [numerical reduction](docs/en/six-peg-cutoff.md) gives **186,229,582 disks** as a manuscript upper bound. Lean checks the changed-pair lemma, an essential-path seed and the conditional conversion to disk count. The [integer checker](checks/verify-six-peg-cutoff.py) covers the scalar inequalities. |
| What should reviewers check on six pegs? | Compare [the formal statements](checks/CheckReplaySwitchComplete.lean) with the puzzle rules and reproduce the [capacity check](docs/en/free-slots.md). The separate [index-zero proof](docs/en/six-price-zero.md) with 43 exclusions is unnecessary for this route. |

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

A separate argument reduces the conjecture for **all peg counts** to a relative lower bound along one sequence of transfers with $m+3$ pegs. A single counterexample saves a positive fraction of the FS cost on every sufficiently large member of the sequence. Lean verifies the finite propagation inequality and the implication $\Gamma_5(42)\ge146\Rightarrow H_5(27)=223$. The limiting argument is in the manuscript. The all-peg theorem above now gives equality along this sequence. [The new proof](checks/CheckFivePeg.lean) gives the exact value $\Gamma_5(42)=146$. [Proof and the 27-disk example](docs/en/general-peg-propagation.md)

[**Nine increments beyond the cubic boundary**](docs/en/offset-nine.md) gives $\Gamma_p(J+t)\ge2J-\binom p2+3t+\min(t,9)$ for $J=\binom{p+1}3$ and $p\ge4$. For $p\ge5$ equality holds through $t=9$, giving tower optimality through $J+9$ and $H_8(93)=689$. The computer-assisted proof uses an [assignment for one unmarked pair per support](docs/en/single-gap.md), searches on up to five pegs, enumeration of vacant triples and 35 Boolean certificates in total. [Eighth increment](docs/en/offset-eight.md) · [Seventh increment](docs/en/offset-seven.md) · [First six increments](docs/en/offset-six.md) · [Separate proof of five increments](docs/en/offset-five.md) · [Three increments and disjoint defects](docs/en/general-peg-short-trips.md)

For **every $p\ge3$**, Lean verifies FS optimality through **$\binom{p+1}{3}$ disks**. The proof counts the moves needed to evacuate a tower onto $q$ prescribed pegs. Beyond this range, any first counterexample must satisfy a further condition. For each occupied final peg $C$, disks ending outside $C$ must at some instant occupy every non-source peg. The instant can differ for each $C$. [Evacuation bound and first-counterexample condition](docs/en/general-peg-evacuation.md)

An earlier independent argument gives optimality through **$\binom{p+1}{3}+5$ disks for every $p\ge3$**, giving $H_6(40)=289$ and $H_7(61)=431$. With $J=\binom{p+1}{3}$ it gives $H_p(J+e)\ge F_p(J)+12e+4\min(e,5)$ for all $e\ge0$. The induction uses Bousch's four-peg result and the project's five-peg bounds. Lean verifies the cut, matching, peg replay and tracking lemmas, including the simultaneous replacement of several two-move visits by direct moves. The general interval count and the final induction are manuscript proofs. [Fifth disk and a split test at any level](docs/en/general-peg-fifth-disk.md) · [First four disks beyond the boundary](docs/en/general-peg-outside-intervals.md)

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
python -S checks/verify-replay-detour.py
python -S checks/verify-replay-triple.py
python -S checks/verify-replay-excursion.py
python -S checks/verify-replay-excursion-alt.py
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

## Read the earlier proofs

The [illustrated Japanese guide](output/pdf/five-peg-large-cutoff-guide-ja.pdf) explains the original 11,478,429,700-disk theorem in 17 pages, with links to the Lean sources at the cited revision. The [English cutoff guide](docs/en/cutoff.md) also describes the later numerical refinements.

- **Review the earlier cutoff.** Start with the statement about the smallest counterexample, then follow its dependencies back to the four-peg replay theorem. The guide explains how the proof derives Grosu’s lower bounds and handles both the saturated and interior cases. [Cutoff proof guide](docs/en/cutoff.md)
- **Review the computations.** The guide explains evacuation, why the search may delete a disk, and what each part of the 26-disk check establishes. [Finite search guide](docs/en/finite-search.md)
- **Explore a particular argument.** The English guide gives the question and result of every Japanese research note, with links to the detailed derivations. [Guide to the research notes](docs/en/README.md)

The [Lean sources](lean/), [Node.js and C++ checkers](checks/), and [compressed search data](data/) are included here. AI assisted with the arguments, implementation and writing. Independent reproduction and review of the formalization, manuscripts and computations are welcome.
