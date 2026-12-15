# Guide to the research notes

[English home](../../README.md) · [日本語の計算研究ノート](../README.md)

[**Lean proof for every peg and disk count**](all-peg-lean.md) · [Theorems](../../lean/HanoiAllExact.lean) · [Manuscript review](all-peg-witness-review.md) · [Verification archive](../../output/review/frame_stewart_all_lean.zip) · [Zenodo v1.0.0](https://doi.org/10.5281/zenodo.25256920)

The notes below document earlier approaches. The general theorem is independent of the finite searches described here.

For the earlier five-peg formal proof, start with the [Japanese guide at the same disk count (PDF)](../../output/pdf/five-peg-proof-guide-ja.pdf), the [review guide](five-exact.md) and [final statements](../../lean/HanoiReplayFiveExact.lean). A [second Japanese guide](../../output/pdf/five-peg-final-proof-ja.pdf) uses propagation. The [cutoff proof guide](cutoff.md) and [illustrated Japanese PDF](../../output/pdf/five-peg-large-cutoff-guide-ja.pdf) cover an earlier method. For runnable evidence at small sizes, start with the [finite search guide](finite-search.md). The [project overview](../../README.md) records verification status and reproduction commands.

[**Six pegs at all sizes in Lean**](../../lean/HanoiFreeConclusion.lean) gives exact tower and essential distances. The [positive replay prices](replay-switch.md) use only standard axioms. The starting line uses the [five-peg capacity certificate](free-slots.md).

The [earlier manuscript](six-replay-five.md) gives a proof map and [scalar and corner tests](../../checks/verify-six-replay-five.py). For the uniform treatment of higher slopes in Lean, see [the argument from copying horizons](replay-switch.md#all-remaining-levels) and [the theorem combining the levels](../../lean/HanoiReplaySwitchComplete.lean).

[A rank-dependent estimate across observations](replay-profile.md) gives a [Lean proof](../../lean/HanoiReplayProfile.lean) of an averaging rule on any number of pegs under local activity and essential-path hypotheses.

[**Nine increments for arbitrary peg counts**](offset-nine.md) gives tower optimality through $J+9$ for $p\ge5$, where $J=\binom{p+1}{3}$. The proof uses finite searches, the [assignment lemma](single-gap.md) and 35 unsatisfiability certificates. The full reduction remains a manuscript argument.

[**Seven pegs through 126 disks**](offset-six.md) gives a computer-assisted proof of $\Gamma_7(n)\ge4n-133$ for every $n$, with $H_7(126)=1{,}471$ and $\Gamma_7(126)=371$. Two exhaustive searches check the five-peg, eleven-disk premise. [Lean](../../lean/HanoiClearPairs.lean) verifies the implication.

[**Disks making at most three moves**](middle-triple.md) can exceed $\binom{p+1}3$ in number only if some disk visits distinct pegs $A\to B\to C\to D$, a larger disk also traverses each pair it uses, and at least one of $AC,AD,BC,BD$ has no one-move disk. [Lean gives a quantitative obstruction](../../lean/HanoiShortSupport.lean) for arbitrary peg counts.

[**Six-peg tower transfers through 72 disks**](six-through-72.md) gives $H_6(71)=801$ and $H_6(72)=833$ by a manuscript argument and finite checks. Lean verifies the exact five-peg cost $\min_{a+b=m}(F_5(a)+F_4(b))$ for parking on two prescribed pegs at every size.

[**Six pegs through 70 disks**](free-slots.md) gives a computer-assisted proof including $H_6(70)=769$ and $\Gamma_6(70)=195$. Lean checks the five-peg exclusion using a certificate and `native_decide`. Two C programs independently test the exclusion. The general inequality $H_p(n)\ge4\Gamma_p(n)-2p+1$ is unconditional in Lean.

For the [first six-peg failure](six-peg-cutoff.md), the numerical bound is **186,229,582 disks** in the manuscript. See the [scalar checker](../../checks/verify-six-peg-cutoff.py) and [partial Lean verification](../../lean/HanoiSixCutoff.lean).

[Successive clearings on six pegs](r6-cutoff.md) have the predicted cost through 65 disks. [Lean verifies](../../lean/HanoiStar.lean) that a tower failure in the range above would force a failure of $R_6$ by **189,125,197 disks**. A cutoff for $R_6$ alone remains open.

The [earlier shortfall estimates](six-grosu.md) and successive cutoffs at [level 7](six-replay-seven.md) and [level 6](six-replay-six.md) precede the final manuscript. The [Lean descent](../../lean/HanoiReplaySlopes.lean) handles a cut with a tail after the first departure.

## Replay and shared disks

[Changing the replay weight and restarting the tower](replay-frontier.md) moves the concentration of shared disks to the first cut. Counting consecutive intervals that cover all common pegs shows that at level 518 or above a failing pair must keep at least 14 low disks off the private peg throughout the observed prefix. The [Lean lemmas](../../lean/HanoiReplayFrontier.lean) cover the change of weight and the choice of tower given the event bound. The path reduction is a manuscript.

[The shared disks at two cuts](replay-packets.md) shows that $\binom l2-O(l\log l)$ shares in a failing six-peg pair must finish on one side before the second cut, using just the four common pegs. This rules out any fixed overlap at sufficiently high levels. [Lean](../../lean/HanoiReplayPackets.lean) verifies gathering an arbitrary four-peg board in at most $2F_4(n)$ moves and some accounting. The cut argument is a manuscript.

[The four-peg prefix bound](replay-corner.md) uses three-peg corner distances to extend the asymmetric four-peg estimate inside the six-peg argument to all overlap sizes. Lean proves [the asymmetric price used on six pegs](replay-switch.md) at every slope.

[A single disk detects the maximum clearance gain](replay-center.md) gives a necessary and sufficient test at weight four on any number of pegs with a spare peg. A shortest nine-letter word on six pegs gains 50 against 11 for ordinary replay. At higher weights there is a sufficient condition forcing an actual tower. [Lean](../../lean/HanoiReplayCenter.lean) checks the tower bound and conditional arithmetic.

[Rank induction on ordered sets of empty pegs](replay-gates.md) gives [Lean proofs](../../lean/HanoiReplayGates.lean) of arbitrary rank splitting and gluing, and the equivalence of supporting lines and one-disk price inequalities. Scalar prices on at most three pegs cannot determine a valid weight-four price.

[Moving a second virtual tower during a first one](replay-interrupt.md) handles alternating L,R,L owners when all shares belong to the first packet and form a single tower of height up to six at the six-peg slope-eight step. The manuscript permits multiple pauses. This construction has not been formalized.

[Replay with nested time windows](replay-boundary.md) gives a [Lean proof](../../lean/HanoiReplayNested.lean) for arbitrary peg counts. At the second six-peg price, the manuscript derives $9\le k\le20$ and $u_1<s_2,\ u_2<s_3,\ u_3<s_4$ for a possible failure with four small shares. It also proposes a fixed-board extremum for joining many intervals. Its uniform marginal bounds are open.

[Three shared disks on six pegs](replay-triple.md) covers $l\ge5$ using a four-peg improvement of up to three moves and [a small finite check](../../checks/verify-replay-excursion.py). Together with the first level and smaller overlaps, the manuscripts require at least four shared disks in any failure. This step has not been formalized in Lean.

[One extra move on four pegs](replay-detour.md) gives a manuscript argument for overlap two on six pegs at every slope. [Lean](../../lean/HanoiReplayDetour.lean) checks the strengthened base case for arbitrary peg counts.

[The first six-peg price](six-price-zero.md) uses the two-disk manuscript and external searches. The [positive-index argument](six-replay-five.md) uses the five-peg capacity in its place. See the [reduction using the same indices on each peg count](general-replay-finite.md) and its [Lean example](../../checks/CheckReplayBand.lean).

[Necessary conditions after erasing shared disks](replay-residue.md) proves the six-peg replay inequality at every slope when at most one disk moves on both arms. It also gives necessary conditions on disk ranks and peg visits for a failure with two or more shared disks.

[Finite tests at each slope](general-replay-finite.md) gives the Lean reduction beyond five pegs, the six-peg tests and a criterion for reordering disks.

A replay selects unordered peg pairs in their original order and realizes them as a legal path. A shared disk moves on both arms of a cut. The drafts below need independent review. The tests cover the listed calculations and instances.

| Manuscript | What the checker exercises |
| --- | --- |
| [Capped conjecture P](grosu-subwords.md) | [Bounds of 212 disks per arm, 388 in the union and 153 in a replay, plus 13 equality cases](../../checks/verify-grosu-subwords.py) |
| [Five-peg replay manuscript and its Lean variant](grosu-replay.md) | [Short three-peg paths and sampled intermediate clearings and replays](../../checks/verify-grosu-replay.py) |
| [Sufficient condition for arbitrary peg counts](general-peg-replay.md) | [Scalar identities, suffix cuts and active sets after cutting again](../../checks/verify-general-replay.py) |
| [Projecting shared disks onto one arm](replay-layers.md) | [431 nested transfers and 4,280 pairs of preparations](../../checks/verify-replay-layers.py) |
| [Failure of unrestricted $V_3$](replay-layers.md#4-why-the-original-v3-is-false) | [Legal arms and projected distances for the example with maximum gain 2 against a target of 3](../../checks/verify-virtual-obstruction.py) |
| [Remaining case for two shared disks on six pegs](two-shared.md) | [Positions of stationary disks in sampled low-disk cuts](../../checks/verify-two-shared.py) |

## Notation

| Symbol | Meaning |
| --- | --- |
| $H_p(n)$ | The true minimum number of moves for a complete $n$-disk tower transfer on $p$ pegs. |
| $F_p(n)$ | The number of moves from an optimal Frame–Stewart split. On five pegs, $F_5(n)=\min_{0\le t<n}(2F_5(t)+F_4(n-t))$ for $n>0$, with $F_5(0)=0$. |
| $e_p(m)$ | Minimum cost to evacuate a complete tower of $m$ disks, leaving its source and one other designated peg empty. This gives $H_p(m+1)=2e_p(m)+1$. |
| $\Gamma_p(m)$ | Minimum length among legal paths that move all $m$ disks at least once, allowing arbitrary endpoints. |
| $T_L,\ U_L$ | Tetrahedral and triangular numbers, respectively. Here $T_L=\binom{L+2}{3}$ and $U_L=\binom{L+1}{2}$. |

**Successive clearings on five pegs.** For the cost $R_5(L)$ of clearing $(0,4),(0,3),(0,2),(0,1)$ in order, [Lean proves](../../lean/HanoiReplaySuccessive.lean) $4R_5(L)\ge F_5(L+4)-7$ for every $L$. The earlier approach bounded the first failure by **1,326 disks**. [Manuscript](gap-bounds.md) · [Integer checker](../../checks/verify-gap-bounds.py) · [Earlier 5,843-disk reduction](r5-cutoff.md)

**Earlier reduction for essential paths.** The [manuscript](grosu-gaps.md) gives $n\le1{,}140$ for the least $n$ with $\Gamma_5(n)<G_5(n)$, if one exists. The [Lean file](../../lean/HanoiGrosuCut.lean) verifies cut and reinsertion lemmas. [Earlier 1,771-disk reduction](grosu-levels.md) · [Earlier bound depending on peg visits](grosu-cut.md)

## Exact counts and finite reduction

**Five-peg optimality through 39 in the manuscript.** A four-peg certificate bounds how many disks can move one to three times. Omitting each peg in turn proves $\Gamma_5(n)\ge4n-50$. [Tracking a minimal subset of disks](five-peg-36-37.md) then gives 383 moves at 36 disks and 415 at 37. [Tracking with terminal conditions](five-peg-38.md) gives 447 at 38. [Selecting boards at large moves](five-peg-snapshots.md) gives 479 moves at 39 and $H_5(n)\ge24n-457$ for every $n\ge39$. [Proof, limits and commands](through-35.md) · [Global approaches and counterexamples](../../checks/global-routes/)

[**Nine increments beyond the cubic boundary**](offset-nine.md) gives $\Gamma_p(J+t)\ge2J-\binom p2+3t+\min(t,9)$ for $J=\binom{p+1}3$ and $p\ge4$. For $p\ge5$ equality holds through $t=9$, giving tower optimality through $J+9$ and $H_8(93)=689$. The computer-assisted proof uses an [assignment for one unmarked pair per support](single-gap.md), searches on up to five pegs, enumeration of vacant triples and 35 Boolean certificates in total. [Eighth increment](offset-eight.md) · [Seventh increment](offset-seven.md) · [First six increments](offset-six.md) · [Separate proof of five increments](offset-five.md) · [Three increments and disjoint defects](general-peg-short-trips.md)

**Finite searches.** The computation reduces a complete tower transfer to two evacuations and one largest-disk move. Deleting a frequently moved disk maps a candidate short evacuation to a smaller one. The search reinserts a disk of each possible rank and keeps only states reachable within the prescribed budget. The notes report exact transfer lengths through 26 disks and give examples showing why deleting a fixed number of disks cannot recover every required increment at larger sizes. [English search guide](finite-search.md) · [Japanese research notebook](../README.md)

**The two largest evacuated disks.** Up to peg relabeling and shortening, the two largest evacuated disks either end on different pegs after one move each, or end on the same peg after three moves between them. This divides the lower-bound search for 26 disks into two cases. This search excludes one case at 219 moves for 27 disks. The separate essential-path argument settles the full transfer at 223 moves. [English proof outline and commands](finite-search.md#reproduce-the-26-disk-result) · [Japanese manuscript](../five-peg-two-largest.md)

**The original explicit cutoff.** A hypothetical least counterexample above $T_{4098}$ would give a short evacuation at level $L\ge4096$. The proof counts small- and large-disk moves along this path to rule it out. The [Lean reduction](../../lean/HanoiReplayCutoff.lean) now uses the [four-peg replay proof](../../lean/HanoiReplayFourExact.lean). The earlier proof uses Bousch’s metric inequality. [English proof and theorem names](cutoff.md#the-lean-theorem) · [Japanese manuscript](../five-peg-explicit-cutoff.md)

**The finite-level refinement.** Integer inequalities exclude levels 52 through 4095. Checking the remaining portions of levels 50 and 51 with the new four-peg certificate leaves 23,652 as the largest candidate for a first failure in the manuscript. The finite levels and this conversion still need formalization. [English calculation and commands](cutoff.md#the-smaller-cutoff) · [Japanese manuscript](../five-peg-certified-levels.md)

## Essential paths at the same disk count

The [Lean proof](free-slots.md) works with an arbitrary path from a tower that moves every disk. The December 12 manuscript derives $H_p(n)\ge4\Gamma_p(n)-2p+1$ for $p\ge3$. Here is the argument for $n\ge2$. In a shortest evacuation of $n-1$ disks, write $E$ for the length and order the $g\le p-2$ occupied destinations by increasing bottom disk. Each bottom is the largest disk ever to visit its peg. Otherwise the largest visitor could have stayed there from its first arrival, saving moves.

Split the ranks into consecutive groups ending at those bottoms. Group $i$ has $n_i$ disks and can use only $q_i=p-i+1$ pegs. Start each group in its configuration just before its bottom first leaves the source, deleting that group's earlier moves. These cuts occur in increasing order. At every retained move, all smaller disks are already following their original trajectories, so the move remains legal. Every disk still moves because its eventual bottom was on the source at its group's cut and needed to land underneath it. Append one new largest disk move between the two empty pegs.

The number $D$ of deleted moves is at least $\sum_i (H_{q_i}(n_i)-1)/2$ by the evacuation identity. Moving the groups as whole towers to successive fresh destinations gives $E\le\sum_i H_{q_i}(n_i)$. Consequently

$$
\Gamma_p(n)\le E-D+1\le (E+g+2)/2\le(E+p)/2.
$$

Using $H_p(n)=2E+1$ gives the claimed inequality. The cases $n=0,1$ follow directly. This manuscript proof gives a sufficient target of 58 moves for $\Gamma_5(27)$, which the [new four-peg argument](through-35.md) reaches. The accompanying files include 1,800 sampled evacuations, a second-bottom experiment and four inconclusive SAT logs. The archived note studies commit `bfa3cfd`, when the cutoff was 23,658. Loop erasure gives 23,653, and combining it with the new bound gives 23,652. [Japanese manuscript](../../checks/research-2026-12-12/five_peg_research_2026-12-12_ja.md) · [Checks and recorded data](../../checks/research-2026-12-12/) · [Current cutoff](cutoff.md#combining-the-four-peg-certificate-with-loop-erasure)

## How the argument uses the destination pegs

### Three destination pegs

On a shortest evacuation, the largest disk ever to visit a given destination peg stays there after its first arrival. Otherwise one could leave it on that peg and delete its later moves, since all other visitors are smaller. The three bottom disks therefore divide the path into groups with progressively fewer pegs available. The note uses these groups to bound the work before and after particular moves, including the computation for 22 disks. [Japanese manuscript](../three-targets.md) · [Lean lemma on the largest visitor](../../lean/HanoiEvacuation.lean)

### Size of the smallest bottom disk

Choose the smallest of the three bottom disks at the end. Let $r$ count that disk and all smaller ones, and let $k$ count the larger evacuated disks. Their moves take place on at most four pegs. The note bounds $k$ for a hypothetical first failure and relates the small disks’ actual move count to $F_5(r)$. One branch concentrates $k$ near $U_L$, where $T_L\le r-1<T_{L+1}$. [Japanese manuscript](../bottom-size.md)

### Parking a virtual tower on two pegs

Fix the projected path of the $k$ largest disks on four pegs. At each large move, its two endpoints must be clear of virtual disks. Both other pegs are available. Record that pair at each move and append the final pair of destination pegs. Choose a first peg in each pair, retaining the old choice whenever possible. If the chosen peg changes $m$ times and the other peg changes $R$ times (including initial placement for each), the virtual disks can follow both sequences. Park the smallest $a$ together on the first peg and the next $t$ on the second. This gives $N\ge e_4(k+a+t)-mF_4(a)-R(2^t-1)$, where $N$ counts large-disk moves. When the first peg changes, its old location is outside the new pair. Move the second pile first on the other three pegs, then the first pile on four pegs. On a shortest evacuation, consecutive projected large moves use distinct unordered pairs, since an immediate reversal could be deleted. Hence $m+R\ge N+1$ for $N\ge1$.

The order of moves can improve the bound even after optimizing the height of a single tower. For $k=4$, move the smallest large disk from $A$ to $C$, then transfer the remaining three from $A$ to $D$ on $A,X,D$. Two virtual disks can wait separately on $X,D$ at the first move and then join the disk on $C$. They need just four moves. The known $e_4(6)=12$ therefore certifies eight large moves. A different four-disk path also has two successive single-peg parking locations but takes six moves: move two disks to $C$ on $A,C,D$, then the other two to $D$ on $A,X,D$. For every height $j$, that path gives $e_4(4+j)-2F_4(j)\le6$. Applying the eight-move improvement to the cutoff would require information about the order of large moves in the surviving candidates. [Derivation in Japanese](../bottom-size.md#two-parking-pegs)

There is a saving at the endpoint whenever the previous bound reserved a full tower transfer for the final relocation. If $b$ counts the real parking placements before that relocation, the virtual cost is at most $bF_4(j)+e_4(j)$. Once the large disks stop, reaching either of the two allowed destination pegs suffices for each virtual disk. Interior savings depend on the move sequence. For instance, a three-move transfer of two large disks on $A,X,D$ forces four successive clearing conditions on four virtual disks. Their optimal cost is nine, already attained by parking all four on $C$. [Repeated clearing bound](../psi-four-repeated.md)

### Order of visits

After the chosen bottom disk lands, follow the visits of smaller disks to its peg $P$ in decreasing rank order. A disk that stays outside $P$ can be tracked on the four pegs available to the larger disks. The note derives a necessary condition for a least counterexample: at every time at least three of the $r$ small disks must be outside $P$. This gives a cost for successive marked intervals. [Japanese manuscript](../five-peg-ordered-parking.md)

## Bounds as the tower grows

### Growth of the transfer distance

The manuscript gives an absolute $c>0$ with $cF_5(n)\le H_5(n)\le F_5(n)$ for all $n\ge1$. This determines the order of growth of the true transfer distance and supplies an input to the essential-path bound. [Japanese manuscript](../five-peg-growth.md)

### Paths that move every disk

The endpoints of an essential path need not be towers. Starting from the constant-factor tower bound, the note obtains $\Gamma_5(n)\ge\gamma F_5(n)$ for an absolute $\gamma>0$. Cutting a path into intervals where some smaller disk stays fixed limits the pegs available to larger disks. The Lean cutoff uses explicit versions of such interval estimates. [Japanese manuscript](../essential-five.md) · [Lean interval estimates](../../lean/HanoiEssential.lean)

### Relative error

For $T_v\le n-1<T_{v+1}$, the note derives $0\le F_5(n)-H_5(n)=O(2^v(v+1))$. In particular $H_5(n)/F_5(n)$ tends to one. It also studies how a positive gap at one size propagates to larger sizes. [Japanese manuscript](../five-peg-relative-error.md)

### Losing a bounded number of increments

The manuscript sharpens the lower bound to $F_5(\max(n-D,0))\le H_5(n)$ for an absolute integer $D$. In level $v$ the gap is at most $D2^v$, giving relative error $O(n^{-2/3})$. The argument also reduces exact optimality to a finite range. [Japanese manuscript](../five-peg-finite-reduction.md)

### Eventual recurrence for the true minimum

Using the bounded-shift result, the note derives $H_5(n)=\min_{0\le t<n}(2H_5(t)+F_4(n-t))$ for sufficiently large $n$. The right side uses the *true* five-peg minimum at each smaller size. Equality with Frame–Stewart throughout the finite initial range would propagate to every larger size. [Japanese manuscript](../five-peg-eventual-recurrence.md)

## Bounds for clearing specified pegs

### Five-peg disk weights

For a board $u$, let $E$ be the disks initially on peg $A$, and let $D(u)$ be the distance to any board with $A$ and a second specified peg empty. The note proves the first three levels of a proposed five-peg weight formula for arbitrary disk counts and initial boards. With $h_s$ counting ranks in $E$ at least $T_s$, it gives $D(u)\ge |E|+(h_1-2)_++2(h_2-5)_+$, where $x_+=\max(x,0)$. The weight-eight level has additional hypotheses in the manuscript. [Japanese manuscript](../psi-five.md)

### Repeated clearings on five pegs

For a complete initial tower, [alternating clearings](alternating.md) cost exactly $\min_{a+b+c=n}(H_5(a)+H_4(b)+M(2^c-1))$ for all $n$ and $M\ge1$. [Lean](../../lean/HanoiAlternating.lean) proves the five-peg result and the general implication from tower optimality. On six pegs this covers 67 disks using the tower manuscript.

Alternate between clearing peg pair $(0,3)$ and clearing $(0,4)$, starting with pegs 3 and 4 empty. The note transfers single-clearing weight bounds to a sequence of $M$ clearings. It also derives exact distances for gathering a complete tower on two designated destination pegs, including 96 moves for 22 disks. [Japanese manuscript](../psi-five-repeated.md)

### Repeated clearings on four pegs

Starting with disks on pegs 0 and 1, alternately clear $(0,3)$ and $(0,2)$. The note derives a lower bound for every positive number of clearings by treating one clearing, then powers of two, then the intervening integers. Its single-clearing argument concerns the inequality that appears as an explicit assumption in the Lean cutoff theorem. [Japanese manuscript](../psi-four-repeated.md) · [The formal assumption](cutoff.md#what-bousch-supplies)

For an initial tower, the minimum cost of $M$ alternating clearings is $\min_{0\le k\le n}\{F_4(n-k)+M(2^k-1)\}$. A separate question asks whether some optimal path can always leave the fixed peg untouched after the first clearing. The note verifies this for all starts supported on pegs 0 and 1 through 12 disks and gives a nine-disk counterexample when peg 1 starts empty and the other pegs may be occupied. [Four-peg proof and experiments in Japanese](../four-peg-continuous-evacuation.md)

### Two disks on the initial peg

On four pegs, suppose only ranks $i<j$ start on peg 0, with all other disks on the fixed peg. The note describes the minimum for $r$ successive evacuations as $\min(3r,r+C,D)$, where $D$ is the distance to gathering every disk on the fixed peg. It determines $C=H_4(i+1)$ for $0\le i\le10$ and isolates an inequality needed to extend that formula. [Japanese manuscript](../psi-four-pairs.md)
