# Guide to the research notes

[English home](../../README.md) · [日本語の計算研究ノート](../README.md)

For the formal theorem, start with the [cutoff proof guide](cutoff.md). For runnable evidence at small sizes, start with the [finite search guide](finite-search.md). The entries below summarize the Japanese manuscripts in English and link to the underlying proofs and computations. Claims in the manuscripts have the verification status indicated in the [project overview](../../README.md).

## Notation

| Symbol | Meaning |
| --- | --- |
| $H_p(n)$ | The true minimum number of moves for a complete $n$-disk tower transfer on $p$ pegs. |
| $F_p(n)$ | The number of moves from an optimal Frame–Stewart split. On five pegs, $F_5(n)=\min_{0\le t<n}(2F_5(t)+F_4(n-t))$ for $n>0$, with $F_5(0)=0$. |
| $e_p(m)$ | Minimum cost to evacuate a complete tower of $m$ disks, leaving its source and one other designated peg empty. This gives $H_p(m+1)=2e_p(m)+1$. |
| $\Gamma_p(m)$ | Minimum length among legal paths that move all $m$ disks at least once, allowing arbitrary endpoints. |
| $T_L,\ U_L$ | Tetrahedral and triangular numbers, respectively. Here $T_L=\binom{L+2}{3}$ and $U_L=\binom{L+1}{2}$. |

## Exact counts and finite reduction

**Finite searches.** The computation reduces a complete tower transfer to two evacuations and one largest-disk move. Deleting a frequently moved disk maps a candidate short evacuation to a smaller one. The search reinserts a disk of each possible rank and keeps only states reachable within the prescribed budget. The notes report exact transfer lengths through 26 disks and give examples showing why deleting a fixed number of disks cannot recover every required increment at larger sizes. [English search guide](finite-search.md) · [Japanese research notebook](../README.md)

**The two largest evacuated disks.** Up to peg relabeling and shortening, the two largest evacuated disks either end on different pegs after one move each, or end on the same peg after three moves between them. This divides the lower-bound search for 26 disks into two cases. The 27-disk calculation excludes one case at 219 moves and leaves the other open. [English proof outline and commands](finite-search.md#reproduce-the-26-disk-result) · [Japanese manuscript](../five-peg-two-largest.md)

**The original explicit cutoff.** A hypothetical least counterexample above $T_{4098}$ would give a short evacuation at level $L\ge4096$. The proof counts small- and large-disk moves along this path to rule it out. The final theorem in Lean needs Bousch’s four-peg metric inequality. [English proof and theorem names](cutoff.md#the-lean-theorem) · [Japanese manuscript](../five-peg-explicit-cutoff.md)

**The finite-level refinement.** Integer inequalities exclude levels 52 through 4095. Converting the remaining levels to tower sizes leaves 26,456 as the largest candidate for a first failure in the manuscript. The finite levels and this conversion still need formalization. [English calculation and commands](cutoff.md#the-smaller-cutoff) · [Japanese manuscript](../five-peg-certified-levels.md)

## How the argument uses the destination pegs

### Three destination pegs

On a shortest evacuation, the largest disk ever to visit a given destination peg stays there after its first arrival. Otherwise one could leave it on that peg and delete its later moves, since all other visitors are smaller. The three bottom disks therefore divide the path into groups with progressively fewer pegs available. The note uses these groups to bound the work before and after particular moves, including the computation for 22 disks. [Japanese manuscript](../three-targets.md) · [Lean lemma on the largest visitor](../../lean/HanoiEvacuation.lean)

### Size of the smallest bottom disk

Choose the smallest of the three bottom disks at the end. Let $r$ count that disk and all smaller ones, and let $k$ count the larger evacuated disks. Their moves take place on at most four pegs. The note bounds $k$ for a hypothetical first failure and relates the small disks’ actual move count to $F_5(r)$. One branch concentrates $k$ near $U_L$, where $T_L\le r-1<T_{L+1}$. [Japanese manuscript](../bottom-size.md)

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

Alternate between clearing peg pair $(0,3)$ and clearing $(0,4)$, starting with pegs 3 and 4 empty. The note transfers single-clearing weight bounds to a sequence of $M$ clearings. It also derives exact distances for gathering a complete tower on two designated destination pegs, including 96 moves for 22 disks. [Japanese manuscript](../psi-five-repeated.md)

### Repeated clearings on four pegs

Starting with disks on pegs 0 and 1, alternately clear $(0,3)$ and $(0,2)$. The note derives a lower bound for every positive number of clearings by treating one clearing, then powers of two, then the intervening integers. Its single-clearing argument concerns the inequality that appears as an explicit assumption in the Lean cutoff theorem. [Japanese manuscript](../psi-four-repeated.md) · [The formal assumption](cutoff.md#what-bousch-supplies)

### Two disks on the initial peg

On four pegs, suppose only ranks $i<j$ start on peg 0, with all other disks on the fixed peg. The note describes the minimum for $r$ successive evacuations as $\min(3r,r+C,D)$, where $D$ is the distance to gathering every disk on the fixed peg. It determines $C=H_4(i+1)$ for $0\le i\le10$ and isolates an inequality needed to extend that formula. [Japanese manuscript](../psi-four-pairs.md)
