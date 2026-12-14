# Counting disks with at most three moves by pairs and triples

[日本語](../middle-triple.md) · [The middle time](../../lean/HanoiMiddleTriple.lean) · [The obstruction](../../lean/HanoiShortSupport.lean) · [One unmarked pair](single-gap.md)

Fix a legal path moving each of $n$ disks at least once on $p$ pegs. Both endpoint boards are free. Write $L$ for its length and $w_j$ for the number of disks moving exactly $j$ times. Put

$$
 E=\binom p2,\quad J=E+\binom p3=\binom{p+1}3,\quad
 D_1=E-w_1,\quad D_2=J-w_1-w_2.
$$

The [pair and triple bound](general-peg-short-trips.md) gives $D_1,D_2\ge0$. The line of slope four through the known value $2J-E$ at $n=J$ is $4n-2J-E$.

## 1. The remaining disks

Mark a pair $AB$ if a disk moving exactly once traverses it in either direction. Only one disk can do this, as the smaller of two such disks would always block one endpoint.

Let $U$ count disks satisfying **all three** conditions.

1. The disk makes three moves on four distinct pegs $A\to B\to C\to D$.
2. Each of the three pairs traversed, $AB,BC,CD$, is also traversed by a larger disk. The larger disk may vary with the pair.
3. At least one of the **six** pairs of these pegs is unmarked. This could be $AC$, for example.

**Theorem, checked in Lean.** On every such path,

$$
 \boxed{w_1+w_2+w_3\le J+U},\qquad
 \boxed{L\ge4n-2J-E+D_1+D_2-U}.
$$

Thus a violation of the line requires $U\ge D_1+D_2+1$. When every pair is marked, or when every disk with at most three moves visits at most three pegs, $U=0$. In either case the stronger capacity $w_1+w_2+w_3\le J$ holds, with no hypothesis on intersections of unused triples.

For example, on six pegs $E=15,J=35$. A path with 14 one-move disks and 19 two-move disks has $D_1=1,D_2=2$. It would need at least four disks satisfying the three conditions to fall below $4n-85$.

## 2. Assigning pairs first

Consider the disks making one to three moves, except for the $U$ disks above. Assign each a pair on which it is the largest disk ever to traverse that pair, if possible. Compare against all disks, including those moving four or more times. No two disks can receive the same pair.

Every disk confined to two pegs receives a pair since it always occupies one endpoint. For each remaining disk $d$ and each pair it traverses, there is a move across the pair by a larger disk. At that instant $d$ and all smaller disks clear both endpoints. The next two steps assign distinct triples to the remaining disks.

## 3. Triples with a missing mark

If a pair in the itinerary of $d$ is unmarked, the exclusion of the $U$ disks implies that $d$ visits exactly three pegs. Assign these three pegs to $d$. We show that no smaller disk $i$ making at most three moves can visit exactly this same set of pegs.

Up to renaming pegs, an open itinerary is $ABC,ABCB$ or $BABC$, including the initial peg. Each contains a consecutive $A\to B\to C$.

| Event in chronological order | Forced position of $i$ |
| --- | --- |
| A disk larger than $d$ traverses $BC$ | $A$ |
| $d$ moves from $A$ to $B$ | $C$ |
| $d$ moves from $B$ to $C$ | $A$ |
| A disk larger than $d$ traverses $AB$ | $C$ |

The first event can occur only while $d$ is on $A$, and the last only while $d$ is on $C$. This justifies the order, including the two itineraries with a repeated peg. The smaller disk exhausts all three moves alternating between $A,C$ and cannot visit $B$.

For a closed itinerary $ABCA$, a larger disk traverses $CA$ between moves one and two, and a larger disk traverses $AB$ between moves two and three. Together with the moves of $d$ this forces $i$ through $C,B,A,C,B$, requiring four moves.

## 4. Using the middle time on a marked triple

Now all pairs within the itinerary of $d$ are marked. Denote the time just before the one move marking $AB$ by $t_{AB}=t_{BA}$.

**The disk $d$ is off both pegs at $t_{AB}$.** If smaller than the marking disk, it clears both endpoints by legality. Otherwise suppose the marking disk moves from $A$ to $B$. Before that move it prevents larger disks from entering or leaving $A$. Afterwards it prevents them from entering or leaving $B$. A larger disk on $A$ at the mark could never visit $B$ on either side, and a larger disk on $B$ could never visit $A$. The hypothesis that $d$ visits both pegs rules out both possibilities.

For any marked triple, order its vertices by the times of the opposite edges, so

$$
 t_{BC}<t_{AC}<t_{AB}.
$$

The disk qualifies for this triple if it is **on $B$ at $t_{AC}$, has visited $A$ earlier and visits $C$ later**. For a disk visiting exactly three pegs, the three marked moves force the required positions $A,B,C$.

### At most one disk qualifies

Cut at the middle time. There is at least one move on each side. Under the three-move budget either the prefix is a single move from $A$ to $B$ or the suffix is a single move from $B$ to $C$. Two disks using the same side would give two one-move disks on the same pair in that subpath.

For opposite sides, suppose the disk with the one-move prefix is smaller. A larger disk in that prefix cannot visit $A$ and subsequently be on $B$. It cannot leave $A$ before the single move and cannot enter $B$ afterwards. If the disk with the one-move suffix is smaller, apply the same argument to $B,C$ in the suffix. This proves `hit_unique`.

### A four-peg itinerary has a qualifying triple

Here $A,B,C,D$ name the actual itinerary in order. The stage of a mark is the number of moves of $d$ completed by its time. Clearing both endpoints leaves just the following options.

| Pair | $AB$ | $AC$ | $AD$ | $BC$ | $BD$ | $CD$ |
| --- | --- | --- | --- | --- | --- | --- |
| Stages | 2, 3 | 1, 3 | 1, 2 | 0, 3 | 0, 2 | 0, 1 |

Take $BC$ at stage zero, reversing the path for stage three.

* If $AC$ is at stage one, the order $BC,AC,AB$ gives triple $ABC$.
* Otherwise $AC$ is at stage three. If $AD$ is at stage two, the order $CD,AD,AC$ gives $ACD$.
* Otherwise $AD$ is at stage one. If $BD$ is at stage zero, the order $BD,AD,AB$ gives $ABD$.

In the only remaining case $AD,BC$ are both earlier than all of $AB,AC,BD$. This is impossible. Among one-move disks, all departures at any peg precede all arrivals there. Orient $AB$ as $A\to B$, exchanging $A,B$ and $C,D$ simultaneously if necessary. The directions $A\to D,B\to D,B\to C,A\to C$ follow successively. Earlier departures from the same peg are smaller, and earlier arrivals at the same peg are larger. The marking disk sizes would satisfy

$$
 s_{AD}<s_{AC}<s_{BC}<s_{BD}<s_{AD}.
$$

This contradiction proves `forbidden`.

## 5. Counting and the open step

The labels are distinct. The triples in Section 3 have a missing mark and those in Section 4 have all three marks. There are only $J$ pairs and triples in total, giving the first bound. For the second, count the savings relative to four moves per disk.

$$
\begin{aligned}
4n-L
&\le w_1+(w_1+w_2)+(w_1+w_2+w_3)\\
&\le (E-D_1)+(J-D_2)+(J+U).
\end{aligned}
$$

Showing $U\le D_1+D_2$ would suffice for the slope-four line. The argument leaves this sufficient condition open. Even the full slope-four line would address only one part of the general Frame–Stewart problem. The [all-size five-peg result](five-exact.md) is independent of this argument.

## 6. A first or last step between two marks

The current Lean theorem replaces $U$ by a smaller count $U_*$. Count only disks satisfying conditions 1 and 2 of Section 1 for which **no step can be bracketed** as follows.

Take three distinct visited pegs $A,B,X$ and marks $s=t_{BX}$, $t=t_{AX}$. Suppose the disk is on $A$ at $s$ and $B$ at $t$, with stages $(0,1)$ or $(2,3)$ respectively. Then $s<t$ and the only move of the disk between them is $A\to B$. This is `Bracket`.

* If $AB$ has a mark, its time and any visit to $X$ are both after $t$ for a first step, or both before $s$ for a last step. This gives the qualifying order $ABX$ or $XAB$ of Section 4.
* If $AB$ has no mark, assign this same triple. Its unique missing pair determines $AB$, and the order of the two marks determines the direction. Two disks assigned it this way would each make just one move on the same pair in the subpath between $s$ and $t$.
* No other two- or three-move disk visits exactly this triple. The two marks would force it to be on $A$ at $s$ and $B$ at $t$. If larger, it is blocked by the direct step. If smaller, it is at $X$ when a disk larger than the bracketed disk traverses $AB$ by condition 2. That time is after $t$ for a first step, before $s$ for a last step. Both disks then satisfy the same middle-time condition at $t$ or $s$, contradicting `hit_unique`. Thus the new assignment cannot conflict with Section 3.

Return to the actual itinerary $A\to B\to C\to D$. Marks on **just $AC,AD,BC,BD$** guarantee a bracket. In the table of Section 4, stages $(0,1)$ for $(BC,AC)$ or $(BD,AD)$ bracket the first step. Stages $(2,3)$ for $(AD,AC)$ or $(BD,BC)$ bracket the last. The only remaining possibilities put both $AD,BC$ before both $AC,BD$, or conversely.

Take the first possibility, swapping $A,D$ and $B,C$ simultaneously if needed to orient $A\to D$. Departures before arrivals force $B\to D,B\to C,A\to C$ in succession. The size cycle of Section 4 follows without using marks on $AB,CD$. Swap $C,D$ in this cycle argument for the other possibility. These are `four_cycle` and `bracket_of_four`.

Consequently each disk counted by $U_*$ lacks a mark on at least one of $AC,AD,BC,BD$ (`Exceptional.missing`). Thus $U_*\le U$. The inequality $U_*\le D_1+D_2$ remains open in general. A [separate local counting argument](offset-five.md) handles the first five increments when few pairs and triples are missing.

## Verification

In `support_bounds` the peg count is written `p+1`, so `tri p` and `tet p` correspond to $E,J$. The local `triangle_bound` counts just the triples with three marked edges. The stronger `support_capacity` allows stationary disks outside the selected list.

~~~sh
lake build
lake env lean checks/CheckMiddleTriple.lean
lake env lean --run checks/ReplayFiveKernel.lean general
~~~
