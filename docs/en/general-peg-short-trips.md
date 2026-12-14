# Essential paths just beyond the cubic boundary

See also the [eighth increment](offset-eight.md), the [seventh increment](offset-seven.md) and the [sixth increment and seven-peg result](offset-six.md). The [calculation through the fifth increment](offset-five.md) gives $\Gamma_p(J+t)=2J-E+4t$ for $0\le t\le5$ and every $p\ge4$. This note records the earlier proof through the third increment and the arbitrary-offset result for disjoint defects.

Let $\Gamma_p(N)$ be the fewest moves on $p$ pegs that move every one of $N$ disks at least once. Both endpoint boards are free. Put $E=\binom p2$ and $J=\binom{p+1}3$. The first two linear pieces give $\Gamma_p(J)=2J-E$. For every $p\ge4$,

$$
 \boxed{\Gamma_p(J+t)=2J-E+4t\quad (t=1,2,3).}
$$

At the third offset this gives $\Gamma_5(23)=42$, $\Gamma_6(38)=67$ and $\Gamma_7(59)=103$. Lean verifies the first-offset equality with Bousch's four-peg distance theorem as an explicit input. The second and third offsets use the manuscript reductions and finite Boolean certificates checked with Lean's LRAT checker. The third-offset reduction needs only four-, five- and six-peg boards once the smaller offsets are known. [Lean lower bounds and constructions](../../lean/HanoiEssentialShadows.lean) · [Earlier exact pieces](general-peg-propagation.md) · [Grosu, Theorem 5 and Conjecture 6](https://arxiv.org/pdf/1508.04272)

For arbitrary offsets and peg counts, disjoint missing-single pairs and unused triples always satisfy the slope-four lower bound. If all singles are present, the [middle-time proof in Lean](middle-triple.md) gives $w_1+w_2+w_3\le J$ even when the intersection graph of the unused triples contains triangles. It also gives the cap whenever every disk moving at most three times visits at most three pegs. The original local four-peg projections give **$114\le\Gamma_5(42)\le146$**. These are bounds for paths that move every disk with free endpoints. The [complete four-peg certificate](through-35.md) now gives $\Gamma_5(42)\ge118$ and settles the 27-disk tower by a different implication.

## Giving each disk that moves at most twice a distinct pair or triple

Write $w_i$ for the number of disks moving exactly $i$ times on a legal path. The path may contain stationary disks. We claim that

$$
 w_1\le E,\qquad w_1+w_2\le \binom p2+\binom p3=J.
$$

For any unordered pair of pegs used by a move, consider the largest disk that ever traverses that pair. Give each one- or two-move disk a pair for which it is that largest disk, whenever one is available. If several are available, choose one. No two disks receive the same pair.

A disk that moves once from $A$ to $B$ is always on one of those two pegs. A larger disk can never traverse $AB$. The same reasoning covers a disk that goes from $A$ to $B$ and back. Consequently a disk still awaiting a label has an itinerary $A\to B\to C$ with three distinct pegs. There is a larger move across $BC$ and a larger move across $AB$. The first can occur only while this disk is still on $A$, and the second only after it has reached $C$.

Give this disk the unordered triple $\{A,B,C\}$. To see why it can have no smaller competitor for that triple, inspect any smaller disk confined to these pegs. At each of the following moves the smaller disk must clear both endpoints.

| Move, in chronological order | Forced peg of the smaller disk |
| --- | --- |
| A larger disk traverses $BC$ | $A$ |
| The labelled disk goes from $A$ to $B$ | $C$ |
| The labelled disk goes from $B$ to $C$ | $A$ |
| A larger disk traverses $AB$ | $C$ |

The smaller disk therefore makes at least three moves. Every disk given a triple stays on that triple and makes exactly two moves. This proves distinctness of all the labels. In an essential path of length $L$, counting the first, second and third moves separately now gives

$$
 L\ge N+(N-w_1)+(N-w_1-w_2)\ge 3N-E-J.
$$

At $N=J$ the known construction attains $2J-E$, so both capacities are sharp. At $p=5,N=42$ the last inequality alone gives $96$. [Lean proof of the injection and lower bound](../../lean/HanoiShortTrips.lean)

## Reading a path on four pegs at a time

On four pegs $\Gamma_4(s)\ge4s-26$ for every $s$. Indeed, the four-peg essential distance equals $(F_4(s)+7)/4$ for $s\ge3$, and the FS cost has the supporting line $F_4(s)\ge16s-111$ through $s=10$. The remaining sizes are immediate. Take any four pegs $S$ in the original board. Keep just the disks that move one, two or three times and whose whole itinerary lies in $S$. Deleting the other disks and their moves preserves legality. If $s$ disks remain, the sum of $4-m$ over their individual move counts $m$ is at most 26. [Grosu, Theorem 5](https://arxiv.org/pdf/1508.04272) · [Lean four-peg supporting lines](../../lean/HanoiFrameLevels.lean)

A one-move disk visits two pegs, so it appears in $\binom{p-2}2$ of these four-peg boards. A two-move disk visits at most three pegs and appears at least $p-3$ times. A three-move disk visits at most four and appears at least once. Adding the inequalities gives

$$
 3\binom{p-2}2 w_1+2(p-3)w_2+w_3\le26\binom p4.                 \tag{1}
$$

The right side equals the contribution of $E$ one-move disks and $\binom p3$ two-move disks. Each four-set contains six pairs and four triples, contributing $3\cdot6+2\cdot4=26$. When $w_1=E$ and $w_1+w_2=J$, inequality (1) therefore forces $w_3=0$.

At $N=J+1$ the three-move line gives $L\ge 2J-E+3$. Equality would require both capacities to be attained and the extra disk to move exactly three times. This contradicts (1). The construction from the FS recurrence costs at most $2J-E+4$, proving the stated equality. The same argument gives $L\ge 3N-E-J+1$ for every $N>J$. Lean proves these results by iterating one-peg omissions. Any nonnegative weight $w(m)$ with total at most $K$ on $p-1$ pegs gives a weight $(p-1-m)_+ w(m)$ with total at most $pK$ on $p$ pegs. A disk moving $m$ times misses at least $(p-1-m)_+$ pegs. [Lean projection and exact value](../../lean/HanoiEssentialShadows.lean)

## How much is gained for larger disk counts?

Let $N=J+t$, $t\ge0$. Define the two unused capacities and the moves beyond the third by

$$
 D_1=E-w_1,\qquad D_2=J-w_1-w_2,\qquad B=\sum_{m\ge4}(m-3)w_m .
$$

Counting contributions disk by disk gives

$$
 L=2J-E+3t+D_1+D_2+B,\qquad t+D_2=w_3+\sum_{m\ge4}w_m\le w_3+B.
$$

Set $C=2(p-3)$ and $A=3\binom{p-2}2-C$. Subtracting the saturated contribution in (1) gives $w_3\le A D_1+C D_2$. Thus $t\le A D_1+(C-1)D_2+B$. For $p\ge4$, $A\ge C-1\ge1$. Indeed $A-(C-1)=(p-4)(3p-11)/2$. With $K_p=A$,

$$
 \Gamma_p(J+t)\ge 2J-E+3t+\left\lceil t/K_p\right\rceil.        \tag{2}
$$

For five pegs, $J=20$, $E=10$ and $K_5=5$. The result for $t=22$ is $30+66+5=101$. One way to check the five-peg arithmetic at **every** disk count is to add $2(w_1+w_2)\le40$ to $9w_1+4w_2+w_3\le130$. A disk moving $m=1,2,3$ then contributes $11,6,1$, respectively, equal to $16-5m$. For $m\ge4$ this last quantity is negative. It follows that $16N-5L\le170$. Lean proves formula (2) for every $p\ge4$ and $t\ge0$. At 42 disks the upper construction costs 146. Reaching 146 in the lower bound would establish the five-peg tower value $H_5(27)=223$ via the propagation theorem. [Lean general bound and five-peg specialization](../../lean/HanoiEssentialShadows.lean) · [Connection to the 27-disk tower](general-peg-propagation.md)

## A bounded number of pegs suffices at each fixed offset

Consider the proposed lower bound $L\ge 2J-E+4t$ at $J+t$ disks. For every $t\ge1$, a counterexample on any $p\ge4$ implies one at some offset $1\le t'\le t$ on **at most $8t-4$ pegs**. For this implication the lower bound can be tested even past the end of a linear piece.

Indeed, a violation gives $D_1+D_2+B\le t-1$. Since $t+D_2=w_3+\sum_{m\ge4}w_m$ and $B\ge\sum_{m\ge4}w_m$, at least $v=D_1+2D_2+1$ disks move exactly three times. Select $v$ of them. Start a set $S$ with their visited pegs and pad it to at least four pegs if necessary. It has at most $4v$ pegs.

Fix the pair and triple labels from the injection. Whenever a pair contained in $S$ was assigned to a two-move disk, add any remaining peg in its itinerary. There are at most $D_1$ pairs assigned to such disks, since the one-move disks already occupy $E-D_1$ distinct pairs. Each operation adds at most one peg. Repeat until the set stops growing. Every original label contained in $S$ now has its owner's full itinerary there if it has an owner. For a triple label this follows directly from its construction.

On these $s=|S|$ pegs retain the one- and two-move disks whose labels lie in $S$. Their deficits $D'_1,D'_2$, computed with $E_s=\binom s2$, $J_s=\binom{s+1}3$, satisfy $D'_1\le D_1$ and $D'_2\le D_2$. In fact each local pair missing a one-move owner was already missing one globally, and each unused local label was unused globally. Retain also $D'_1+2D'_2+1\le v$ of the selected three-move disks. Delete all other disks. The resulting legal essential path has $J_s+t'$ disks with $t'=D'_1+D'_2+1\le t$. It falls short of $2J_s-E_s+4t'$ by exactly one move, by the length identity above with $B'=0$. Finally

$$
 s\le4v+D_1=5D_1+8D_2+4\le8(t-1)+4.
$$

At $t=1$ the reduction uses at most four pegs and $t'=1$. Thus the single finite lower bound $\Gamma_4(11)\ge18$ suffices for the general first-offset equality. The quantitative estimate (2) uses the four-peg supporting line.

**At offset two only three disk counts need checking.** Offset one is proved above, and the four-peg bound covers every offset on four pegs. In the reduction for $t=2$, a surviving witness must have $D_1+D_2=1$, since two zero deficits already force $w_3=0$. For $p\ge5$ there are two cases.

* If $D_1=1$ and $D_2=0$, let $P$ be the unique pair without a one-move disk. Every three-move disk visits both pegs in $P$. Otherwise take four pegs containing its itinerary and avoiding a missed peg of $P$. These four contain six one-move disks and four triple-labelled two-move disks. Together with the chosen three-move disk they would give an eleven-disk four-peg path of length 17, below $\Gamma_4(11)=18$. Here $v=2$. The two selected itineraries share $P$ and use at most six pegs together. Closing under the one possible two-move pair owner adds at most one more.
* If $D_1=0$ and $D_2=1$, all pairs have one-move disks, so the unique unused label is a triple $T$. The same four-peg argument shows that each three-move disk visits every peg of $T$. The three selected disks use at most six pegs altogether and no closure step adds a peg.

Consequently the universal offset-two lower bound follows from $\Gamma_5(22)\ge38$, $\Gamma_6(37)\ge63$ and $\Gamma_7(58)\ge99$. The constructions attain these values. The projection estimate comes within one move in each case, and the following finite check excludes that last move of savings. The bounded-peg reduction and its offset-two specialization are manuscript proofs.

## Checking the remaining move orders

The finite calculation closes all three gaps. Use the label assignment above and retain all one- and two-move disks. A violation at offset $t$ has $D_1+D_2\le t-1$ and at least $D_1+2D_2+1$ three-move disks. Keep exactly that many three-move disks and discard the rest of the path's disks. The resulting path violates the proposed lower bound by exactly one move at offset $D_1+D_2+1$, on the same board. Consequently, after establishing every smaller offset, it suffices to test assignments with $D_1+D_2=t-1$. This reduction also applies when the original path contains disks moving four or more times.

Let $P$ be the $D_1$ pairs without one-move disks and let $H$ be the $D_2$ unused pair or triple labels. A pair in $H$ belongs to $P$. For each pair outside $P$, the generator includes its one-move disk. For each pair in $P$ outside $H$, it includes a two-move disk that traverses that pair in at least one step. For each triple outside $H$, it includes a two-move disk visiting those three pegs. Finally it includes the selected three-move disks. On more than four pegs, discard any candidate itinerary for such a disk contained in four pegs with six one-move owners and four triple owners. Those eleven disks would make just 17 moves. The four-peg runs omit this pruning rule and verify the eleven-disk base independently.

Two ordering facts reduce the search.

1. **Orienting the singles.** If one single arrives on a peg and another leaves it, the departure must occur first. An earlier arrival would have to land on the waiting disk and then prevent its departure. Assign each peg one plus its last departure time by a single, or zero if it has none. Every singleton arrow goes from a higher clock value to a lower one. Order the pegs by decreasing clock value, breaking ties arbitrarily. The peg labels can now be chosen so that every single goes from a smaller label to a larger one. [Lean proof of the peg order](../../lean/HanoiShortTrips.lean)
2. **A filled triangle.** Suppose all three pairs have singles and the two-move disk goes $a\to b\to c$. The $bc$ single is larger than this disk and must move before it leaves $a$. The $ab$ single is larger and must move after it arrives on $c$. The $ac$ single moves in between the two steps. If it is larger, it requires $a,c$ free at its move. If it is smaller, clearing the two steps forces it to go from $c$ to $a$ between them. The singleton times are therefore $bc,ac,ab$ in that order. The three possible increasing arrangements with $c<a$ would require an arrival followed by a departure on $a$, $b$ or $c$ among these edges. More explicitly, $c<b<a$ fails at $b$, $b<c<a$ fails at $c$, and $c<a<b$ fails at $a$. Thus $a<c$, the $ac$ single goes $a\to c$, and the two-move disk is smaller than all three singles. The five events alternate between the three singles and the two moves.

For each disk the Boolean formula selects exactly one allowed itinerary. Separate strict total orders encode disk sizes and all individual event times. For every move, both endpoints must be clear of every smaller disk. In detail, if another disk's stage on an endpoint lies between its $i$th and $(i+1)$st events, the move must be earlier than its $i$th event or later than its $(i+1)$st. At the first and last stage there is just one alternative. Each disk's events retain their own order. A pair owner is the largest user of its edge. These constraints accept the orders and itineraries of any path retained by the reduction. The generator also replays any satisfying assignment directly against the Hanoi move rule. [Formula generator and replay](../../checks/essential-profiles.py)

| Pegs | Disks | Lower bound tested | Candidate formulas | Result |
|---:|---:|---:|---:|---|
| 4 | 11 | 18 | 1 | All excluded |
| 4 | 12 | 22 | 10 | All excluded |
| 5 | 22 | 38 | 20 | All excluded |
| 6 | 37 | 63 | 35 | All excluded |
| 7 | 58 | 99 | 21 | All excluded |
| 5 | 23 | 42 | 200 | All excluded |

For the seven-peg row only missing pairs are needed since a single missing triple reduces to at most six pegs. At five pegs and offset three there are 45 choices with two missing singles, 110 choices with one missing single and one unused label, and 45 choices with two unused triples. CaDiCaL produced an LRAT proof for every formula in the table. A separate executable reads each generated DIMACS file and its certificate and evaluates the Lean standard library function whose soundness theorem is `LRAT.check_sound`. The mathematical implication from Hanoi paths to the generated formulas is the argument above. To repeat the calculation, run the following commands from the repository root with Python and the project's Lean toolchain installed. [Certificate reader](../../checks/CheckEssentialLRAT.lean)

```text
python checks/essential-profiles.py 4 all --offset 1 --certify
python checks/essential-profiles.py 4 all --certify
python checks/essential-profiles.py 5 all --certify
python checks/essential-profiles.py 6 all --certify
python checks/essential-profiles.py 7 all --certify
python checks/essential-profiles.py 5 all --offset 3 --certify
```

## Counting peg omissions at a first failure

There is a smaller general upper bound on the number of pegs needed at a fixed offset. Among all violations through offset $t$, take the smallest peg count $p$. Assume $p>4$ and use the retained path above, with $d=D_1+D_2\le t-1$ and $w=D_1+2D_2+1$ three-move disks. For a peg $x$, let $s_x$ count missing-single pairs incident to it, $h_x$ unused labels containing it, and $I_x$ selected three-move disks visiting it. Let $o_x$ count pair owners whose label avoids $x$ but whose two-step itinerary visits $x$. On omitting $x$, retain the assigned owners whose labels and itineraries still fit, and the $w-I_x$ three-move disks that still fit. Relative to the surviving peg set the deficits are

$$
 D'_1=D_1-s_x,\qquad D'_2=D_2-h_x+o_x.
$$

If $o_x\le s_x+h_x$, then $D'_1+D'_2\le d$. A surplus of three-move disks above $D'_1+2D'_2$ would give a smaller-peg violation at offset at most $t$ after trimming. Thus $I_x\ge1+s_x+2h_x-2o_x$. The same inequality holds if $o_x>s_x+h_x$, since its right side is then negative.

Each selected disk visits at most four pegs, so $\sum I_x\le4w$. Also $\sum s_x=2D_1$. Write $H_2,H_3$ for the counts of unused pair and triple labels. Then $\sum h_x=2H_2+3H_3$ and $\sum o_x\le D_1-H_2$, since each occupied pair lacking a single introduces at most one outside peg. Summing the inequalities gives $4w\ge p+6D_2$. Consequently

$$
 p\le 4D_1+2D_2+4\le4t.
$$

This bound places a possible first failure at offset three on at most 12 pegs. The following restriction to disks near the missing labels reduces 12 to six.

## Why six pegs suffice at the third offset

Call the set of pegs actually visited by a disk its support. Suppose there is a violation at offset three on $p\ge7$ pegs. By the smaller offsets, $D_1+D_2=2$. Keep the prescribed $w=D_1+2D_2+1$ three-move disks. Each of their supports contains a defect, meaning a missing-single pair or an unused label. Indeed, if a support contained neither defect, exclude one missed peg from each defect and extend the support to four pegs avoiding those exclusions. The intact four-peg bound gives a contradiction.

The following table lists local configurations that cannot occur. Write $P=01$, $Q=02$, $C=012$, using strings of peg numbers for sets. Include all singles except those in the second column and all triple owners except those in the third. The fourth column lists the additional two-move pair owners to keep. An asterisk specifies a three-move disk with arbitrary support on this board. Every row has its own LRAT check.

| Pegs | Missing singles | Missing triples | Pair owners kept | Supports of three-move disks |
|---:|---|---|---|---|
| 4 | $P$ | none | none | $0123$ |
| 4 | $P$ | none | $P$ | $*$ |
| 4 | $P$ | none | none | $*,*$ |
| 5 | none | $C$ | none | $*,*$ |
| 5 | $P,Q$ | none | none | $0123,0124$ |
| 5 | $P,Q$ | none | none | $0123,014$ |
| 5 | $P$ | $C$ | none | $0123,0124$ |

To apply a row, keep the listed disks and delete all others. In particular the rows can drop pair owners even if they exist globally. A retained triple owner stays on its label. Three consequences will be used repeatedly.

* If a support contains a single missing pair $P$ and no missing triple or other missing pair, it has at most three pegs by the first row.
* Suppose this $P$ has a two-move owner. The union of the three-move support with the owner's support must contain the other defect. Otherwise the union has at most four pegs since the two supports share $P$ and each adds at most one peg. Pad to four while avoiding a peg of the other defect and apply the second row.
* If two three-move disks both visit a missing triple $T$, their combined support must contain the other defect. Otherwise the union has at most five pegs since each disk adds at most one peg to $T$. Pad to five while avoiding a peg of the other defect and apply the fourth row.

It suffices to cover all defect labels, all selected three-move disks and all two-move pair owners by six pegs. We can then pad to exactly six and retain every single and triple owner whose label is contained there. Both deficits and all $w$ three-move disks survive. We examine the three possibilities for the deficits.

**Two missing singles and no unused label.** Write $P,Q$ for the two missing pairs. There are three selected disks. If $P,Q$ are disjoint, a support containing both is exactly their union. A support containing only $P$ has at most one peg outside $P$. Together with the owner of $P$ it must cover the two pegs of $Q$. Its extra peg therefore belongs to $Q$. Exchanging $P,Q$ proves that all selected disks stay on the four pegs of $P\cup Q$. The two pair owners add at most two more.

If $P,Q$ intersect, their union $C$ has three pegs. Every selected disk visits at most one peg outside $C$. A disk visiting such a peg $x$ has support $C+x$, $P+x$ or $Q+x$, where $+$ means adjoining the peg. If all outside visits use just one peg, the two pair owners bring the total to at most six. Otherwise pick disks visiting distinct outside pegs $x,y$. Neither support can contain $C$, by rows five and six and the symmetry exchanging $P,Q$. Both supports cannot be $P+x,P+y$, since on $P\cup\{x,y\}$ row three applies after dropping the owner. The same holds for $Q$. Thus one disk uses $P+x$ and the other $Q+y$. The second consequence above forces the $P$ owner's extra peg to be the vertex of $Q$ outside $P$, and conversely for the $Q$ owner. Both owners stay on $C$. The three selected disks add at most three pegs.

**One missing single and one unused label.** Let $P$ be the pair missing its single. There are four selected disks. If the unused label is $P$, every selected support contains $P$ and has at most three pegs by row one. The four disks add at most four pegs to $P$.

Otherwise the unused label is a triple $T$ and $P$ has an owner. If $T$ and $P$ are disjoint, each disk must visit $T$. A disk visiting only the defect $P$ could cover at most four pegs together with its owner, which cannot cover $P\cup T$. Any two of the four disks visiting $T$ must together cover $P$. Each peg of $P$ must therefore occur in at least three of the four supports. This requires six visits outside $T$, but there are at most four, counting distinct outside pegs once per disk.

If $P,T$ share one vertex, the two pegs of $T$ outside $P$ must both be in the union of each $P$-only support and the owner's support. Each can supply at most one of these pegs, so such disks stay on $P\cup T$. Among the disks visiting $T$, at most one can miss the unique peg of $P$ outside $T$, since any two must cover $P$. All the others stay on $P\cup T$. The four core pegs, one possible outside visit and the owner's extra peg give at most six.

If $P\subset T$, a disk visiting an outside peg $x$ has support $T+x$ or $P+x$. Distinct outside pegs cannot both occur in supports of the first type by the last row. Distinct outside pegs cannot both occur in supports of the second type by row three on $P\cup\{x,y\}$. All selected disks therefore use at most two pegs outside $T$, and the pair owner adds at most one.

**Two unused triples.** All singles are present. There are five selected disks, each visiting at least one of the distinct missing triples $T,U$. At least three visit the same triple, say $T$. Any two from this group must cover $U$. If the group has size $z$, each peg of $U$ outside $T$ must occur at least $z-1$ times. There are only $z$ outside places available, so $z\ge3$ forces $|U\setminus T|=1$. The union of the triples has four pegs. At most one disk visiting $T$ misses the remaining peg of $U$, and at most one visiting $U$ misses the remaining peg of $T$. Thus at most two pegs outside the union are used. There are no two-move pair owners to add.

In every surviving case there would be a six-peg violation. On six pegs, up to relabeling, the cases give two ways for two pairs to meet, four ways to choose one pair and an unused label, and three ways for two triples to meet. All nine formulas are unsatisfiable. The four- and five-peg checks cover the smaller boards separately. The construction attains the bound since the width of this linear piece is $\binom{p+1}{4}\ge5$. This proves the third-offset equality for every $p\ge4$.

To reproduce the tests below, two pegs are interchangeable if swapping them preserves the two families of defects and each specified support. Such transpositions generate the full permutation group within each class, so that class may be numbered in its relative singleton order. Between classes the solver considers both orientations. For each filled triangle it requires the endpoint single to point from the initial peg of its owner to the final peg, as proved above. For unrestricted supports the three-move disks are interchangeable and can be named by size. These symmetries allow one test per defect pattern without assuming any order between the defects.

~~~text
python checks/essential-profiles.py 4 local --certify
python checks/essential-profiles.py 5 local --certify
python checks/essential-profiles.py 4 all --offset 3 --up-to-relabeling --certify
python checks/essential-profiles.py 6 all --offset 3 --up-to-relabeling --certify
~~~

## A bound on disks that move three times or fewer

Suppose a tower evacuated with two prescribed pegs empty can contain at most $K$ disks when each disk moves at most $a$ times. On $p$ pegs, an essential path with free endpoints then contains at most

$$
 1+(p-2)(K+1)
$$

disks that move between one and $a$ times. Delete every other disk and take a move of the largest retained disk. All the smaller disks are on the remaining $p-2$ pegs. Consider one occupied peg and the bottom of its stack at this instant. This bottom moves on at least one side of the cut. Starting at the cut, follow that side forward or backward, keeping just that stack. Before its bottom first departs, the smaller disks must clear the source and the destination. They form an evacuation with the original per-disk cap. Each stack therefore has at most $K+1$ disks. Adding the largest disk gives the bound. [Lean capacity transfer and deletion lemma](../../lean/HanoiEssentialShadows.lean) · [Evacuation capacities](general-peg-move-capacity.md)

For every $p\ge4$, write $M=1+(p-2)E$. The evacuation capacity at $a=3$ gives $\Gamma_p(N+1)-\Gamma_p(N)\ge4$ for $N\ge M$. The pair-and-triple capacity gives an increment of at least three for $N\ge J$. Starting from the exact value at $J+3$, these two increments give, for $N\ge M$,

$$
 \Gamma_p(N)\ge (2J-E+12)+3(M-J-3)+4(N-M)=4N-M-J-E+3 .
$$

Here $M-J=1+p(p-1)(2p-7)/6\ge3$. In particular, an exact value at $M$ on the predicted slope-four piece propagates to its right endpoint using the matching upper construction. Each of the two increment rules has a Lean proof. [General increment lemmas](../../lean/HanoiEssentialShadows.lean)

For $a=3$ the evacuation bound is $K=\binom p2-1$, so at five pegs at most 31 disks can move three times or fewer. Above 31 disks each extra disk costs at least four moves. Indeed, delete a disk moving at least four times from a shortest essential path and keep the moves of all the others. At 31 disks formula (2) gives $30+33+3=66$. Hence **$\Gamma_5(42)\ge66+11\cdot4=110$**. Lean also proves the lower bound 107 from the counting arguments alone. The finite lower bound at 23 disks gives a second way to reach 110. At most 20 disks can move twice or fewer, so $\Gamma_5(31)\ge42+8\cdot3=66$. This route uses the finite certificates and the manuscript reduction. A lower bound of 146 would settle the 27-disk tower case. [Lean bounds at 42 disks](../../lean/HanoiEssentialShadows.lean) · [Implication for the tower](general-peg-propagation.md)

## A lower bound uniform in both the offset and the peg count

For all $p\ge4$ and $t\ge0$ the following improvement grows with $t$ at a rate independent of $p$:

$$
 \Gamma_p(J+t)\ \ge\ 2J-E+3t+
        \left\lceil\sqrt[3]{2t/27}\right\rceil .
$$

The ingredient is a five-peg restriction. Fix three pegs $C$ and two further pegs $x,y$. Keep one single on every pair meeting $\{x,y\}$ and the two-move triple owner on every triple meeting $\{x,y\}$. Two three-move disks with supports exactly $C\cup\{x\}$ and $C\cup\{y\}$ cannot coexist with these disks. This uses no owner on a pair or triple internal to $C$. Sort the five pegs by the singleton order. The three positions of $C$ give ten possibilities and the two remaining pegs can be named in order. All ten formulas were excluded with LRAT certificates.

Write $d=D_1+D_2$ and let $V$ consist of every peg in a missing-single pair or an unused label. Then $|V|\le3d$. The support of each three-move disk contains a defect. To see this even for many defects outside its support, restrict to the support itself. On two pegs a single prevents any other disk confined to that pair from moving across it. On three pegs, three singles, the triple owner and a three-move disk are excluded by the intact-triangle check. On four pegs the eleven-disk bound applies.

Consider a three-move disk visiting a peg outside $V$. If its support has size at most three, the other two pegs form a missing-single pair. If it has size four, either it contains a missing triple, or it contains at least two distinct missing-single pairs by the first row of the local table. No defect contains the outside peg, so in the latter case the two pairs must intersect and their union has size three. In particular **every such disk has exactly one outside peg**. Its remaining peg set is one of at most

$$
 D_1+H_3+\binom{D_1}{2}\le d+\binom d2
$$

possibilities, where $H_3$ counts unused triples. Repetitions of the missing pair as an unused pair label add no possibility.

For each of these remaining sets, only one choice of outside peg can occur in the entire path. For a pair this follows from the four-peg table, row three, applied to the pair and two proposed outside pegs. For a triple it is precisely the five-peg restriction above. All labels used in either test meet at least one of the outside pegs and are therefore present with their single or triple owner. The disks for each remaining set are confined to at most four pegs. The stack bound gives at most $1+2\binom42=13$ disks per set.

When $d\ge1$, the three-move disks whose support lies entirely inside $V$ can be replayed on $3d$ pegs, padding with empty pegs. The same stack argument bounds them by $1+(3d-2)\binom{3d}{2}$. For $d=1$ the three-peg instance of that bound follows directly: at a largest move there is only one other peg, and an evacuation from its stack with cap three has at most two disks above the bottom. Equivalently it is the three-peg instance of the evacuation-capacity lemma. Adding the two contributions gives

$$
 w_3\le 1+(3d-2)\binom{3d}{2}+13\binom{d+1}{2}
       =\frac{27d^3-14d^2+19d+2}{2}.
$$

For $d\ge2$ this is at most $27d^3/2$. For $d=0,1$ the already established first two offsets give $w_3\le D_1+2D_2$ by the trimming argument, which also suffices. Finally $t\le w_3+B$. Since $B$ is a nonnegative integer, $2t\le27(d+B)^3$. The length identity gives the claimed bound. For fixed $p$ one can also take the earlier improvement $\lceil t/K_p\rceil$, which is larger for sufficiently large $t$.

~~~text
python checks/essential-profiles.py 3 local --certify
python checks/essential-profiles.py 5 outside --certify
~~~

## Disjoint missing labels cannot violate the slope-four bound at any offset

Take any number of missing-single pairs and unused triples. Assume these distinct sets of pegs are pairwise disjoint. An unused pair label is already one of the missing-single pairs and is counted there once. Then for every $p\ge4$, every $t\ge0$ and every such path on $J+t$ disks,

$$
 w_3\le D_1+H_2+2H_3,\qquad
 L\ge 2J-E+4t+H_2.
$$

In particular any violation of the slope-four lower bound requires two distinct missing labels sharing a peg, for every permissible assignment of owners. This applies to arbitrarily many missing labels. If only disjoint triples are missing, one has the stronger bound $w_3\le H_3$.

Every three-move support contains a missing-single pair or an unused triple by the intact-support argument above. A support containing two disjoint missing pairs would have to be their four-peg union. The configuration with two missing singles $01,23$, all four triple owners present, both pair owners dropped, and one three-move disk visiting $0123$ is impossible. It is an additional LRAT row in the four-peg local check. A triple and another disjoint defect cannot fit on four pegs. Thus every disk can be counted at a **unique** defect $A$. A disk counted at a triple uses at most one other peg. The same holds at a pair by row one of the four-peg table.

Consider two disks counted at $A$. Their combined support must contain another defect. Otherwise, if $A$ is a pair, their union has at most four pegs, and row three forbids the two disks even after the pair owner is dropped. If $A$ is a triple, their union has at most five pegs and the one-triple check there forbids them. For a union of just four pegs the ten-disk cap through $\rho=1$ gives the same conclusion for the triple. For a union of three pegs the stack bound allows only four disks of cap three, while the retained cheap owners together with the two disks would give five. On two pegs two moving disks cannot both be confined to that pair.

Since the other defect is disjoint from $A$, its two pegs must be supplied by the two disks' extra pegs. They must therefore be the distinct endpoints of a missing pair. Three disks counted at $A$ are impossible: their three distinct extra pegs would have to be paired with one another in all three ways, whereas the missing pairs are disjoint. This proves a bound of two disks per defect, and of one if no missing pair exists.

For an occupied missing-single pair $P$, count its two-move owner as well. The support of the owner together with any three-move disk counted at $P$ must cover another defect. Otherwise row two forbids them on four pegs, with the same three- and two-peg arguments on smaller unions. The owner's one extra peg must therefore belong to another missing pair $Q$, and the three-move disk must use the other endpoint of $Q$. This endpoint is unique. Two three-move disks counted at $P$ would have the same extra peg, which was just excluded. There is consequently room for at most one per occupied missing-single pair, two per unused pair, and two per unused triple. These bounds sum to $(D_1-H_2)+2H_2+2H_3$. Substituting into $t+D_2\le w_3+B$ proves the length bound.

**When every pair has a single.** Let $d$ be the number of unused triples and $I$ the number of unordered pairs of distinct unused triples that intersect. Even when they overlap,

$$
  w_3\le d+2I,\qquad L\ge 2J-E+4t+d-2I .
$$

Call a support containing just one unused triple $T$ unmarked, and let $n_T$ count these disks. For any two counted at $T$, their union must contain another unused triple $U$ by the one-triple check on at most five pegs. Neither support contains $U$ on its own. Hence both have distinct extra pegs, $U$ contains both, and $|U\cap T|=1$. In particular no extra peg can be repeated in this group. For fixed $T,U$ at most one pair of disks can supply the two pegs of $U\setminus T$. Writing $I_j$ for the number of unordered pairs of triples meeting in $j$ pegs, this proves $\sum_T\binom{n_T}2\le2I_1$. Since $n_T\le1+\binom{n_T}2$, there are at most $d+2I_1$ unmarked disks.

Every other support is a four-set $S$ containing $k\ge2$ unused triples. If $k=2$, the certified four-peg ten-disk cap gives at most two three-move disks on $S$. If $k\ge3$, there are at most three disks with support exactly $S$, for the following chronological reason. Such a disk follows $a\to b\to c\to e$ on four distinct pegs. Every larger traversal of $ce$ is before its middle move, since from that move on the disk occupies $c$ or $e$. Every larger traversal of $ab$ is after its middle move. Both sorts of larger traversal exist because every edge has a single, which is its largest user. Among the larger disks all traversals of $ce$ thus precede all traversals of $ab$. Upon adding the chosen disk, the two edges occur in both relative orders. No smaller disk can then require either strict order. The same unordered pair of opposite edges cannot be assigned twice, and $S$ has only three pairings into opposite edges.

In both cases the count on $S$ is at most $2\binom{k}{2}$. Each pair of its unused triples determines $S$ uniquely, so these supports contribute at most $2I_2$ altogether. This proves the inequalities. In particular $2I\le d$ suffices for the slope-four lower bound. Without any overlap restriction, $t\le2I+B\le d(d-1)+B\le(d+B)^2$, so the improvement over $2J-E+3t$ is at least $\lceil\sqrt{t}\rceil$ whenever every pair has its single.

**A triangle-free intersection graph.** Keep the assumption that every pair has a single. Make a graph whose vertices are the unused triples, with an edge whenever two triples share a peg. If this graph contains no triangle, then **$w_3\le d$**, for arbitrary numbers of pegs and unused triples. Thus $w_1+w_2+w_3\le J$ and $L\ge 2J-E+4t+d$ in this whole class.

First, each triple $T$ can have at most one unmarked disk. Two would produce the five-set $T\cup\{x,y\}$ and another unused triple $U$ containing $x,y$ and one vertex of $T$. Every third triple on these five pegs meets both $T$ and $U$ and would close a triangle. Relabel $T=012$, $U=034$. The first five-peg formula below excludes the exact supports $0123,0124$ when only $T,U$ are unused.

Next, pairs $T,U$ sharing two pegs form a matching in this graph. Indeed two distinct two-element subsets of a given triple intersect, so two such neighbors would meet one another. Every marked disk has support exactly $C=T\cup U$ for one pair in this matching. For an unmatched triple there is only its possible unmarked disk. It remains to show that the total assigned to a matched pair is at most two, including its unmarked disks. Write $T=012$, $U=013$. The four-peg cap on $C$ already forbids three disks entirely on $C$.

If two marked disks and one unmarked disk occur, their union either stays on $C$ or adds just one peg. In the latter case the supports are $C,C,0124$ up to relabeling. If one marked disk and two unmarked ones occur, the latter must belong to different triples. On five pegs the possibilities are $C,012,0134$ and $C,0124,0134$. In each five-peg case only $T,U$ can be unused there, and the indicated supports are excluded. On six pegs the remaining possibility is $C,0124,0135$. A further unused triple must be disjoint from $T$ or from $U$ to avoid a triangle. The only possibilities in this six-set are $345$ and $245$. Drop both owners regardless of whether they existed. Even with both dropped, the six-peg formula excludes these supports. This proves the bound of two and hence the stated cap.

~~~text
python checks/essential-profiles.py 5 triples --certify
python checks/essential-profiles.py 6 triples --certify
~~~

## Projecting five pegs onto four with specified missing labels

For a five-peg path put $W=3w_1+2w_2+w_3$. A bound $W\le b$ gives $\Gamma_5(N)\ge4N-b$ at **every** disk count. Indeed, the disks moving at least four times contribute nonpositively to $4N-L$. We can bound $W$ using only four-peg move-order formulas, even when the five-peg path has arbitrarily many disks.

Keep the pair and triple owners as above. If $P,H$ are the two sets of missing labels, then

$$
 W=50-|P|-2|H|+w_3
   = w_1+(w_1+w_2)+(w_1+w_2+w_3)\le61-|P|-|H|.
$$

The last inequality uses the five-peg stack bound of 31. To violate $W\le b$ thus requires $|P|+|H|\le60-b$ and at least $k=b+1-50+|P|+2|H|$ three-move disks. If $|P|+|H|\le2$, the first three offsets already forbid $w_3>|P|+2|H|$.

For every pair with a two-move owner choose its extra peg. If that disk only uses the pair, designate any third peg and drop the disk when that peg is omitted. In all other cases the extra peg is its actual third peg. Omit each of the five pegs in turn. Retain every surviving single, triple owner and pair owner whose designated support fits. Write $s,h$ for the counts of missing singles and unused labels on these four pegs. An owned pair whose designated extra peg was omitted now counts as unused. There are $6-s$ singles and $10-h$ retained cheap disks in total.

Let $z$ count three-move disks supported on this four-peg board. Its slope-four supporting line gives $z\le s+2h$, and its stack bound gives $z\le3+h$. For a specified pair of missing-label sets the checker can improve this to $z\le h$ if the formula with $h+1$ such disks is unsatisfiable. Keeping any $h+1$ would otherwise give a satisfying assignment. Every original three-move disk appears on at least one of the five subboards. A candidate is therefore excluded once the sum of the five local upper bounds is below $k$. The integer enumeration tries all five-peg defect patterns and all designated extra pegs. It identifies local patterns only under permutations preserving both label sets. The order of local SAT queries affects runtime alone. [Projection enumeration and certificate driver](../../checks/five-peg-essential-shadows.py)

For $b=54$ there are 24,882 distinct projection patterns after the first three offsets and relabelings. The sum rules exclude them using 150 additional four-peg LRAT checks. This gives $\Gamma_5(N)\ge4N-54$ and in particular **$\Gamma_5(42)\ge114$**.

~~~text
python checks/five-peg-essential-shadows.py --credit 54 --certify
~~~

There is a concrete sufficient condition for the sharp line $W\le50$. If every four-peg path contains at most ten disks moving between one and three times, then summing that bound over the five subboards gives $3w_1+2w_2+w_3\le50$ directly. A single belongs to three subboards, a two-move disk to at least two, and a three-move disk to at least one. This would give the exact essential distance on five pegs throughout $20\le N\le35$ using the upper construction. Lean proves this conditional implication for legal paths. The later [eleven-disk DRAT certificate](through-35.md) establishes the ten-disk premise for every pattern. [Conditional Lean theorem](../../lean/HanoiEssentialShadows.lean)

**Exact values at 24 and 25 disks.** Write $\rho=D_1+H_3$ for the number of missing singles plus unused triples. Omitting a peg can cause a pair owner to be lost. The surviving label was already missing its single, so this cannot increase $\rho$. The four-peg ten-disk cap holds for all 130 local types with $\rho\le4$, by the following certificate check. At $\rho=0,1,2,3,4$ there are respectively 1, 3, 11, 35 and 80 types.

~~~text
python checks/five-peg-essential-shadows.py --four-cap 4 --conflicts 0 --certify
~~~

At $20+t$ disks a violation of the slope-four line has $D_1+D_2\le t-1$. For $t\le5$ this gives $\rho\le4$, since $H_3\le D_2$. Every one of the five projections satisfies the ten-disk cap for its retained disks. With the pair owners designated as above, a single appears on three subboards, a two-move owner on at least two, and a three-move disk on at least one. Summing gives $W\le50$, a contradiction. Thus $\Gamma_5(24)=46$ and $\Gamma_5(25)=50$. In general, four-peg certificates through $\rho=r$ prove the sharp five-peg slope through offset $r+1$ wherever the construction has that slope. The larger-board move-order program can include these certified inequalities with the option **--local-caps**.

The same certificates give a quantitative inequality on every $p\ge5$. Put $K=\binom{p-3}{2}$. If the global $\rho\le r$, each four-set retains at most ten cheap or three-move disks. Summing over all four-sets gives

$$
 \binom{p-2}{2}w_1+(p-3)w_2+w_3\le10\binom p4 .
$$

Here every two-move owner can occur on at least $p-3$ boards including its designated support. The saturated counts $w_1=E$, $w_2=\binom p3$ attain the right side since each four-set contains six pairs and four triples. Substitution gives $w_3\le K D_1+(p-3)D_2$. Therefore $t\le K D_1+(p-4)D_2+B\le K(D_1+D_2+B)$. If $\rho>r$, the length identity already gives $D_1+D_2+B\ge r+1$. Together the two cases prove

$$
 \Gamma_p(J+t)\ge 2J-E+3t+
    \min\!\left(r+1,\left\lceil t\Big/\binom{p-3}{2}\right\rceil\right).
$$

For instance $r=3$ gives $\Gamma_6(45)\ge89$ at $J=35$, $t=10$.

## How many pegs suffice to test the cap on disks with at most three moves?

Fix $r$ and consider paths equipped with the indicated labels and $\rho\le r$. A retained pair owner must be the largest user of that pair, and a triple owner takes two moves on its three pegs. This formulation also covers the labellings inherited on projected boards, even if a larger disk that originally justified a triple label was deleted. The proposed cap is $w_1+w_2+w_3\le J_p$, equivalently $w_3\le D_2$, where $J_p=\binom{p+1}{3}$. **A failure anywhere on $p\ge4$ pegs implies a failure on at most $2r+4$ pegs.**

To see this, choose a failing board with the fewest pegs. For $p>4$, retain the cheap owners and exactly $D_2+1$ three-move disks. Every one-peg omission now obeys the cap by minimality, since $\rho$ cannot increase. Write $h_x$ for the number of unused labels after omitting peg $x$, including any lost pair owners. The number of retained three-move disks that avoid $x$ is at most $h_x$. Every selected disk avoids at least $p-4$ pegs. An unused pair survives $p-2$ omissions, an unused triple survives $p-3$, and at most $D_1-H_2$ omissions counted with multiplicity lose an otherwise surviving pair owner. Hence

$$
 (p-4)(D_2+1)\le\sum_x h_x
    \le (p-2)H_2+(p-3)H_3+D_1-H_2=(p-3)D_2+D_1 .
$$

It follows that $p\le4+D_1+D_2=4+\rho+H_2\le4+2r$. In particular a finite check of this stronger cap for $\rho\le t-1$ through $2t+2$ pegs would suffice for the sharp essential-path lower bound through offset $t$ on every board. The five-peg result above needs only the four-peg part of this test because the one-peg multiplicities there are exactly $3,2,1$.

For $\rho\le1$ the stronger cap itself holds on every $p\ge4$. For $\rho=0$ no three-move disk can fit on its support. For a single missing triple $T$, every three-move support contains $T$. Two such disks fit on at most five pegs and are excluded by the one-triple row there, or by the four-peg cap if $p=4$. For a single missing-single pair $P$, every support contains $P$ and adds at most one peg. If $P$ has a two-move owner, that owner and any one such disk fit on four pegs and row two forbids them. If $P$ is unused, any two such disks fit on four pegs and row three forbids them. In each case $w_3\le D_2$.
