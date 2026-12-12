# A six-move lower bound for tower evacuation

Let $N$ disks start on peg $A$ of a $p$-peg board. They must finish on $q$ specified pegs outside $A$, where $0\le q\le p-2$. Write $L$ for the number of moves. Put

$$
 E_{p,q}=\sum_{a=p-q+1}^{p}\binom a2,\qquad
 C_{p,q}=\sum_{a=p-q+1}^{p}(a^2+a-1)=2E_{p,q}+q(2p-q).
$$

Every such evacuation satisfies $L\ge6N-C_{p,q}$, with equality at $N=E_{p,q}$. Write $H_p$ for the true tower distance, $F_p$ for the Frame–Stewart cost and $J=\binom{p+1}{3}$. The manuscript proves **FS optimality through $J+1$ disks for every $p\ge3$** and the following bound beyond $J$.

$$
 H_p(J+e)\ \ge\ F_p(J)+12e+4\quad(e\ge1),\qquad H_p(J+1)=F_p(J)+16.
$$

The first FS level above $J$ has slope 16. The inequality bounds the distance from the known value at $J$. A separate argument below bounds individual increments after a later threshold. The general evacuation inequality and the matching argument here are manuscript proofs. Lean checks the four-move evacuation inequality, the final-bottom invariant, the replay under peg identifications that vary in availability, the six-move charge at the cut, the full-tower bounds, and the matching bound, and the five-move tracking construction. [Four-move bound and equality at $E_{p,q}$](general-peg-evacuation.md) · [Final bottoms](../../lean/HanoiEvacuation.lean) · [Peg replay](../../lean/HanoiEssential.lean) · [Cut, waiting disk and matching bounds](../../lean/HanoiWaitingDisks.lean) · [Move capacities](../../lean/HanoiMoveCapacity.lean) · [FS increments, equation (2)](https://arxiv.org/pdf/1508.04272)

Tracking successive disks outside the bottom peg extends the exact range to $J+4$ and gives an additional twelve moves in the tower lower bound for $e\ge4$. [Proof through the fourth disk](general-peg-outside-intervals.md)

## The cut at the first departure

Choose a shortest subsequence of the given path that is still legal and ends in the allowed destinations. Its length and each individual move count are bounded by those of the given path. A disk larger than the final bottom on an occupied peg never visits that peg on this subsequence. The empty tower satisfies the claims directly. For a nonempty tower write $b$ for the smallest final bottom, $P$ for its final peg and $r$ for the number of disks up to and including $b$. Cut immediately before $b$ first leaves $A$.

Before the cut the $r-1$ smaller disks clear $A$ and the destination of this move. This takes at least $4(r-1)-p^2+4$ steps by the four-move bound. Every smaller disk moves again after the cut. Indeed, the bottom of its final peg is at least $b$ and has not yet left $A$. A smaller disk fixed on that peg from the cut onwards would prevent the bottom from landing. Let $w$ count the smaller disks making exactly one move in this suffix. There are at least $2(r-1)-w$ suffix moves of the smaller disks. Counting $b$'s own first move gives

$$
 L_{\le b}\ge 6r-p^2-1-w. \tag{1}
$$

At the cut all disks larger than $b$ are still on $A$, and none ever uses $P$. Each of the $w$ disks waits on a peg $U$, then moves directly to its final peg $V$. Both differ from $A$. No two use the same unordered pair. For two in the same direction, the smaller must leave the common source first and then blocks the common destination. For opposite directions, the larger cannot move onto the smaller, and moving the smaller first would trap the larger underneath it. Thus at most $p-2$ pairs touch $P$. The remaining pairs form a simple graph on the $m=p-2$ pegs other than $A,P$, with an orientation $U\to V$ on each edge. Write $g$ for the number of edges, so $w\le p-2+g$.

## What a matching saves

Choose a maximum matching of size $h$, with edges $U_j\to V_j$. Its heads are distinct allowed final pegs other than $P$, so $h\le q-1$. Delete $P$ and identify $U_j$ with $V_j$ for every matched pair. The resulting board has $a=p-1-h$ pegs, including $A$. Split the larger disks into one group for each final peg $V_j$, and a remaining group of all disks ending outside these heads.

- Before the waiting disk moves $U_j\to V_j$, no larger disk can enter $U_j$. They all started this segment on $A$.
- Once that disk lands, the larger disks then on $V_j$ are pinned underneath it. No further larger disk can enter. The larger disks on $V_j$ at the switch are therefore **exactly** those ending there.
- For a group ending elsewhere, $U_j$ is unavailable before the switch and $V_j$ after it. At the switch neither holds a disk of this group. For the group ending on $V_j$, all its moves finish before the switch with $U_j$ unavailable.

Consequently a move of any one group never uses both pegs of a matched pair, even when counting the destination and all currently occupied pegs together. The pairs are disjoint. Project the path of each group by identifying them all at once. Every group move stays legal and the count for each disk is preserved. This reasoning also applies to the remaining group as a whole. Each head group makes a full tower transfer on $a$ pegs. The remaining group evacuates on $a$ pegs into at most $q-1-h$ prescribed pegs, the images of the original destinations other than $P$ and the heads. This count is at most $a-2$. Each larger-disk move belongs to exactly one group.

For later use, $g\le mh$. Give the vertices distinct numbers $0,\ldots,m-1$, and color each edge by the sum of its endpoints modulo $m$. Each color class is a matching because two edges sharing a vertex and a color have the same other endpoint. There are $m$ colors, each of size at most $h$. For the induction below $m\ge1$.

## Paying for the matched edges

Write $c_u=u^2+u-1$. A full transfer of $x$ disks on $u\ge3$ pegs costs at least $6x-c_u$. Indeed, its two lower bounds $4x-2u+1$ and $8x-2u^2+1$ give this on taking their average. For the first bound, cut before the first and after the last move of the largest disk. On each evacuation, only $u-2$ smaller disks can go straight to their final pegs. The second bound is the four-move evacuation theorem applied at the same cuts. With two pegs a feasible full transfer has at most one disk and the same inequality holds. Empty transfers satisfy it too.

Prove $L\ge6N-C_{p,q}$ by induction on $q$ for all permissible $p$ simultaneously. With $q=0$ the tower must be empty. Using the full-transfer bound for the $h$ head groups and the induction hypothesis for the remaining group, all large-disk moves together cost at least

$$
 6(N-r)-h c_a-C_{a,q-1-h}.
$$

Equation (1) charges the first $r$ disks at least $6r-c_p-g$. The constants left in $C_{p,q}$ after subtracting $c_p+C_{a,q-1-h}+h c_a$ are

$$
 \sum_{i=1}^{h}(c_{a+i}-c_a).
$$

Each term is at least $2a+2$. Since $2h\le m$ and $a=m+1-h$, this is at least $m$. The sum pays for all $g\le mh$ edges, which proves the induction step. At $N=E_{p,q}$, consecutive full towers of sizes $\binom p2,\binom{p-1}2,\ldots,\binom{p-q+1}2$ attain $4N-q(2p-q)=6N-C_{p,q}$.

For $q=p-2$ we have $E_{p,q}=J-1$. The true distance on $n\ge1$ disks equals twice the shortest evacuation of $n-1$ disks plus one, by cutting at the largest disk and by reflection. Taking $N=J-1+e$ gives the initial estimate $H_p(J+e)\ge F_p(J)+12e$. The next sections use the cost of the matched edges to exclude paths close to equality.

## The first disk beyond the cubic boundary

There is a constraint on the actual ranks of the final bottoms. Suppose a shortest evacuation with $N=J$ beats the FS construction. Compared with the bound $6N-C_{p,p-2}$, it has only zero or one extra move. Indeed the FS evacuation costs eight more than at $N=J-1$, whereas the lower bound increases by six.

At a cut on $u$ pegs, even one edge disjoint from the bottom peg would use at least $u$ extra moves. To see this, put $m=u-2$ and $a=m+1-h$ as above. For $h\ge1$ the allowance after paying $g$ is at least

$$
 h(2a+2-m)=h(m+4-2h)\ge m+2=u,
$$

because the difference is $(h-1)(m-2h+2)\ge0$. Therefore at **every** cut all one-move suffix edges are incident to the smallest bottom's peg. Deleting that peg and its rank block leaves the other bottoms unchanged. Their larger-disk avoidance property is inherited from the original shortest path, so this argument can continue on the projected path without changing the final ranks. The unused allowance at each cut is nonnegative and the total is at most one. All $p-2$ destinations must be occupied, since dropping one from the bound decreases its constant by at least $c_3=11$.

On $u$ pegs a block of size $r$ has prefix cost at least $2(r-1)-(u-2)$, since at most $u-2$ smaller disks can reach the cut after a single move. This exceeds the four-move prefix line by $2(\binom u2-r)$. Hence $r\ge\binom u2$ at every cut. As the total is $J=\sum_{u=3}^p\binom u2+1$, the successive rank-block sizes, in increasing order of the bottoms, are

$$
 \binom p2,\ \binom{p-1}2,\ \ldots,\ \binom32
 \quad\text{with exactly one entry increased by one.}
$$

In particular, at the **least peg count** that could fail at $J+1$, the increased entry must be the first. Otherwise the first block already costs at least $6\binom p2-c_p=F_p(\binom p2)$. The larger disks then evacuate on $p-1$ pegs at their own first size past the cubic boundary. Their FS cost, plus the first block, attains the parent FS construction cost: the extra disk costs eight evacuation moves in either dimension. This rules out a saving. Three pegs give the base case directly.

At the exceptional first cut there are $\binom p2$ smaller disks. At least one has used four or more prefix moves by the three-move capacity. Measuring the prefix length from $2\binom p2-(p-2)$, the budget is at most three. This excess equals the number of unused one-move destinations plus $\sum_d(\text{prefix moves of }d-2)_+$. Thus at least $p-3$ cut pegs have a disk that came directly from $A$, and at least $p-3$ suffix waiters touch the bottom peg.

In fact **at most two disks in the entire evacuation can move more than four times** in a putative first-post-cubic failure. At each recursive cut let $A_i$ sum $(k-2)_+$ over the prefix counts $k$ of the disks strictly below the bottom in rank, and $B_i$ sum the same quantity for their suffix counts. Every prefix disk moved, and at most $u-2$ moved once. The excess of the prefix cost above its four-move lower bound is therefore at least $A_i-2(r-\binom u2)$. The suffix excess over $2(r-1)-w$ is exactly $B_i$. Summing over the blocks, with total available slack at most one and only one additional rank, gives $\sum_i(A_i+B_i)\le3$. At least two units belong to one disk in the exceptional prefix, leaving at most one for any other disk. A block bottom itself has at most two moves, since each move beyond its first consumes slack. Every remaining disk with more than four total moves consumes a unit in its own block. With zero slack, only the exceptional disk can exceed four moves, and it moves either five or six times.

## A fourteen-move increase at the first disk

In fact $H_p(J+1)\ge F_p(J)+14$ for every $p\ge3$. We prove this by induction on $p$. On three pegs the increase is 16. If the claimed bound fails, the six-move bound and the tower–evacuation identity force the evacuation to cost exactly six more than at $J-1$. All the slack described above is zero. If the first rank block has its usual size, it pays its entire FS price and the remaining evacuation is one disk past the boundary on $p-1$ pegs. By induction that costs at least seven extra evacuation moves, a contradiction. Hence the first block has $r=\binom p2+1$ disks; the larger disks are exactly at the ordinary boundary on $p-1$ pegs, and their move count is exactly the minimum there. Denote this count by $L_0$.

Every bottom goes directly from $A$ to its own final peg, because any second move costs a unit of slack. Just after $b$ moves to $P$, each of the $p-2$ pegs $U$ outside $A,P$ holds a waiting small disk with sole remaining move $U\to P$. Call it $w_U$. Every other disk smaller than $b$ has exactly two remaining moves.

Let $b'$ be the smallest final bottom of the larger disks. Such a disk exists for $p\ge4$. Its direct move is the first landing of any larger final bottom, because all larger bottoms start underneath it. At the cut just before this move on the reduced $u=p-1$ pegs, the prefix of its smaller projected disks attains the four-move lower bound. All $u-2$ permissible cut pegs must be occupied. Indeed, using one fewer destination increases the four-move lower bound by five, from $4t-(u-2)(u+2)$ to $4t-(u-3)(u+3)$ for $t$ smaller disks. The moving disk also uses its destination. Every peg outside $A,P$ must therefore already have been accessible to a larger disk by the first landing of a larger bottom. **All the $w_U$ must have moved to $P$ before that landing.**

Suppose a disk $x$ in the first block ends outside $P$. At the first cut it is on some exterior peg $U$. If it avoids $P$ from this cut onward, put one new smallest disk straight from $A$ onto $U$ before replaying the larger moves. Follow the moves of $x$ from the cut onward and erase the other small disks. The new disk is smaller than every retained disk, the larger tower was still on $A$ at the cut, and all retained moves now avoid $P$. The result evacuates one extra disk on $p-1$ pegs with at most $L_0+3$ moves. The induction hypothesis requires at least $L_0+7$. Hence $x$ has to visit $P$ during the suffix.

It must then take precisely $U\to P\to V$, where $V$ is its final peg. If $x$ is under $w_U$ on $U$, it cannot leave before $w_U$ moves and cannot enter $P$ afterwards because $w_U$ is smaller. If $x$ is above $w_U$, it must leave $U$ first. While it is on $P$ it blocks $w_U$ from landing, so it must land permanently on $V$ **before** $w_U$ moves. The larger final bottom on $V$ would already have to be there, contradicting the order proved in the preceding paragraph.

Thus the entire first block ends on $P$. Its projection costs at least $H_p(r)=F_p(r)$ by cubic optimality. At $r=\binom p2+1$ that price is eight more than at $\binom p2$. Adding the optimal larger-disk cost excludes a six-move increase and closes the induction. The fourteen-move result is a manuscript theorem.

## Excluding the remaining one-move saving

**Theorem (manuscript).** For every $p\ge3$ the first disk beyond the cubic boundary is also FS optimal:

$$
 H_p(J+1)=F_p(J+1)=F_p(J)+16,\qquad J=\binom{p+1}{3}.
$$

Use induction on $p$, starting with the three-peg formula. Suppose $p\ge4$ and a shortest evacuation beats the FS construction. The preceding sections leave one unit of slack above the six-move bound. As in the rank-block argument, the exceptional block must be the first because the first post-cubic disk on $p-1$ pegs is exact by induction. Thus $r=\binom p2+1$. The larger disks on $p-1$ pegs are at their ordinary evacuation boundary; their actual moves number at most $L_0+1$, where $L_0$ is their minimum. Evacuating these disks **plus one new smallest disk** on $p-1$ pegs costs $L_0+8$ by the induction hypothesis. All constructions below keep the original source and the other required final peg empty at the end.

**Every final bottom moves just once.** At any recursive cut on $u$ pegs, all suffix one-move edges touch its bottom peg $P$. If the bottom used two moves, they would be $A\to X\to P$ with $X\ne P$. The extra move consumes the entire unit of slack, so all $u-2$ possible unordered pairs incident to $P$ must occur. The pair with $X$ has to point $P\to X$ because $X$ is clear of smaller disks at the cut. This small disk and the bottom would have to exchange $P,X$. If the small disk moves first it traps the bottom on $X$; if the bottom moves first the small disk blocks its landing. This rules out two moves. More moves exceed the available slack.

Return to the first cut. Every waiting disk now goes $U\to P$. At most one exterior peg $U$ lacks a waiter. All waiters move before the first larger final bottom lands, by the argument on the reduced board in the preceding section: even with one unit of slack, missing a cut peg would cost five. Every other smaller disk has at most three suffix moves, and a third move consumes one unit of slack. If a waiter is missing, every smaller disk makes at most two suffix moves instead.

Call a disk in the first block an outsider if it ends outside $P$. Every outsider $x$ must visit $P$ in the suffix. Otherwise put a new smallest disk on its cut peg from $A$ in one move and follow its suffix along with the larger disks on $p-1$ pegs. This costs at most $(L_0+1)+1+3<L_0+8$. If $x$ starts the suffix on a peg with a waiter, a two-move visit $U\to P\to V$ is impossible by the order argument in the preceding section. Hence it would need three moves.

**There can be at most one outsider.** If every peg has a waiter, two outsiders would consume two third moves. If one peg $U_0$ lacks a waiter, every outsider must start on $U_0$ and take the route $U_0\to P\to V$ to its own final peg. Suppose at least two do so. The smallest of them leaves $U_0$ first. A larger outsider cannot leave $U_0$ for $P$ while this smaller one is on $P$, so a larger outsider stays on $U_0$ until the smaller one reaches its final peg $V$. The larger-disk group starts on $A$ and cannot use $U_0$ until then. A new smallest disk can therefore wait on $U_0$ from the start and jump straight to $V$ when the first outsider lands there. It can stay on $V$ thereafter because that outsider stays. These two moves already contradict the lower bound $L_0+8$ on the smaller board.

With no outsider the first block is a full tower transfer and costs its FS price, so assume there is exactly one, $x$. Every other member of this block ends on $P$. Apart from the bottom, each starts the suffix off $P$ and has at most two moves there. Indeed a missing waiter uses the slack, and with all waiters present $x$ itself needs the third move. Consequently all these other disks, once on $P$, stay. Disk $x$ visits $P$ in a single interval of its suffix, since starting and ending off $P$ and visiting twice would need at least four moves.

There must be a disk $z$ of the first block larger than $x$ that lands on $P$ after $x$ leaves it. Otherwise erase the larger-disk group, keep $x$ on $P$ from its suffix arrival, and delete its later moves. All other first-block moves remain legal: the smaller disks may still land on top, and no larger disk enters or leaves $P$ after that arrival. This constructs a full transfer of $r$ disks using at most the actual first-block cost. That cost is at most $F_p(\binom p2)+7$, strictly below the known $H_p(r)=F_p(\binom p2)+8$. Here $r\le J$ and the larger group already costs at least $L_0$.

Disk $z$ is off $P$ during the entire visit of $x$ to $P$. It cannot move onto $P$ with $x$ there, its only arrival on $P$ is its final move, and this happens later. While off $P$, it makes at most one move, since its whole suffix uses at most two. Now replay the larger-disk moves on $p-1$ pegs with a new smallest disk:

1. Put the new disk on the cut peg of $x$ in one move from $A$ and track $x$ while it is off $P$.
2. On the move that takes $x$ into $P$, put the new disk on the current peg of $z$. Follow $z$ until $x$ exits $P$.
3. On that exit put the new disk on the destination of $x$ and follow $x$ to the end. A jump between identical pegs costs zero.

Throughout, each larger move sees the new disk on the peg of an actual smaller disk that was present during that move. Every jump occurs at an original small-disk move. The new disk is smaller than all retained disks, and every peg it uses differs from $P$. It ends on the final peg of $x$, a permissible destination. The entry and exit jumps replace two original moves of $x$. The total added cost is at most $1+3+1=5$: one initial placement, up to three moves following $x$ including the two replacements, and at most one move following $z$. This evacuates the extra disk for at most $L_0+6<L_0+8$, a contradiction. The induction proves the theorem.

For example the result gives $H_6(36)=225$ and $H_7(57)=367$ by the cubic endpoint formula. The matching, the cut charge, and the legal peg-replay ingredients have Lean proofs. The induction and its final one-outsider case are proved here in the manuscript. At the second disk after $J$, beating FS would allow three units of slack.

## A strict bound beyond the point of equality

In fact for every $e\ge1$,

$$
 H_p(J+e)\ge F_p(J)+12e+4 .
$$

To see this, prove by induction on $p$ that an ordinary evacuation with more than $E_{p,p-2}$ disks has at least two units of slack over $6N-C_{p,p-2}$. On three pegs the ordinary evacuation is a full tower transfer. The tower bound $8N-2p^2+1$ exceeds the six-move tower line by $2(N-\binom p2)$, giving the claim there.

Suppose a path has at most one unit of slack. The proof from the cuts still excludes every edge outside the bottom peg and every indirect move of a final bottom. These arguments use only the slack. Each rank block on $u$ pegs still has at least $\binom u2$ disks, by its two-move prefix bound. In particular the larger disks at the first cut have size at least $E_{p-1,p-3}$. If their size exceeds this value, the induction hypothesis already consumes two units. Therefore the larger group has exactly that size and its length is at most $L_0+1$. The first block now has size $r=\binom p2+e$.

The one-outsider argument applies with this $r$. Its restrictions on suffix counts, waiters and the first landing of a larger bottom used only the one-unit allowance. When inserting one disk on the smaller board, the preceding theorem supplies the cost $L_0+8$. In both the full-first-block case and the case of pinning the outsider on $P$, the comparison needed is that a true transfer of $r$ disks is too expensive. This holds without any restriction on $r$: the available first-block cost is at most $6r-c_p+1$, whereas $H_p(r)\ge8r-2p^2+1=6r-c_p+2e$. The remaining tracking case is unchanged and costs at most $L_0+6$ on the smaller board. This exhausts paths with zero or one unit of slack and proves the inequality.

The same improvement applies to $q\ge1$ prescribed destinations. After evacuating $E_{p,q}+e$ disks, hold those $q$ pegs fixed. With the other $p-q$ pegs, evacuate the remaining consecutive full groups of sizes $\binom{p-q}{2},\ldots,\binom32$ from underneath the original disks. When $p-q=2$ this list is empty. The result is an ordinary evacuation with $E_{p,p-2}+e$ disks. The appended groups have exactly their six-move boundary costs, so any slack of the combined path came from the original one. Consequently

$$
 D_{p,q}(E_{p,q}+e)\ \ge\ D_{p,q}(E_{p,q})+6e+2\qquad(e\ge1).
$$

At $e=1$ enlarge just the first full group from $\binom p2$ to $\binom p2+1$. Its FS price increases by eight. This attains the bound and extends the exact prescribed-destination evacuation distance by one disk for every $p,q$ in the stated range.

## How soon individual increments reach twelve

Let $t_u=\binom u2+u-2$ and $M_{p,q}=\sum_{u=p-q+1}^p t_u$. If each disk moves at most five times, then

$$
 N\le M_{p,q}=E_{p,q}+\frac{q(2p-q-3)}2 .
$$

At the cut, project onto the smaller disks that made at most three prefix moves. By the three-move capacity, there are at most $\binom p2-1$. Every other smaller disk made at least four prefix moves and must move again, so it belongs to the $w$ waiting disks. We obtain $r\le\binom p2+w\le t_p+g$.

On a full transfer with cap five the analogous argument at the first move of the largest disk gives at most $t_u$ disks. All the one-move suffix disks have the same final peg. Their sources at the cut are distinct and occupy at most $u-2$ pegs. [Lean theorem on full transfers](../../lean/HanoiMoveCapacity.lean)

Apply the same matching and induction on $q$. The number of larger disks is at most $h t_a+M_{a,q-1-h}$. To complete the induction it suffices to pay $g$ with $\sum_{i=1}^h(t_{a+i}-t_a)$. Each difference is at least $i(a+1)$. For $h\ge1$ the sum is at least $h(a+1)(h+1)/2\ge h(a+h-1)=hm$, since $a\ge2$. For $h=0$ the graph is empty. This proves the claim.

In the usual evacuation the five-move capacity thus lies between $J-1$ and $J-1+\binom{p-1}{2}$. The lower end is attained even with cap four. For $n\ge J+\binom{p-1}{2}$, deleting a disk that moved at least six times from a shortest evacuation gives $H_p(n+1)-H_p(n)\ge12$. On 50 pegs the affine bound starts at 20,825 disks, and the individual increment bound applies from $n=22{,}001$. For five pegs a dedicated argument gives an earlier individual threshold. [Five-peg estimates](../psi-five.md#twenty-four)
