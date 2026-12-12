# Tracking disks outside the bottom peg

Write $d_p(N)$ for the shortest evacuation of $N$ disks from a tower with its source and one other peg empty at the end. Let $H_p(n)=2d_p(n-1)+1$ for $n\ge1$, and let $F_p$ denote the Frame–Stewart cost. Put

$$
 T_p=\binom p2,\qquad J_p=\binom{p+1}{3},\qquad E_p=J_p-1,\qquad
 c_p=p^2+p-1,\qquad C_p=\sum_{u=3}^p c_u .
$$

The manuscript argument below gives **$H_p(n)=F_p(n)$ through $n=J_p+4$ for every $p\ge3$**. For example $H_6(39)=273$ and $H_7(60)=415$. For all offsets it gives

$$
 H_p(J_p+e)\ge F_p(J_p)+12e+4\min(e,4)\qquad(e\ge0).
$$

At 40 disks on six pegs the estimates on this page leave $285\le H_6(40)\le289$. The subsequent proof excludes 285 and 287 and reaches $J_p+5$ on every board. [Proof of the fifth disk](general-peg-fifth-disk.md)

We use the six-move evacuation bound, the matching estimate, exact optimality at $J_p$ and $J_p+1$, and the three-move capacity. The proof counts several possible trajectories for **one** extra smallest disk, then replaces it by a tower. Lean checks the occupancy bound for any subset of disks under a move cap, the tower replacement on legal move lists, and the full three-transfer tracking construction for representatives with at most two moves each. The general interval count and the final induction are manuscript arguments. [Previous evacuation bounds](general-peg-waiting-disks.md) · [Three-move capacity](general-peg-move-capacity.md) · [Lean proofs](../../lean/HanoiOutsideIntervals.lean)

## Tracking through the intervals off one peg

Start a legal path with a set of small disks all off a peg $P$. The larger disks avoid $P$ throughout. Suppose at every board at least $t\ge1$ small disks are outside $P$. For each small disk $i$ let $k_i$ count its moves on this path and put $B=\sum_i(k_i-2)_+$. An extra smallest disk can track the larger-disk path on the board with $P$ deleted, and finish at the final peg of an actual small disk outside $P$. From any starting peg on the reduced board, **at least one such trajectory costs at most $3+\lfloor B/t\rfloor$ extra moves**, including its initial placement. Each move of the larger disks is replayed once.

An outside interval of a small disk is a maximal consecutive set of board times when it is off $P$. Reserve $t$ independent trajectories, each following a distinct disk currently outside. Initially choose the $t$ outside intervals reaching furthest into the future. Whenever a tracked disk enters $P$, jump to another disk that is outside immediately afterwards and currently untracked. Such a disk exists. It did not move on this step, so it was already outside before the jump. Intervals used earlier and since abandoned have expired. No interval is used twice, and no unused initial interval can be picked later because its end was no later than the first expiry among those chosen. At a larger-disk move each trajectory is on the peg of a real smaller disk; the move remains legal in each separate replay. Jumps take place only at small-disk moves.

Here is the count, including disk moves inside the intervals. Let $f$ count the chosen intervals lasting for the whole path. Let $I$ count chosen intervals touching neither endpoint of the path. There are $t-f+I$ switches: each of the $t-f$ other trajectories uses one initial interval, one terminal interval and some internal intervals. The $f$ disks that never visit $P$ contribute at most $2f+\sum(k_i-2)_+$ actual moves. For a disk ending on $P$ with $j$ internal intervals, at least $1+2j$ of its moves involve $P$, so its moves with both endpoints outside number at most $1+(k_i-2)_+-2j$. For a disk visiting $P$ and ending outside, the corresponding bound is $(k_i-2)_+-2j$, since at least $2+2j$ moves involve $P$. At most $t-f+I$ distinct disks ending on $P$ were used, and the sum of the numbers $j$ over the used disks is at least $I$. Thus the actual outside moves followed cost at most $B+t+f-I$ across the trajectories. Adding at most $t$ initial placements and $t-f+I$ switches gives $3t+B$. Selecting the cheapest trajectory proves the claim.

## A local inequality at a bottom

Write $S_p(N)=d_p(N)-(6N-C_p)$. The four- and six-move bounds give

$$
 S_p(N)\ge0,\qquad S_p(E_p)=0,\qquad
 S_p(N)\ge2(E_p-N)\quad(N\le E_p),\qquad S_p(N)\ge2\quad(N>E_p).
$$

Use a shortest evacuation on $p\ge4$ pegs and let its slack above $6N-C_p$ be $\delta$. Let $b$ be the smallest final bottom, $P$ its final peg, $r$ the number of disks up to and including $b$, and $k=N-r$. All $k$ larger disks avoid $P$. If $\delta\le3$, the matching argument excludes even one one-move suffix edge disjoint from $P$: it would cost at least $p$ units. In particular, if $w$ of the smaller disks move exactly once after the first departure of $b$, then $w\le p-2$.

Write $M$ for the actual number of moves of the $k$ large disks. Split the slack as

$$
 \delta=\sigma+\beta,\qquad
 \sigma=L_{\le b}-(6r-c_p),\qquad \beta=M-(6k-C_{p-1}).
$$

Here $\beta\ge S_{p-1}(k)\ge0$. If $b$ makes $1+a$ moves and $B_0$ is the sum of $(k_i-2)_+$ over the smaller disks' move counts after $b$ first departs, then $\sigma\ge a+B_0$. Indeed, in the cut charge the bottom pays $1+a$, all smaller disks move again and pay exactly $2(r-1)-w+B_0$ afterwards, and $p-2-w$ is nonnegative. The prefix lower bound is unchanged.

Once $b$ first reaches $P$ it stays. Larger disks never visit $P$, so pinning it on its first arrival and erasing later moves would otherwise shorten the evacuation. Track $b$ with a new smallest disk from $A$ up to its arrival, paying $a$ moves before that arrival. At its landing all $r-1$ smaller disks are off $P$ and off the source of this landing. If the entire small group is ever on $P$, its projected cost up to that time is at least $H_p(r)$. Otherwise at least one smaller disk is outside at every subsequent board. If at least $t$ are always outside, use the arrival step for the initial placement in the interval argument. Its $B$ counts only later moves, so $B\le B_0$. Hence

$$
 d_{p-1}(k+1)\le M+a+3+\lfloor B/t\rfloor.                 \tag{1}
$$

All final destinations used by the added disk are allowed in the reduced evacuation. In particular $t=1$ gives $\delta\ge3+S_{p-1}(k+1)$ whenever the small group never gathers. Equation (1) with the actual $B$ can be stronger than this last inequality.

## The smallest disk at the cubic boundary

In **every shortest ordinary evacuation** of $E_u$ disks on $u\ge3$ pegs, the final groups consist of consecutive ranks of sizes $T_u,T_{u-1},\ldots,T_3$, and the smallest disk moves four times.

Indeed slack is zero. At every recursive cut on $v$ pegs the matching is empty and its rank block has at least $T_v$ disks by the two-move prefix estimate. All $u-2$ destinations are used: dropping one from the six-move bound costs at least $c_3=11$. Since the minimum sizes sum to $E_u$, each block has exactly its minimum size. The projected larger path inherits the avoidance of each remaining final bottom's peg by all disks larger than that bottom. Thus the cuts can be taken on the actual path. Each bottom moves just once, and at the first cut $M=d_{u-1}(E_{u-1})$ for $u\ge4$. If the first $T_u$ disks never gather on their bottom peg, (1) extends the larger path by one disk for at most three extra moves. The known first-post-cubic result on $u-1$ pegs requires eight. The first block therefore gathers on $P$, and its entire budget is $6T_u-c_u=H_u(T_u)$. No disk in this block can move again after gathering. Apply the argument recursively to the optimal larger evacuation. For $u=3$ the three-disk evacuation is a full tower transfer.

In the first block, the prefix before its bottom moves and the reversed suffix both evacuate $T_u-1$ disks. Each disk moves at most twice in each segment. On the prefix side this follows because the four-move lower bound agrees with $2(T_u-1)-(u-2)$ there, and at most $u-2$ disks move once. On the suffix side the excess $B_0$ is zero. The smallest disk cannot move just once in either segment. It would go straight from the source to a peg $U$ and stay. No other disk could use $U$: before the smallest moved, none could leave the source. Deleting it would then give an evacuation of $T_u-2$ disks on $u-1$ pegs with cap two, exceeding the three-move capacity $T_{u-1}-1$. This also covers $u=3$, since a two-peg evacuation clearing both pegs has zero disks. Thus the smallest moves twice on each side.

## Two disks beyond the boundary

We prove $S_p(E_p+e)\ge4$ for all $e\ge2$ by induction on $p$. For $p=3$, $E_3=3$ and $d_3(N)=2^N-1$. At $N=5$ the slack is twelve and it increases subsequently. Suppose $p\ge4$ and a path at $N=E_p+e$ has $\delta\le3$. Use the cuts above. Set $d=r-T_p$ and $z=k-E_{p-1}$, so $d+z=e$.

If the first block gathers, its tower cost is at least $6r-c_p+2|d|$, using both tower lines of slopes four and eight. Thus $\delta\ge2|d|+S_{p-1}(k)$. For $z\ge2$ the induction hypothesis gives four; for $z=1$ the strict bound gives two and $d\ge1$ gives two more; for $z\le0$ we have $d\ge2$. Gathering is impossible in the proposed path.

Now $\delta\ge3+S_{p-1}(k+1)$ by (1). The only size with zero slack is $E_{p-1}$ by the strict bound above it and the four-move bound below it. Therefore $\delta=3$, $k=E_{p-1}-1$, and $r=T_p+e+1$. Put $L_0=d_{p-1}(E_{p-1})$. The six-move line at $k$ is $L_0-6$ and the four-move bound gives $M\ge L_0-4$. In particular $\beta\ge2$ and $\sigma\le1$.

The bottom must now go directly to $P$. If it went $A\to X\to P$, this would consume the local unit, so all $p-2$ one-move edges incident to $P$ would have to occur. The edge between $P$ and $X$ would be $P\to X$, impossible while the larger bottom must move $X\to P$. More moves exceed the local budget. Thus $a=0$, and $B\le1$. After the bottom lands every smaller disk makes at most three moves.

At any later board, reverse the moves of just the disks smaller than $b$ currently on $P$ back to this landing. They start together and end with both $A$ and $P$ empty, each moving at most three times. Their number is at most $T_p-1$ by the three-move capacity. Hence **at least $r-T_p=e+1\ge3$ smaller disks are outside $P$ at every board** of this suffix. Applying (1) with $t=3$ gives a replay with at most three moves of the new smallest disk. If $\sigma=1$ then $\beta=2$ and $M=L_0-4$, contradicting minimality at $E_{p-1}$. If $\sigma=0$, then $\beta=3$ and $M=L_0-3$. The replay would be a shortest evacuation at $E_{p-1}$ with at most three moves of its smallest disk, contradicting the boundary result. This finishes the induction.

Since $H_p(E_p+e+1)=2d_p(E_p+e)+1$, this gives the claimed tower lower bound. At $e=2$ it equals the FS construction for $p\ge4$: both disks are in the level with tower increment sixteen. Three pegs are exact by their own formula. For $q\ge1$ prescribed destinations the same argument of appending the missing full groups gives $D_{p,q}(E_{p,q}+e)\ge D_{p,q}(E_{p,q})+6e+4$ for $e\ge2$. For $p\ge4$ equality at $e=2$ is attained by adding two disks to the first full group. [Prescribed-destination construction](general-peg-waiting-disks.md)

## Tracking from the first cut when the bottom moves several times

Use the suffix beginning at the first departure of $b$, and write $k_i$ for the whole suffix move count of disk $i<b$. Let $Y$ be any subset of those disks. At the **final landing of $b$** every member of $Y$ is off $P$ and off the source of the landing. Suppose at least $t\ge1$ members are outside $P$ at every board from the landing onwards. Write $B_Y=\sum_{i\in Y}(k_i-2)_+$. If $b$ moves directly to $P$, the interval construction replays the larger moves with at most $3+\lfloor B_Y/t\rfloor$ marker moves. The same bound holds if any one-move disk goes **into** $P$, however many times $b$ moves.

Indeed such a waiting disk stays on its initial peg until after $b$ lands. Choose the $t$ initial interval representatives at the landing as before. For each such disk $i$, consider a separate replay starting at the first cut, when the larger disks are still on $A$.

- If $i$ has stayed off $P$ up to the landing, move the marker to its cut peg and follow its moves up to the landing.
- If $i$ has touched $P$, place the marker on the waiting disk's cut peg. At the landing switch to the current peg of $i$. Disk $i$ has already paid for at least one departure from $P$, which covers this switch.

Thus each trajectory uses one initial placement, followed by a cost bounded by its representative's moves before the landing. Those representatives are distinct. In the interval count, charge these costs to their respective disks along with the actual horizontal moves followed after the landing. The post-landing moves entering and leaving $P$ still supply all the deductions $1+2j$ or $2+2j$ in that count. The total is at most $3t+B_Y$. The same waiting disk can be used in different replays because each replay carries just one marker. This proof works also when $b$ makes exactly two moves $A\to X\to P$. The marker can be placed on $X$ at the first departure, before any large move, and $b$ keeps $X$ unavailable to the larger disks until its landing on $P$.

A one-move disk going **out of** $P$ gives a different bound of $a+1$. Follow $b$ up to the departure of that disk, then put the marker on its final peg. The departure must precede the landing of $b$, and at most $a$ moves of $b$ were followed. In both constructions the marker finishes on an allowed destination.

We will discard some disks from the interval count. Set $d=r-T_p$. If we discard $h$ disks and the remaining $r-1-h$ each use at most three moves after the landing, **at least $d-h$ remain outside $P$ at every board thereafter**. Reverse just those remaining disks now on $P$ back to the landing. They form a capped evacuation from $P$ with $P$ and the source of the landing empty at the end. Its capacity is $T_p-1$. This proof also applies when the source of the landing differs from $A$.

Finally, a marker trajectory with $m$ moves can be replaced by $j$ smallest disks, each marker move becoming a full transfer of the little tower. Larger moves are legal while the tower is parked, and the transfers are legal above any fixed configuration of larger disks. This gives

$$
 d_{p-1}(k+j)\le M+m F_{p-1}(j).                                      \tag{2}
$$

In particular $F_{p-1}(j)=2j-1$ for $1\le j\le p-2$. One can put each of the first $j-1$ disks on a distinct spare peg, move the largest, then stack the others. For the two-disk improvement above, (2) gives a short alternative to using boundary rigidity: $k=E_{p-1}-1$, $m\le3$, and $M\le L_0-3$. Cloning into two disks yields $d_{p-1}(E_{p-1}+1)\le L_0+6$, while the first post-boundary disk requires $L_0+8$.

## Three disks beyond the boundary

We prove $S_p(E_p+e)\ge6$ for every $e\ge3$. The three-peg formula gives the base directly. For four pegs Bousch's theorem gives the FS increments, so each evacuation increment after $E_4$ is at least eight. For five pegs $H_5(20)=111$ and $H_5(23)=159$, giving $S_5(E_5+3)=6$. Every tower increment from disk 24 onwards is at least twelve by the five-peg cap-five bound, so this slack persists. The five-peg base uses the project's finite results. [Four-peg theorem, Corollary 4.1](https://www.imo.universite-paris-saclay.fr/~thierry.bousch/preprints/revespzl.pdf) · [Five-peg exact distances](finite-search.md) · [Five-peg move cap](../psi-five.md#twenty-four)

Now take $p\ge6$ and suppose a shortest evacuation at $E_p+e$ has $\delta\le5$. Since $\delta<p$, every one-move edge meets $P$. The earlier charge gives the stronger bookkeeping inequality

$$
 \sigma\ge a+B_0+(p-2-w),\qquad \delta=\sigma+\beta .
$$

Write $u=p-1$, $L_0=d_u(E_u)$ and $z=k-E_u$, so $d+z=e$ and $M=L_0+6z+\beta$. If the first block ever gathers on $P$, then $\delta\ge2|d|+S_u(k)$. For $z\ge3$ apply the induction hypothesis. For $z=0,1,2$ use $S_u(k)\ge2z$ and $d\ge3-z$. For $z<0$ the tower term alone exceeds five. Hence the block never gathers. Inequality (1) gives $\delta\ge3+S_u(k+1)$. If $z\le-3$, the four-move line gives $S_u(k+1)\ge4$. If $z\ge1$, the two-disk improvement gives the same. This leaves $z=-2,-1,0$.

**For $z=-2$ or $-1$**, the four-move line gives $\beta\ge-2z$. Thus $\sigma\le1$ or $\sigma\le3$, respectively, and in both cases $d=e-z>\sigma$. Discard the disks with $k_i>2$. There are at most $B_0\le\sigma$ of them. The occupancy bound leaves at least one retained disk outside at every board from the landing onwards. These retained disks have $B_Y=0$. If $b$ goes directly to $P$ or an incoming waiting disk exists, the marker therefore needs at most three moves. Otherwise all waiters go out of $P$. There is at least one because $p-2\ge4>\sigma$. Their distinct heads are final destinations other than $P$, of which there are at most $p-3$. Hence $a+1\le\sigma\le3$, and the outgoing construction again costs at most three.

Apply (2) with $j=2-z$, which is at most four and hence at most $p-2$. The reduced board would evacuate $E_u+2$ disks for at most

$$
 L_0+6z+\beta+3(2j-1)=L_0+\beta+9\le L_0+14 .
$$

The two-disk bound requires $L_0+16$.

**For $z=0$**, $M=L_0+\beta$. If $\beta+a+B_0\le4$, (1) costs at most $L_0+7$ for $E_u+1$, contradicting its $L_0+8$ lower bound. Otherwise $\beta+a+B_0=5$, forcing $w=p-2$. If $b$ first moves to a peg $X\ne P$, the pair $\{P,X\}$ occurs. Since $X$ is empty of smaller disks at the first cut, it is an outgoing waiter. Tracking it costs at most $a+1$, which gives at most $L_0+6$ in total.

It remains that $b$ moves directly to $P$. When $B_0=0$, (1) costs at most three marker moves, and (2) with $j=2$ again gives $L_0+14<L_0+16$. When $B_0>0$, discard the $h$ disks with $k_i\ge4$. Then $h\le\lfloor B_0/2\rfloor\le2$ and the retained disks have $B_Y\le B_0-2h$. At least $t=d-h\ge3-h\ge1$ of them remain outside. If $h>0$ then $B_Y<B_0$, and if $h=0$ then $t\ge3$. Either way $\lfloor B_Y/t\rfloor\le B_0-1$. The one-marker cost is now at most $L_0+\beta+3+B_0-1\le L_0+7$. This closes the induction.

The tower identity gives $H_p(J_p+e)\ge F_p(J_p)+12e+12$ for all $e\ge3$. The FS construction attains it at $e=3$ for $p\ge4$, and three pegs are exact separately. Appending the missing full groups as in the previous section gives $D_{p,q}(E_{p,q}+e)\ge D_{p,q}(E_{p,q})+6e+6$ for $1\le q\le p-2$ and $e\ge3$. At $e=3$, increasing the first group by three disks attains this bound for $p\ge4$.

## Restrictions on a counterexample further along the same level

The same proof gives a restriction at variable offset $e$. Suppose a path at $E_p+e$ has $\delta<2e$, all its one-move suffix edges meet $P$, and either $b$ moves directly to $P$ or an incoming waiting disk exists. Let $u=p-1$ and keep $d=r-T_p$, $z=k-E_u$, $e=d+z$. Assume

$$
 1\le d\le p-2,\qquad d_u(k)\ge L_0+8z,\qquad d_u(E_u+e)\ge L_0+8e .
$$

The two child bounds are available at a counterexample of smallest disk count across all peg counts in the tower level of slope sixteen. Both child towers have fewer disks. For negative $z$ the four-move bound already suffices, and for nonnegative offsets the child's FS evacuation increments from $E_u$ are at least eight. If $2e\le p$, the matching estimate automatically excludes external edges.

Let $m_3$ count the smaller disks making three or more moves after the first cut. Then

$$
 d\ge6,\qquad m_3\ge d,\qquad 2z+4\le\beta\le 2z+d-2.             \tag{3}
$$

Indeed $\beta\ge2z$, so $B_0\le\sigma\le2d-1$. If $m_3<d$, discard those $m_3$ disks. Some retained disk is always outside after the landing, and the remaining excess is zero. A three-move marker cloned into $d$ disks costs at most $L_0+6z+\beta+3(2d-1)\le L_0+8e-4$, a contradiction. Thus $d\le m_3\le\sigma$ and $\beta\le 2z+d-1$. Next discard only the $h$ disks with $k_i\ge4$. Since $2h\le B_0<2d$, at least $d-h\ge1$ retained disks remain outside. Their excess satisfies $B_Y\le B_0-2h<2(d-h)$. The interval lemma gives a marker costing at most four moves. Cloning it into $d$ disks now requires $L_0+8e\le L_0+6z+\beta+4(2d-1)$, proving the lower bound on $\beta$.

We can also exclude $\sigma=d$. Equality would force $a=0$, $B_0=m_3=d$, and $w=p-2$. Exactly $d$ smaller disks have three suffix moves, and the others have at most two. Each exterior peg $U$ has a waiter $w_U$ whose only suffix move is $U\to P$, since $P$ was empty of smaller disks at the cut. Call the disks with at most two moves cheap.

Every cheap disk must end on $P$. A cheap disk avoiding $P$ could itself be followed for at most three moves including setup. One ending outside but visiting $P$ would go directly from its cut peg $U$ to $P$ and then out. Such a disk must start above $w_U$: if it were underneath, the smaller waiter would first land permanently on $P$ and prevent its entry. It must leave $P$ before $w_U$ lands, since two disks cannot exchange $U$ and $P$ and leave this disk underneath a permanent waiter. More explicitly, during a temporary stay on $P$ no other disk can land there permanently: a larger arrival is illegal and a smaller arrival prevents the departure. Start on $w_U$, then jump to the outsider when it exits. This costs at most two. Either cheap replay contradicts the child bound as above.

Each cheap disk enters $P$ just once and stays, since it starts outside, ends inside and moves at most twice. Let $\tau$ be the last cheap arrival. Cheap disks exist because there are $p-2$ waiters. After $\tau$ all $d$ three-move disks stay outside: the three-move occupancy bound requires at least $d$ outsiders at every board. If one of them, $y$, visited $P$, the visit has already ended by $\tau$. If $y$ has no horizontal move after its exit, follow the last cheap disk until $\tau$ for at most two moves including setup, and switch to $y$ there. If $y$ has a horizontal move after its exit, it had none before entering $P$. It went directly from its cut peg $U$ to $P$, and as above it must exit before $w_U$ lands. Starting on $w_U$, switching to $y$ upon exit and following its remaining move costs at most three.

It remains that all $d$ three-move disks avoid $P$ for the whole suffix. Retain **all $d$ of them** together with the larger disks. Their arrangement at the cut can be prepared from $A$ on $p-1$ pegs in at most $2d-1$ moves. Indeed if it occupies $q$ pegs, temporarily park the $d-q$ nonbottom disks on distinct pegs outside $A$ and those $q$ pegs. There is room since $d\le p-2$. Working from smallest to largest, each bottom goes directly to its peg and each nonbottom to its temporary peg, after which the nonbottom disks can be stacked in decreasing order. This costs $2d-q$. Replaying the selected disks' actual moves thus evacuates $k+d=E_u+e$ disks in at most $M+5d-1$. Since $\beta\le2z+d-1$, this is at most $L_0+8z+6d-2<L_0+8e$. We conclude $\sigma\ge d+1$ and hence $\beta\le2z+d-2$. Comparing with $\beta\ge2z+4$ gives (3).

## Four disks beyond the boundary

We prove $S_p(E_p+e)\ge8$ for $e\ge4$ by induction on $p$. On three and four pegs use the known exact formulas. On five pegs $H_5(24)=175=H_5(20)+64$, and from here each tower increment is at least twelve. This gives the five-peg base for all $e\ge4$. [Five-peg exact distances](finite-search.md) · [Increment bound](../README.md)

Suppose $p\ge6$ and $\delta\le7$. We first exclude every external edge. For $p\ge8$ one would cost at least $p$. For $p=6,7$ a matching of size $h\ge2$ already costs at least $h(p+2-2h)\ge8$ above the six-move bound, since $h\le\lfloor(p-2)/2\rfloor$. If the matching size is one, every pair of edges intersects, so the graph is a star or a triangle: two edges meeting a vertex force any edge missing it to join their other endpoints, after which no fourth edge is possible. Write $g$ for its edge count. The unused allowance is $c_{p-1}-c_{p-2}-g$. For $p=7$ this is at least $12-4=8$.

For $p=6$, $g\le3$ and the allowance is $10-g$. The only possibility is $g=3$, $\delta=7$, with equality at every comparison in the matching proof. Choose **any** of the three edges as the matching. On the four-peg reduced board its head group makes a full transfer at cost $6x-c_4$. The tower lines of slopes four and eight force $x=T_4=6$ and cost 17. The remaining group evacuates on four pegs at zero slack, which forces its size to be $E_4=9$. Thus $k=15$, and every distinct head carries six larger disks. Three distinct heads would require 18 disks. If two edges have the same head $V$, their two distinct sources both remain unavailable to the head group until all six disks have settled on $V$: the corresponding one-move waiter blocks each source before its move and pins the whole head group afterwards. Omitting those sources and $P$ leaves only three pegs to transfer six disks, at a cost of at least 63. All those moves still belong to the head group charged 17. Both possibilities are impossible.

We may therefore use the local bookkeeping with no external edges. Let $\tau$ be the actual prefix cost in excess of $4(r-1)-p^2+4$. Counting the moves exactly at the cut gives

$$
 \sigma=\tau+a+B_0+(p-2-w),\qquad \tau\ge0 .
$$

If the first group gathers, $\delta\ge2|d|+S_u(k)\ge8$: use the induction hypothesis for $z\ge4$, the previous three bounds for $0\le z\le3$, and $d\ge5$ for $z<0$. Otherwise (1) gives $S_u(k+1)\le4$. The four-move bound below $E_u$ and the three-disk bound above it leave $-3\le z\le1$. Throughout this argument $M=L_0+6z+\beta$, $\beta\ge\max(0,-2z)$, and $d=e-z\ge4-z$. On the child board $d_u(E_u+v)\ge L_0+8v$ for $1\le v\le4$ by the previous results and the induction hypothesis. Four extra disks can be prepared there because $u\ge5$.

**Negative offsets with $\sigma\le1$.** Here $b$ moves directly, all smaller disks have at most three suffix moves, and at least $d$ end outside. Let $\ell=p-2-w$, so $B_0+\ell\le1$. A cheap final outsider that visits $P$ goes $U\to P\to V$. If $U$ has a waiter, that waiter supplies a marker costing two as in the proof of (3). If two such outsiders start on the same $U$, the larger must still be on $U$ when the smaller exits $P$, since it cannot enter $P$ with the smaller there. A marker starts on $U$, then jumps to the smaller disk's final peg. Thus unless a two-move marker exists, at most $\ell$ cheap visiting outsiders exist. At least $d-B_0-\ell\ge d-1\ge4$ cheap outsiders avoid $P$ throughout. Prepare four of them at their cut pegs for at most seven moves and replay their at most eight moves. With a two-move marker the four-disk cost is at most fourteen instead. Either way $d_u(k+4)\le M+15\le L_0+6z+22<L_0+8(z+4)$ for $-3\le z\le-1$. In particular $z=-3$ is finished, since $\beta\ge6$ forces $\sigma\le1$.

**The remaining negative offsets.** If $z=-2$, then $\sigma\le3<d$. If $z=-1$, then $\sigma\le5\le d$. When $b$ makes one or two moves, or an incoming waiter exists, discard every disk with more than two suffix moves. Provided $B_0<d$, a retained disk is always outside and the marker costs at most three. The only outstanding possibility is $B_0=\sigma=d=5$ at $z=-1$. The equality argument following (3) then supplies either a three-move marker or five three-move outsiders avoiding $P$ throughout. That dichotomy used only the move counts. In the second case retain four outsiders, at a cost of at most $7+12=19$ in addition to $M$.

Otherwise $a\ge2$ and there is no incoming waiter. At least one outgoing waiter exists, since $w=0$ would give $\sigma\ge p-2+a\ge6$. Its marker costs $a+1$, so $a=2$ suffices. For $a\ge3$ there are at most $p-3$ outgoing waiters, one per allowable head. Hence $\sigma\ge a+1$, forcing $z=-1$ and $\tau+B_0\le1$. Choose the first outgoing waiter to move. We show that three marker moves still suffice.

At the cut let $o$ count the smaller disks outside $P$. The other $r-1-o$ disks have made a full transfer to $P$. The four-move tower line and the exact prefix budget imply

$$
 4(r-1)-p^2+4+\tau\ \ge\ 4(r-1-o)-2p+1,\qquad
 4o\ge p^2-2p-3-\tau.
$$

Since $p\ge6$ and $\tau+B_0\le1$, this gives $o-B_0>p-3$ (already $o\ge5$ when $p=6$). These cheap initial outsiders occupy at most $p-3$ pegs, since $A$, $P$ and the first target of $b$ are excluded. If one stays outside until the waiter moves, follow it from the cut. If it has spent at most one move, switch to the waiter's permanent destination; if it has spent two, it can itself be followed to the end. Both cost at most three including setup. Otherwise every cheap initial outsider visits $P$ before the waiter moves. It must be smaller than the waiter and must leave before the waiter can depart. Its two moves are therefore $U\to P\to V$ with $V$ permanent. Two start on the same $U$, giving the two-move marker just proved.

In these remaining negative cases $\sigma\ge2$, hence $\beta\le5$. Clone a three-move marker into four disks for at most 21, or use the 19-move preparation and replay above. This costs at most $L_0+6z+26<L_0+8(z+4)$ for $z=-2,-1$.

**Offsets $z=0,1$.** If $b$ moves indirectly and no incoming waiter exists, an outgoing waiter gives at most $a+1$ marker moves with $\beta+a+1\le7$ because $w\le p-3$. If there are no waiters, (1) costs at most $a+3+B_0$ and $\beta+a+3+B_0\le7-(p-2)+3\le6$. Both contradict the child cost at $k+1$, which exceeds $L_0+6z+7$.

With direct landing or an incoming waiter, put $j=4-z\le d$. If $B_0<d$, discarding the expensive disks gives a three-move marker. Cloning it into $j$ disks gives at most $L_0+6z+7+3(2j-1)=L_0+28<L_0+32$. Otherwise $\beta\le7-d\le3+z$. Since $\beta\ge2z$ also holds, $B_0\le7-2z\le2d-1$. Discard the $h$ disks with at least four moves. At least $d-h$ retained disks stay outside at every board and their excess is less than $2(d-h)$, giving a four-move marker by averaging. Its $j$-disk replay costs at most $L_0+6z+(3+z)+4(2j-1)=L_0+31-z<L_0+32$. This excludes the last cases.

Consequently $H_p(J_p+e)\ge F_p(J_p)+12e+16$ for $e\ge4$. At $e=4$ the usual construction attains this for $p\ge4$. For $1\le q\le p-2$, appending the missing groups gives $D_{p,q}(E_{p,q}+e)\ge D_{p,q}(E_{p,q})+6e+8$ for $e\ge4$. For $p\ge4$ the first group has four more FS disk increments of cost eight available after $T_p$, so this too is exact at $e=4$.

## A variable-offset bound when the bottom moves directly

Suppose the disk count is smallest among counterexamples across all peg counts, the tower offset $e$ lies in the level of slope sixteen, no one-move edge is external, and $1\le d\le p-2$. All child evacuations used below have smaller tower disk counts and hence satisfy $d_u(E_u+s)\ge L_0+8s$ whenever used. For $s<0$ the four-move line suffices for this last inequality. For **direct** landing of $b$, write $v=\sigma-d$. Then

$$
             5v\ \ge\ 2d+2,\qquad d\ge9 .                            \tag{4}
$$

Here is the counting behind the estimate. As in (3), a three-move marker would contradict the child bound after cloning into $d$ disks. Discard the $h$ disks with at least four suffix moves. Write $\ell=p-2-w$ and $m=m_3$. Then

$$
 h+(m-d)+\ell\le v,\qquad m\ge d .
$$

At least $d-h$ retained disks end outside, by the three-move capacity. Call a retained final outsider a direct visitor if its first move is into $P$. It must leave $P$ and can move at most once after its exit. A direct visitor starting on a peg with a waiter gives a three-move marker by following that waiter until the visitor exits. For two direct visitors on the same initial peg, follow their common peg until the first exits, then follow that disk for at most one more move. Thus there are at most $\ell$ direct visitors. Every cheap final outsider is one of them, since a cheap disk avoiding $P$ could itself be tracked for three moves. Write $C\le\ell$ for the number of cheap final outsiders.

Every other retained visitor ending outside has the move pattern “one horizontal move, entry, exit”, with no move after the exit. Call its stay on $P$ its visit interval. Let $\tau$ be the time at which the last cheap disk ending on $P$ enters it, taking $\tau$ to be the first cut if there is no such disk. Each such cheap disk stays on $P$ after its one entry. No visit interval can finish by $\tau$: following the last cheap disk until its entry, then switching to the visitor's permanent final peg, would cost at most three. If two visit intervals are disjoint, track the disk whose visit starts later. Until the earlier visitor exits it makes at most one horizontal move. Switching to the earlier visitor upon exit again costs at most three. The visit intervals therefore intersect pairwise. Intervals on a line with pairwise intersections have a common board time, and this time can be chosen at or after $\tau$ because every exit is later than $\tau$.

At any such time, all cheap disks ending on $P$ are there. At least $d-h$ retained disks are outside, at most $C$ of which are cheap. Of the $m-h$ retained three-move disks, at most $m-d+C$ can therefore be on $P$. This bounds the number of visit intervals. Subtracting these visitors and the direct visitors from the final outsiders leaves at least

$$
 d-h-\ell-(m-d+C)\ \ge\ d-2v
$$

retained disks that avoided $P$ for the entire suffix. If $j=d-2v>0$, prepare $j$ of them on the reduced board for at most $2j-1$ moves, and replay at most $3j$ actual moves. This gives $L_0+8(z+j)\le M+5j-1$, or $3j+1\le\beta-2z$. On the other hand $\delta\le2e-1$ gives $\beta-2z\le d-v-1$. Combining the two gives $5v\ge2d+2$. If $d-2v\le0$, the same conclusion follows from $d\ge6$ in (3). Finally (3) gives $\beta-2z\ge4$, hence $v\le d-5$. These two bounds imply $d\ge9$.

**Consequence for the fifth disk.** For $p\ge10$, a counterexample at $J_p+5$ cannot be smallest across all peg counts. To see this, suppose it were. Then $\delta\le9<p$, so there are no external edges. The child bounds give $\beta\ge2|z|$, using the four-move line for $z<0$. Thus $|z|\le4$ and $d=5-z\ge1$. The only case with $d>p-2$ is $p=10$, $d=9$, $z=-4$. It has $\sigma\le1$, direct landing and $B_0\le1$. Discarding the expensive disks gives a three-move marker. Cloning it into eight disks would cost at most $M+45\le L_0-24+9+45=L_0+30$, while the child at $E_u+4$ needs $L_0+32$.

Now $d\le p-2$. If there is an outgoing waiter and $b$ moves indirectly, the prefix inequality in the four-disk proof gives $4o\ge p^2-2p-3-\tau_0$, where $\tau_0$ is the prefix excess. Since $\tau_0+B_0\le9$, we have $\tau_0+4B_0\le36<(p-3)^2$. Therefore $o-B_0>p-3$. The same argument with the first outgoing waiter supplies a three-move marker, contradicting the child bound after cloning into $d$ disks. With no waiters and an indirect move, $\sigma\ge p-2+a$ permits only $p=10$, $a=1$, $\beta=B_0=0$; the stationary support at the intermediate peg supplies the three-move marker. All other cases have direct landing or an incoming waiter.

Apply (3): $z\le-1$ since $d\ge6$, and $-2z\le\beta\le2z+d-2=z+3$. Hence $z=-1$, $d=6$, $\beta=2$ and $\sigma=7$. If the landing were indirect, $B_0\ge d=6$ would force $a=1$ and $w=p-2$. The waiter from $P$ to the bottom's intermediate peg cannot exchange pegs with $b$, as in the two-disk proof. The landing is therefore direct, contradicting $d\ge9$ in (4). This implication uses the minimal-counterexample hypothesis; establishing the fifth disk unconditionally on each board still requires controlling the smaller child instances.

## Tracking with a per-disk cap

For cap two there is a short direct proof. Until the first selected disk leaves $P$, a representative outside at the end of that prefix has been outside all along. If no selected disk ever leaves, follow a final outsider. Otherwise select an outsider just before the first exit. If it has already used both moves it stays outside permanently; if it has used at most one, follow it until the exit and switch to the disk that just left. The latter has used both an entry and an exit, so it stays. The setup, the one followed move and the switch give at most three marker moves, including when the exit is the last move. Lean's theorem constructs the entire reduced-board path with a tower of any size, paying at most three tower transfers above the actual larger-disk cost. [Theorem two_move_tracking](../../lean/HanoiOutsideIntervals.lean)

For any number of selected disks, suppose they start off $P$, at least one is always outside, and each moves at most three times. **One marker then costs at most five moves**, independently of the total excess $B$. Choose the smallest selected disk $y$ ending outside. If it avoids $P$, simply follow it. Otherwise it visits $P$ in a single interval $I$, with at most one move having both endpoints outside $P$.

If some other selected disk $z$ stays outside throughout $I$, track $y$ except for following $z$ during $I$. The two switches replace the entry and exit moves of $y$. If $z$ moves at most once within $I$, this costs at most $1+3+1=5$. If $z$ moves at least twice within $I$, it has at most one remaining move involving $P$ anywhere. A disk never visiting $P$ can be followed directly. Otherwise its single entry is after $I$. Start by following $z$, switch to $y$ as $y$ exits $P$, and follow $y$ to the end. This costs at most $1+2+1+1=5$.

It remains that every selected disk visits $P$ during $I$. Every disk larger than $y$ must then already be on $P$ throughout $I$, since $y$ blocks both entry and exit. Every smaller disk is off $P$ at the moves of $y$ entering and leaving $P$, and ends on $P$ by the choice of $y$. Each such disk has exactly three moves, one entry and exit within $I$ and a final entry afterwards. It makes no move with both endpoints outside. Its boards on $P$ within $I$ form one interval. These intervals have empty common intersection because some disk is always outside. In particular there are smaller disks, and two of their intervals are disjoint: take the interval with earliest end and the one with latest start. Initially follow the disk with the later interval. When it enters $P$, switch to the one with the earlier interval, which stays outside until $y$ leaves. On that exit switch to $y$ and follow it. This uses at most four moves.

For an arbitrary uniform cap $c$, a simpler estimate is $1+c+c\lceil c/2\rceil$. Follow the smallest selected disk $x$. During each visit of $x$ to $P$, membership of every larger disk on $P$ is fixed. Choose one outside disk and follow it for that entire visit. The initial placement costs one, all switches on entry and exit are charged to the corresponding moves of $x$, and there are at most $\lceil c/2\rceil$ visits, each charging at most $c$ additional moves. These bounds apply on an ordinary legal path with any peg count.

A finite check independently tests the five-move estimate and the average bound on an abstraction that records just movements onto, off and outside $P$. It enumerates all prefixes subject to the cap and the stack rule on $P$, allowing every horizontal move elsewhere. For two disks with cap three the word “smaller across, larger enters, smaller across, larger leaves, smaller enters, larger across” has minimum marker cost five when every change of tracked disk is charged one. Thus an argument using only this abstraction cannot lower five to four. A physical board can permit cheaper jumps. [Reproducible check](../../checks/verify-outside-intervals.cjs)
