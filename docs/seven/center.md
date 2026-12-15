# One-disk clearance at every dyadic slope

[目次 / Index](README.md) · [主稿](frame_stewart_seven_ja.md) · [検証範囲](../seven-proof-review.md) · [English review](../en/seven-proof-review.md) · [原本と検算 / ZIP](../../output/review/frame_stewart_seven_proofs.zip)

This note gives a conditional extension of the weight-four test in [replay-center.md](https://github.com/agolkjaoi/five-peg-frame-stewart/blob/42f5548eb859c59157ea4616e24a90e2f2e935ce/docs/en/replay-center.md). The only essential-path supporting lines it uses are at **strictly smaller slopes**. In particular, on seven pegs this proves the test at weight eight given the repository's weight-four result there. The argument is a mathematical manuscript and has not been checked in Lean.

## Statement

Use a set of $p\ge 2$ pegs, a distinguished peg $h$ and $D$ the remaining pegs. A request word $W$ lists sets of pegs that must be simultaneously clear in their listed order. Observation times are nondecreasing and may coincide. An essential path moves every disk at least once. Define

$$
 A_{p,\lambda}(W)=\max \{\lambda n-|Z|:
 Z\text{ is an essential path on }n\text{ disks satisfying }W\}.
$$

The endpoints are free. The empty path on zero disks is allowed. Write $\rho_D(W)$ for the minimum number of moves by a single disk confined to $D$ satisfying $W$. This disk need not move. Use infinity if no such route exists. Requests mentioning $h$ are simply intersected with $D$ in this test.

Use the slope itself in the intercept $K$. Define $K_1(w)=0$, $K_2(w)=w-1$, $K_d(1)=0$ and, for dyadic $w\ge 2$ and $d\ge 3$,

$$
 K_d(w)=2K_d(w/2)+K_{d-1}(w)+d-1.
$$

The recurrence also holds for $d=2$. Put

$$
 \Delta_d(w)=K_d(w)-K_{d-1}(w)=2K_d(w/2)+d-1
 \qquad (w\ge2).
$$

**Theorem.** Let $\lambda\ge 2$ be a power of two. Assume that for every dyadic $v\le \lambda/2$, on $2\le d\le p$ pegs one has

$$
 \Gamma_d(n)\ge vn-K_d(v)
$$

at every size admitting an essential path. Then

$$
 \rho_D(W)\ge\lambda\quad\Longrightarrow\quad
 A_{p,\lambda}(W)\le \Delta_p(\lambda).
 \tag{1}
$$

If $p\ge3$ and $h$ is absent from all requests, then

$$
 A_{p,\lambda}(W)=\Delta_p(\lambda)
 \quad\Longleftrightarrow\quad \rho_D(W)\ge\lambda.
 \tag{2}
$$

The assumption at $v=1$ just counts disks. In the proof the lines on $d<p$ are only needed through $\lambda/4$.

## A replay that retains all disks visiting the distinguished peg

Let $U$ be an essential path on $d\ge2$ pegs where every disk visits $h$, allowing the initial board as a visit. Let $y$ disks start on $h$. Outsiders can have arbitrary ranks between the residents. For dyadic $\nu\ge 2$, assume the lines at $\nu/2$ on each peg count up to $d$. There is an essential replay on the same number of disks, using a subsequence of the actual moves in their original order, that saves at least

$$
 \nu y-K_d(\nu)-(d-1)
 \tag{3}
$$

moves. In fact we retain the actual directions and disk labels and allow a different initial board. No observation constraints are imposed on the replay.

**Cost of a first departure.** On $d\ge3$ pegs write $H_d(b)$ for true tower distance. The cost before the first departure of the bottom from a tower of $b>0$ disks is at least $(H_d(b)-1)/2$ by reflection. The same-size comparison $H_d(b)\ge4\Gamma_d(b)-2d+1$ follows from [HanoiTowerClip.lean](https://github.com/agolkjaoi/five-peg-frame-stewart/blob/42f5548eb859c59157ea4616e24a90e2f2e935ce/lean/HanoiTowerClip.lean) for $b\ge d-1$. For $1\le b<d-1$, $H_d(b)\ge 2b-1$ and $\Gamma_d(b)=b$ imply the same inequality. Thus the cost is at least

$$
 \nu b-2K_d(\nu/2)-d
 =\nu b-(K_d(\nu)-K_{d-1}(\nu))-1. \tag{4}
$$

The right side is nonpositive at $b=0$ as well. Only the projection to the indicated tower disks is needed for (4).

**Cut construction.** List the residents on $h$ as $d_1<\cdots<d_y$ from smallest to largest. Use the board immediately before the first departure of $d_i$ as time $t_i$. These times increase strictly. A disk is live at such a time when it moves from that slot onwards, including the indexed move. Take $b$ largest such that every disk of rank at most $d_b$ is live at $t_b$. If there is no such index, put $b=0$ and take $t_0$ to be the initial board.

At $t_b$ every outsider of rank above $d_b$ still has to visit $h$. Indeed the stationary $d_b$ barred its entry throughout the past. This includes disks between $d_b$ and $d_{b+1}$. Each larger resident is still waiting on $h$. In the case $b=0$, all disks are live initially by assumption.

If $b=y$, keep the entire suffix from $t_b$. All disks remain active. Otherwise some disk smaller than $d_{b+1}$ has finished at $t_{b+1}$ by the choice of $b$. It is fixed on a peg $I\ne h$, since $d_{b+1}$ is about to depart. Call ranks below $d_{b+1}$ lower and the others upper.

* Keep all lower moves from $t_b$ to the end. All lower disks are live at $t_b$.
* Project the suffix from $t_{b+1}$ to upper disks. It avoids $I$ throughout, starts with exactly $y-b$ residents on $h$ and moves every upper disk. Each upper outsider still has to visit $h$ by the same blocking argument applied to $d_{b+1}$.

Consequently one can replay this upper suffix on $d-1$ pegs and insert the replay among the retained lower moves, at the corresponding slots. The lower disks occupy exactly their actual positions at every retained upper move. They clear both ends of that move. Larger disks cannot obstruct moves of the lower disks. This proves legality with the lower initial positions at $t_b$ and the upper replay's chosen starting positions.

**Induction for (3).** For $d=2$ an essential path has at most one disk, so (3) asks for a nonpositive saving and the original path suffices. For $d\ge3$, the omitted moves before $t_b$ of the first $b$ residents alone give (4). For $b<y$ the upper replay gives at least $\nu(y-b)-K_{d-1}(\nu)-(d-2)$ further moves by induction. For $b=y$ this last number is nonpositive and no upper replay is necessary. The sum is (3). This also covers $y=0$.

## Proof of the theorem

We prove (1) by induction on $\lambda$. For $p=2$ at most one disk can be active in an essential path and the price is at most $\lambda-1$. For $\lambda=2$, every disk moving only once must visit $h$, since otherwise it would witness $\rho_D(W)\le1$. Its edge is incident with $h$. At most one single mover uses any given unordered pair, since the smaller of two would permanently occupy one endpoint and obstruct the other. This gives the desired $p-1$.

Now let $p\ge3$ and $\lambda=2\nu\ge4$. Delete disks with at least $\lambda$ moves, preserving requests and weakly increasing the gain. Write $n$ for the surviving count. We may assume all move fewer than $2\nu$ times. In particular every one visits $h$ somewhere.

**The middle observation.** There is an observation dividing $W$ into a prefix and suffix, each including that observation, such that both have route cost at least $\nu$ on $D$. A request containing $D$ itself suffices. Otherwise a one-disk route is a partition into consecutive blocks, each omitting some peg of $D$, with one move per change of block. Greedily take the longest possible first block, then repeat. This minimizes the count by extending the first block of an optimum and shortening or deleting subsequent blocks as needed. At the first observation of block $\nu+1$, the prefix costs $\nu$ and the suffix costs the total minus $\nu$.

At that board read the two arms outwards, reversing the earlier path along with its requests. Reversal preserves route cost. If every disk is active on both arms, the $\nu$ line twice gives a price at most $2K_p(\nu)\le\Delta_p(2\nu)$.

Otherwise let $f$ be the smallest disk stationary on at least one arm. Call that arm $B$ and the other $A$. Since the requests on $B$ touch every peg of $D$, this stationary disk must lie on $h$. Partition the disks at the middle board into three sets.

* The $r$ disks below $f$ are active on both arms.
* The $y\ge1$ disks at least as large as $f$ on $h$ are stationary on $B$ and active on $A$.
* Each of the $z$ larger disks outside $h$ stays off $h$ throughout $B$ and costs at least $\nu$ moves there. Each must visit $h$ on $A$, since it cannot spend $\nu$ on both arms.

Thus $r+y+z=n$. In particular all $n$ disks move on $A$.

**The second cut.** Apply the cut construction on $A$ with the list $d_1,\ldots,d_y$ consisting only of the indicated $y$ residents, starting with $d_1=f$. Test liveness of **all** ranks through $d_b$, including the $r$ smaller disks. No visit assumption on these $r$ disks is needed. All outsiders larger than $f$ do visit $h$ on $A$, as required for the argument with the higher ranks.

Let $P$ be the length of the prefix of $A$ through and including the first departure of $d_b$, projected to the $r$ small disks and the first $b$ residents. Use an empty prefix for $b=0$. Concatenate the reverse of $B$ on these same disks with this prefix. This is essential on $r+b$ disks. It satisfies the reversed requests of $B$, of route cost at least $\nu$, even after projection. By (1) at the smaller slope, adding the disjoint costs of the $z$ outsiders on $B$ gives

$$
 |B|+P\ge \nu(r+b)-\Delta_p(\nu)+\nu z. \tag{5}
$$

For the other estimate retain the lower moves on $A$ from $t_b$. If $b<y$, apply (3) to the upper suffix on $p-1$ pegs. If $b=y$, take the actual suffix on all disks and use zero for the saving, sufficient since $\nu(y-b)-K_{p-1}(\nu)-(p-2)\le0$. Either way the replay is essential on $n$ disks and hence costs at least $\nu n-K_p(\nu)$. Its letters and the saving on the upper suffix use slots disjoint from those counted by $P$, apart from the possible single departure at $t_b$. Therefore

$$
 |A|-P+1\ge \nu n-K_p(\nu)+\nu(y-b)-K_{p-1}(\nu)-(p-2). \tag{6}
$$

For $b=0$ there is no overlapping slot, and (6) remains valid. Adding (5) and (6), use $\Delta_p(\nu)+K_{p-1}(\nu)=K_p(\nu)$ to obtain

$$
 |A|+|B|\ge2\nu n-2K_p(\nu)-(p-1)=\lambda n-\Delta_p(\lambda).
$$

This proves (1). Neither replay needs to preserve the requests. They were used on the actual path in (5), and only the unrestricted essential line was used to price the replay in (6).

## Attainment and the converse

Suppose $h$ is absent from the requests. With $p=2$ a single move onto $h$ suffices to attain $\lambda-1$. With $p\ge3$, the usual Frame–Stewart construction activating a tower through its first bottom move at a maximizing size has gain $\Delta_p(\lambda)$. Explicitly for $\lambda=2^a$, take $b=\binom{a+p-2}{p-2}$. The split construction through the bottom move costs $(F_p(b)+1)/2$. The FS increment identity gives

$$
 \lambda b-(F_p(b)+1)/2=2K_p(\lambda/2)+p-1.
$$

This is the virtual tower calculation in [general-peg-replay.md, §4](https://github.com/agolkjaoi/five-peg-frame-stewart/blob/42f5548eb859c59157ea4616e24a90e2f2e935ce/docs/en/general-peg-replay.md). Reverse this activation to gather on $h$ before all observations.

If $p\ge3$ and $\rho_D(W)<\lambda$, take a larger disk following a shortest route in $D$, adding a move after the last request if it never moved. The gain increases strictly, by $\lambda-\max(1,\rho_D(W))$. This proves the claimed converse in that range.

In fact any essential path on $D$ realizing $W$ can be inserted after gathering the smaller disks. This always gives $A_{p,\lambda}(W)\ge\Delta_p(\lambda)+A_{p-1,\lambda}(W)$ when $h$ is unmentioned. The opposite inequality for arbitrary such words remains a separate question.

## Exact separation when the outside route costs more than half the slope

In fact, with the same assumptions and $\lambda=2\nu$, we have

$$
 \rho_D(W)\ge \nu+1
 \quad\Longrightarrow\quad
 A_{p,\lambda}(W)
 \le \Delta_p(\lambda)+A_{p-1,\lambda}(W|_D). \tag{7}
$$

Here $W|_D$ takes intersections with $D$. If $h$ is absent from all requests then (7) is equality, by the gathering construction.

To prove (7), project out every disk that never visits $h$. Together these disks form an essential path on $D$ satisfying $W|_D$, so their combined gain is at most the second term on the right. Every remaining disk visits $h$. At $\lambda=2$ the argument counting single movers incident with $h$ bounds the remaining gain by $p-1$ without any condition on the route cost. The case $p=2$ is immediate. Take $p\ge3$ and $\nu\ge2$.

Choose a left observation where the prefix costs at least one and the suffix costs at least $\nu$. Choose a right observation, at or after the left observation, where the prefix costs at least $\nu$ and the suffix costs at least one. The greedy argument above supplies these as the first observations of blocks $2$ and $\nu+1$. One request containing $D$ works for both if the route is infeasible.

At every board from the left observation through the right one, both halves of the path satisfy requests covering $D$. At coincident observations we may reuse the board. Therefore every disk stationary in either half is on $h$. A disk stationary in the past and one stationary in the future cannot coexist. If they are distinct, the smaller permanently blocks the larger in the half in which the larger must move. If they coincide, essentiality fails.

If a disk is stationary in the future at the left observation, use that future as $B$. If a disk is stationary in the past at the right observation, use that past as $B$. In either case its requests cost at least $\nu$. The argument giving (5) and (6) applies. The only use there of the route cost on $A$ beyond covering $D$ was to guarantee a visit to $h$ by each of the $z$ outsiders. That visit now follows from our projection and the fact that $f$ blocks $h$ on $B$.

In every other case some board in the interval has every remaining disk active in both halves. Indeed, if neither endpoint has this property then there is a stationary disk in the past at the left observation and one in the future at the right observation. At adjacent boards such a change without an intermediate board of full activity would require the very same disk to make its first and last move from $h$ to $h$, which is impossible. On two fully active halves the two slope-$\nu$ lines suffice. This proves (7).

## What fails at exactly half the slope

The stronger statement used in the proof of (7), that all disks visiting $h$ together contribute at most $\Delta_p(\lambda)$, can fail at $\rho_D(W)=\nu$. With $p=4$, $h=0$ and $\lambda=4$, use the central board $(1,1,0,0,0,0,0)$ in order from smallest to largest. The two outward arms are listed as triples of disk number, source and destination.

~~~text
A   302 403 110 323 213 103 501 602 512 701
B   112 210
~~~

Take the reverse of $B$ followed by $A$. Request $\{1,3\}$ initially, $\{2,3\}$ at the middle board and $\{1,2\}$ after five moves of $A$. All disks outside $h$ are on pegs $2,1,3$ respectively at these observations. The requests force a single disk on $D$ to follow the same sequence, so $\rho_D(W)=2$. Every disk visits $h$, yet $4\cdot7-12=16>15=\Delta_4(4)$. The disk following $2\to1\to3$ on $D$ earns two units. Thus this example still fits the proposed separation inequality. It shows why retaining only disks that never visited $h$ can leave an unpaid unit.

## An obstruction to a first failure of an essential-path line

Let $\lambda=2\nu\ge4$ be the first dyadic slope with a failure of an essential-path line at any peg count, and $p$ the first failing peg count there. Take any violating essential path $Z$ on $n$ disks, so that $\lambda n-|Z|>K_p(\lambda)$. For **each** peg $h$, let $H_h$ consist of all disks visiting $h$ at any time, including at either endpoint. For each successive board $c_i$ of the path put

$$
 S_i(h)=\{ c_i(d):d\in H_h\}\setminus\{h\}.
$$

Then for every $h$ there must be a sequence of pegs $x_i\in S_i(h)$ changing value at most $\nu$ times. The disk occupying $x_i$ need not stay the same. A single board with all members of $H_h$ on $h$ already rules out a failure.

Indeed the complement of $H_h$ projects to an essential path on $p-1$ pegs and thus contributes at most $K_{p-1}(\lambda)$. Consequently the projection onto $H_h$ contributes strictly more than $\Delta_p(\lambda)$. For that projection take the requests $D\setminus S_i(h)$, one at every original board, allowing repeated observations after projection. The route cost on $D$ is the minimum number of changes in such a sequence, infinite if some $S_i(h)$ is empty. If the cost exceeded $\nu$, the all-visiting part of the proof of (7) would bound this projection's contribution by $\Delta_p(\lambda)$, a contradiction.

For a fixed peg count, taking the first failing slope there works as well provided the required lines on smaller peg counts hold. No replay-price conjecture enters this obstruction.
