# The boundary at half the slope

[目次 / Index](README.md) · [主稿](frame_stewart_seven_ja.md) · [検証範囲](../seven-proof-review.md) · [English review](../en/seven-proof-review.md) · [原本と検算 / ZIP](../../output/review/frame_stewart_seven_proofs.zip)

This is a companion to [`center.md`](center.md) and uses its notation. The results below are mathematical arguments, with no claim of a Lean verification.

Let $p=d+1\ge3$, let $h$ be absent from the requests $W$, and let $D$ be the other $d$ pegs. Use $\lambda=2\nu\ge4$, with $\nu$ a power of two. Assume the essential-path supporting lines at dyadic slopes through $\nu$ on at most $p$ pegs. We consider the separation upper bound

$$
 \lambda n-|Z|\le \Delta_p(\lambda)+A_{d,\lambda}(W)
 \tag{I}
$$

for an essential path $Z$ realizing $W$. Attainment of the corresponding bound on $A_{p,\lambda}$ is by the gathering construction in [`center.md`](center.md). Throughout this note assume

$$
 \rho_D(W)=\nu.
$$

**Result.** Inequality (I) holds for every such $Z$ in which all disks visit $h$. It also holds when the disks never visiting $h$ have arbitrary interleaved ranks, provided they all use the minimum $\nu-1$ moves in the long arm selected below. There is no restriction on their moves on the short arm. A quantitative extension allows some longer paths on the long arm.

## 1. Choice of the two arms

Delete any disk moving at least $\lambda$ times, which can only increase the gain. Let $H$ be the remaining disks visiting $h$ at some time, and $N$ those never visiting it. Visits include both endpoints. The projection onto $N$ gives an essential path on $D$ satisfying $W$. Thus there is nothing to prove if the gain on $H$ is at most $\Delta_p(\lambda)$.

Otherwise, scan $W$ greedily from the left, partitioning it into longest consecutive blocks each missing some peg of $D$. There are $\nu+1$ blocks. Let $L$ be the first observation of block 2. Let $R$ be obtained the same way from the right. Then $L\le R$ in chronological order. Indeed, if $R<L$, the prefix strictly before $L$ and the suffix strictly after $R$ would partition the word into at most two blocks after removing overlap, giving route cost at most one. At $L$ the suffix has cost $\nu-1$, and at $R$ the prefix has cost $\nu-1$, by the greedy rule. Both halves include their cut observation.

On the projection to $H$, at every board from $L$ through $R$ each arm covers $D$ by its requests. Any stationary disk is therefore on $h$. As in (7) of [`center.md`](center.md), either there is a disk stationary in the future at $L$, or one stationary in the past at $R$, or some board has all disks active in both halves. The last case contradicts the excessive gain on $H$ by the slope-$\nu$ line twice. Choose the first or second option. Call the stationary arm $B$ and the other arm $A$, reading both outwards from the chosen observation. Thus $\rho_D(W_B)=\nu-1$. The word $W_A$ has a peg $F$ missed at all observations **strictly after** its initial observation. At the initial observation $F$ is requested since $W_A$ covers $D$. This applies separately to the reversed choice of orientation.

## 2. The possible excess comes from a single projected family

Write $g(H)=2\nu|H|-|Z_H|$. There is a subset $M\subset H$ whose projection on $B$ stays on $D$, each disk making exactly $\nu-1$ moves there, with

$$
 g(H)\le\Delta_p(2\nu)+|M|. \tag{8}
$$

For the proof use the cut in [`center.md`](center.md) on $H$. Let $f$ be the smallest stationary disk at the chosen observation. The $r$ smaller disks are active on both arms. The $y$ residents on $h$ of rank at least $f$ are stationary on $B$. The $z$ outsiders larger than $f$ stay off $h$ on $B$ and visit $h$ on $A$. With the same $b$ and $P$, (6) in that note applies unchanged because all $H$ visit $h$.

In the essential path on $r+b$ disks formed by the reverse of $B$ and the projected prefix of $A$ of length $P$, remove those disks not visiting $h$ in this shorter path. They belong to the $r$ smaller disks and are active on $B$. The remaining disks contribute at most $\Delta_p(\nu)$ at slope $\nu$. For $\nu=2$ this follows by counting their single movers incident to $h$. For $\nu\ge4$ use the all-visiting assertion proved in (7) of [`center.md`](center.md), since the reversed requests from $B$ cost $\nu-1>\nu/2$. This is the reason that the smaller-slope argument applies at the present boundary.

Each removed disk and each of the $z$ outsiders spends at least $\nu-1$ moves on $B$, since it stays in $D$ there. Let $M$ consist of those in these two groups spending exactly $\nu-1$ on $B$. The remaining disks of the groups pay at least $\nu$ each. Ignoring any additional prefix moves of the removed disks gives

$$
 |B_H|+P\ge \nu(r+b+z)-\Delta_p(\nu)-|M|.
$$

Adding (6) proves (8). All members of $M$ keep their original ranks and trajectories on $B$ up to this point. In particular they can be projected jointly with any subset of $N$.

## 3. Arbitrary rank assignments for shortest routes

Consider a family of disks confined to $D$ on $B$, each using exactly $\nu-1$ moves and jointly satisfying $W_B$. At the starting board **any new assignment of their ranks with the same stack sizes is possible**, while retaining the same total number of moves, requests and final stack sizes.

Indeed, divide $W_B$ into $\nu-1$ intervals covering $D$ by the greedy rule. Each interval ends at the first observation of the next greedy block, which also starts the next interval. Extend the last interval through all remaining requests. Each disk must move in every interval and therefore moves exactly once per interval. There are no moves outside these intervals in the projection. The initial cut observation is the start of the first interval.

In each interval record just the directed edges $x\to y$ of the moves. No two single movers use an unordered pair twice. If $s_x$ is the first request of $x$ in the interval and $t_y$ the last request of $y$, then

$$
 t_y<s_x.
$$

Schedule all arrivals at $y$ just after observation $t_y$, keeping different targets as separate batches even if they share the same time. At the start of this batch every disk originally on $y$ has left it, since every departure from $y$ is scheduled before $s_y\le t_y$. Each required source is still in its departure phase and has a disk remaining. Within the batch take the current top disk of each source in **decreasing** rank, largest first. The sources are distinct. These moves form a legal stack on the empty target. No source has any remaining original disk when its first request occurs, and no arrivals have yet occurred there at its last request. Thus all requests are met. The ending stack sizes are the recorded indegrees. Repeating this construction works precisely because the next interval accepts any rank assignment at those sizes.

## 4. Rebuilding the short arm

Let $N_0\subseteq N$ consist of the disks using exactly $\nu-1$ moves on $B$. Apply Section 3 to $M\cup N_0$. At the cut let $k_x$ be its number of disks on peg $x$. Put $m=|M|$ and $u=|N_0|$. Order the pegs by decreasing first request in the first interval of $B$, placing $F$ last among pegs tied for the earliest time. If $x$ is in position $i$ starting from one, all its first-interval targets lie strictly later in this ordering, so $k_x\le d-i$.

For each $x$, let $a_x$ count the members of $N_0$ starting there that make just one move on $A$. With $k_x>0$ put $b_x=\max(1,a_x)$ and otherwise $b_x=0$. Choose $b_x$ distinct permissible direct targets on $A$, including $F$. This is possible since the actual $a_x$ direct edges have distinct targets with last request strictly before the first request of $x$, and $F$ is always a permissible direct target from an occupied source. No new source is needed.

Allocate the ranks in consecutive groups, all disks on an earlier peg smaller than all disks on a later peg. By Section 3 the $B$ arm still works. On $A$, immediately after the initial observation do the following for each occupied source in reverse peg order.

* Move its smallest $k_x-b_x+1$ disks as a tower to $F$. A group of size $j$ needs $j-1$ temporary pegs and costs $2j-1$ moves. Use only pegs later than $x$ for the temporary disks and $F$ for the destination. The inequality $j\le d-i$ provides enough pegs. All disks on them are larger.
* Leave $b_x-1$ disks at $x$ for its other direct targets.

After the tower transfers, make all the remaining direct moves in target batches exactly as in Section 3, using the times for the whole arm $A$. If a batch is due immediately after the cut, perform it after the transfers and before the next observation. The peg $F$ is unused thereafter and never requested again. The remaining moves are legal for the same source and target reasons as before. The cost on $A$ at source $x$ is $2k_x-b_x$. Reading one arm in reverse and then the other proves

$$
 A_{d,2\nu}(W)\ge (\nu-1)(m+u)+\sum_x b_x. \tag{9}
$$

In particular $g(N_0)\le(\nu-1)u+\sum_x a_x$, since each disk without a single move on $A$ makes at least two there. Combining (8) and (9) proves (I) whenever

$$
 \boxed{g(N\setminus N_0)\le(\nu-2)m+\sum_x(b_x-a_x).} \tag{10}
$$

This includes $N=\varnothing$ and $N=N_0$ at every dyadic slope. It suffices also to replace the left side of (10) by $(\nu-1)|N\setminus N_0|$, since each such disk makes at least $\nu$ moves on $B$ and one on $A$.

The unresolved case concerns never-visiting disks that exceed the one-disk minimum on the long arm. The proof charges the actual excess of the visiting family to $M$ and rebuilds the projection from the shortest routes. It does not claim arbitrary reassignment of ranks for the longer routes.

## 5. A rank test for the longer routes

The following strengthens (10) by using when a disk moves on $A$. Work with the particular replay used to prove (6) on $H$, including the recursive cuts inside the mixed replay lemma. There are starting times $\theta_i$ on $A$, nondecreasing with the rank $i$ in $H$, such that each disk keeps exactly its actual moves from $\theta_i$ to the end. To see this, at the first cut every lower disk starts at $t_b$. All upper disks start no earlier than $t_{b+1}$. Apply the same reasoning to the upper suffix. With two pegs take the entire remaining suffix. Times in a projected suffix lift to cuts in the original schedule by choosing the corresponding original moves in order.

Assign each $i\in N$ the largest start time among strictly smaller members of $H$, or the initial time if there is no such member. The resulting start times on the full rank list are still nondecreasing. Call a disk of $N$ live if it has an $A$ move from this time onward. Let $L$ consist of these live disks in $N$. Let $P_i$ count its $A$ moves strictly before $\theta_i$, and $B_i$ all its $B$ moves.

The same replay on $H$ can retain these tails for all $i\in L$ simultaneously. In the resulting play each disk starts at its actual position at its own cut. At any retained move, all smaller retained disks have started and are at their real positions. Larger ranks cannot obstruct this move. Thus the unrestricted supporting line in (6) now gives $\nu$ extra units for each member of $L$, and its $P_i$ unused letters also count. In (5) we still use only $H$. Consequently

$$
 g(H\cup L)\le \Delta_p(2\nu)+m+
 \sum_{i\in L}(\nu-B_i-P_i). \tag{11}
$$

Moreover, in choosing $M$ for (8) and (11) one may require **no $A$ move before the replay start** on every member of $M$. For a low disk removed in Section 2 such a move already pays the missing unit in the prefix of (5). For a high outsider the only discarded moves used in the lower bound on replay savings are those of the residents waiting on $h$ at each successive cut. A high outsider is still outside $h$ whenever passed to the next stage, because the next resident has barred entry. Its discarded moves are therefore additional to those savings, and one such move pays the missing unit in (6). These deductions are made independently for each disk.

For the short routes $N_0$, count $a'_x$ as in Section 4 but only among $N_0\setminus L$. Use $b'_x=\max(1,a'_x)$ when $k_x>0$ and $b'_x=0$ otherwise. As before $k_x$ counts all $M\cup N_0$. Define

$$
 S=\sum_{i\in L}\big((B_i-\nu)_++P_i\big),\qquad
 T=N\setminus(N_0\cup L).
$$

By (11), the contribution from $H\cup L$ is at most $\Delta_p(2\nu)+m+|N_0\cap L|-S$. Add the elementary estimate on $N_0\setminus L$ and use (9) with $b'_x$ in place of $b_x$. This proves (I) whenever

$$
 \boxed{g(T)\le (\nu-2)(m+|N_0\cap L|)+\sum_x(b'_x-a'_x)+S.} \tag{12}
$$

In particular a failure requires a disk that never visits $h$, makes at least $\nu$ moves on $B$ and has finished all its $A$ moves before its assigned time. For $b>0$ at the first cut, every such disk larger than $d_b$ is in the scope of this test. For a disk smaller than $d_b$, its assigned time need not be zero, since a still smaller member of $H$ may already have start time $t_b$. The condition is a time condition and does not on its own force a rank larger than $d_b$.
