# One extra move in a four-peg replay, and two shared disks on six pegs

[日本語](../replay-detour.md) · [Reduction to the split case](two-shared.md) · [Previous estimates](replay-split.md) · [Small checks](../../checks/verify-replay-detour.py)

**Manuscript result.** The six-peg replay inequality holds at every slope for two shared disks, using the [earlier reduction](two-shared.md). In particular a failure of this auxiliary inequality must involve at least three shared disks. The earlier case of at most one has a [Lean proof](replay-residue.md). The new argument and the earlier two-disk reduction need independent review and have not been formalized. This does not settle the six-peg Frame–Stewart conjecture.

The [next manuscript](replay-triple.md) treats three shared disks.

The issue in the remaining case is a loss of exactly one move. Erasing two moves pays for two of the three moves needed to gather two disks. We keep the gathering and prove a **strict** price for the word it creates.

## 1. Definitions and the four moves

Use the [uncapped slope induction](general-replay-finite.md). For an integer $l\ge4$ put $\mu=2^{l-3}$ and $\lambda=2\mu$. Write $K_p(c)$ for the supporting-line constant at **slope** $c$ as in the [general manuscript](general-peg-replay.md). Put

$$
 T_{p,l}=\binom{l+p-3}{p-2},\quad
 A_p(n)=\lambda n-\mu T_{p,l},\quad
 D_p(n)=\lambda n-K_p(\mu)-(p-1).
$$

The score $B(W)$ is $|W|+\max(\mu j-|X|)$ over subsequences $X$ of unordered peg pairs realizable as legal paths moving each of $j$ disks. The starting board, disk assignments and directions may change. A suffix restriction requires $X$ to lie in that suffix, still counting the entire original length.

Fix three pegs $I,J,K$. Consider a legal realization whose first four moves are

| Step | Disk | Edge or directed move |
|---|---|---|
| 1 | $d>a$ | $JK$ in either direction |
| 2 | $a$ | $I\to K$ |
| 3 | $b>a$ | $IJ$ in either direction |
| 4 | $a$ | $K\to I$ |

We allow $b=d$. Call this the detour. On four pegs every disk smaller than $a$ starts on the fourth peg $P$, by the first two moves. The statement concerns this particular realization. No uniqueness of the realization is assumed.

**Strict suffix lemma.** On four pegs suppose all $n$ disks move, and a prefix containing the detour avoids $P$. Then, even forbidding that entire prefix for replay,

$$
 \boxed{B(W)\ge A_4(n)+1.} \tag{1}
$$

For example, the first slope has $A_4(n)=4n-20$. The assertion requires $4n-19$ even if the replay is chosen strictly after the four moves and any further prescribed prefix avoiding $P$.

## 2. Two strict three-peg estimates

Recall the [three-peg free and tower estimates](grosu-replay.md#3-three-pegs). On $k$ active disks they give $A_3(k)=\lambda k-\mu l$ and, for an arm starting with a tower, $D_3(k)=\lambda k-\mu(l-2)-1$. Scores are invariant under word reversal.

### Free estimate

If a three-peg path starts with the detour, its score is at least **$A_3(k)+1$**.

For $k<l$, keeping the whole path works. Otherwise, if $d$ moves later, omit the first letter and use the ordinary free estimate. Assume $d$ never moves again. It is largest or second largest because all larger disks must subsequently move on the other two pegs. Immediately after its move, all smaller disks are on $I$.

There must now be a complete transfer of the smallest $k-2$ disks from $I$ to a different peg before the remaining large disk moves. For $d$ largest, the next largest must leave $I$. For $d$ second largest, the largest disk must use the two pegs other than the one occupied by $d$. In both cases the smallest disk must leave $I$ again after its return at step 4.

If $k=4$ then $l=4,\ \mu=2$. Dropping that smallest disk saves at least three moves while losing two in score. For $k\ge5$, start replay at the first departure of the bottom of the transferring $k-2$. The whole group still moves, since the smaller disks must rejoin that bottom on a new peg. The remaining large disk still moves too.

Before this departure the top $k-3$ disks have transferred as a tower. This costs at least **one more** than $2^{k-3}-1$. A shortest transfer of two or more disks starts by moving the smallest two to the same peg in three moves. This follows by induction at the unique bottom move of a shortest three-peg transfer. Here the first three moves after $d$ return the smallest to $I$ and leave the two split. Including the first letter, the saving is at least $2^{k-3}+1$. Since $2^{k-3}\ge\mu(k-l+1)$, replaying $k-1$ disks gives the claim.

### Tower estimate

Suppose in addition that the **reversed word** contains a tower replay on all $k$ disks. Then the score is at least **$D_3(k)+1$**.

If any letter is omitted in the tower replay, the ordinary estimate already has the extra unit. We may thus use the entire reversed word as a tower path, with a possibly different realization. Keeping the word suffices if $k\le l-2$. Otherwise $k\ge3$. Stop at the first departure of the largest disk from the tower. Any discarded tail gives the extra unit, so assume this is the final move.

Read the word in the original detour direction again. It starts with the largest moving on $JK$, followed by a full transfer of $k-1$ disks from $I$. The first three edges of that transfer are $IK,IJ,IK$. These force moves of the smallest, second smallest, smallest in that order, with the first disk returning to $I$. Thus the length of the whole word is at least $2^{k-1}+1$.

Put $h=2^{k-2}$. In the direction **from the tower**, ordinary clipping starts with the first departure of disk $k-1$ (numbering from 1). It omits at least $h-1$ letters and keeps all $k$ disks active. Saving $h$ suffices since $h\ge\mu(k-l+2)$. Consider the only remaining case, exactly $h-1$ omitted letters.

Encode each edge by the third peg it avoids. A shortest transfer of $r$ disks from $X$ to $Y$, with $X$ prepended and $Y$ appended as symbols, follows a periodic three-letter cycle. This follows from the ordinary recursive transfer by induction. Conversely any cyclic block of length $2^{k-2}+1$ in either orientation plays on $k$ disks. With its endpoints $X,Y$ and third peg $Z$, start $k-1$ disks on $X$, move the largest from $Y$ to $Z$, transfer the smallest $k-2$ from $X$ to $Y$, then move the remaining disk from $X$ to $Z$. Permuting peg names gives all six cycles.

In the detour direction the last $h-1$ letters are a shortest transfer. The immediately preceding move of disk $k-1$ avoids the source of that transfer, so these $h$ letters follow a cycle. For $k\ge4$ this preceding move occurs strictly after the first three letters, since it must first clear at least two disks. The first three symbols are all distinct. Choose the missing predecessor from them to make a cyclic subsequence of length $h+1$. For $k=3$ just take the first three symbols. Its saving is at least $(2h+1)-(h+1)=h$, as needed.

## 3. Descent on the slope

We prove (1) together with a strict length bound for every four-peg essential path beginning with the detour,

$$
 |W|\ge c n-K_4(c)+1,\qquad c=2,4,8,\ldots . \tag{2}
$$

For $c=2$ the ordinary bound counts at most six one-move disks. A third move of $a$ gives strictness immediately. Otherwise $a$ stays on $I$ after step 4. No one-move disk can traverse $IK$. Smaller disks started on $P$, larger ones cannot touch $I$ later, and the prefix has no such one-move disk. Thus the ordinary count gains at least one.

Assume (2) at $c=\mu$. Apply the [suffix cut](general-peg-replay.md#2-a-free-arm-with-an-entire-prefix-forbidden) to the **given path**, with the boundary after the forbidden prefix. To make explicit why the initial detour is preserved, number the moves from 1 and let the boundary be after move $e$.

* Maximize $r$ such that each of disks 1 through $r$ moves on both sides of some cut after at least $e$ moves. The common interval of cut positions is $[u,v)$, where $u$ is the maximum of $e$ and their first move indices, and $v$ is the minimum of their last move indices (use $|W|+1$ for an empty group).
* If $r=n$, cut at $u$. If disk $r+1$ finishes by $u$, cut at $u$. The high left moves avoid $P$ when $u=e$, or the source of the first departure at $u$ otherwise. The high right moves avoid the now fixed peg of disk $r+1$, which is different since that disk moved on the left. If disk $r+1$ starts after $v$, cut just before $v$ and use the reversed argument.
* Otherwise disk $r+1$ has a single move strictly between $u,v$, by maximality (move $v$ itself belongs to a smaller disk if it exists). Use that move as a center, counted in both outward arms. Above it the two projections avoid its two distinct endpoints.

Let $\epsilon$ indicate a center and $R=r+\epsilon$. Project the two outward arms to disks larger than the first $R$, obtaining three-peg words $U,V$ on $m=n-R$ disks in union, with a common board. The ordinary four-peg pair estimate gives

$$
 B(U)+B(V)\ge\lambda m-K_3(\lambda)-2.
$$

If there is a shared high disk, the two free estimates give an extra unit because $K_3(\lambda)=\lambda(l-1)-1$. In the disjoint case the [four-peg proof](../../lean/HanoiReplayFour.lean) gives the free estimate on one arm and the tower estimate on the other. Indeed whichever arm contains the first smaller exclusive blocker on a common peg restricts larger disks on the other to just two pegs. The latter arm starts as a tower or admits the corresponding tower replay by reversing the single exceptional arrival. If there is no common-peg resident either private tower works.

Choose witnessing high replays, reinsert the actual low moves on both arms, and include the center when present. The [reinsertion argument](../../lean/HanoiReplaySupport.lean) gives essential paths $X,Y$ on $i,j$ disks with

$$
 \mu(i+j)-|X|-|Y|+|W|+\epsilon
 \ \ge\ \lambda n-K_3(\lambda)-2.
$$

Here $Y$ lies entirely in the allowed suffix. Applying the ordinary bound $|X|\ge\mu i-K_4(\mu)$ and using $\mu T_{4,l}=K_4(\mu)+K_3(\lambda)+3$ gives (1) if $\epsilon=0$ or if either inequality gains a unit. It remains to consider a center.

**If $a$ is high**, the entire detour survives in the high left word, read backwards from its outer end towards the center. Both other indicated disks are larger. Section 2 gives an extra unit whichever of the two estimates the left arm needs. In the tower case the direction from the center is the reversed word of Section 2.

**If $a$ is low**, read $X$ from its outer end towards the center. Both moves of $a$ survive. Every retained one of steps 1 and 3 still moves a disk larger than $a$, whether low or newly replayed. If both survive, apply (2) at $\mu$ directly to $X$. Otherwise shorten $X$ as an essential path, allowing its starting board to change.

* If step 1 is absent, let $a$ start on $K$ and omit its first move. The remaining move on $IJ$, if present, is legal since $a$ is on $K$.
* If step 1 survives but step 3 is absent, start $a$ on $K$, move it to $I$ and then perform the retained move on $JK$. All smaller disks are on $P$ during these moves. This order ends in the same board.

Both shortenings save one move and keep every disk active. They are used only to bound the length of $X$. They need not be subsequences. This proves (1). Finally $\mu j-|Y|\le K_4(\mu)$ and $K_4(\lambda)=K_4(\mu)+\mu T_{4,l}$ give (2) at $\lambda$. This closes the induction.

### The base bound in Lean

A stronger base case on **any** $p$ pegs is [formalized here](../../lean/HanoiReplayDetour.lean). Let $r_d$ count moves of disk $d$ to a peg it has already visited, including its starting peg in the visit history. Thus $r_d$ is the length of its itinerary minus the number of distinct pegs in it. For every essential path,

$$
 2n+\sum_d r_d \ \le\ |W|+\binom p2.
$$

Give a disk a pair if it is the largest user of some pair it traverses. Distinct disks receive distinct pairs. A disk with a pair visits at least two pegs. A disk without a pair visits at least three, since it must leave both endpoints of its first move clear at a larger traversal. After subtracting returns, the respective costs are at least one and two. This proves the displayed inequality. The initial $I,K,I$ in the itinerary of $a$ implies $r_a\ge1$.

In Lean the peg count for `return_bound` is $p+1$. `four_base` gives (2) at slope two. The remaining descent and the six-peg application are manuscript arguments.

~~~sh
lake build HanoiClearPairs
lake env lean checks/CheckReplayDetour.lean
lake env lean --run checks/ReplayFiveKernel.lean general
~~~

## 4. Applying the strict estimate on six pegs

Take arms $L,R$ from a common board on six pegs covering $m=x+y+2$ disks. There are $x,y$ disks exclusive to the respective arms and two shared disks. The left arm avoids $P$, the right avoids $Q$, leaving four common pegs. We need

$$
 B(L)+B(R)\ge \lambda m-K_5(\lambda)-4
               = A_5(x+2)+D_5(y).
$$

Use the [two-shared-disk reduction](two-shared.md). Order the common pegs by the smallest exclusive disk $f_i$ on each. The remaining owners of 1, 2 and 3 are left, right and left. The two shared disks $a,b$ satisfy $f_1<a<b<f_2$, with $a$ on 2 and $b$ on $J\in\{3,4\}$. Write $K$ for the other of 3 and 4. We handle this configuration even without assuming single left moves.

### Exposing the four-peg arm

Use [tower removal, Section 5](general-peg-replay.md#5-removing-a-tower-on-one-arm) with the ordinary low group of $s$ right-active disks smaller than $f_1$. They start on $P$. All higher right moves avoid 1 because $f_1$ stays there. Take the largest $k\le s$ such that the smallest $k$ still move from the first departure of disk $k$ onwards, using $k=0$ and the beginning when $s=0$. Replay this group from that departure. Its contribution is at least

$$
 \mu k+E_5(k)\ge D_5(y)-D_4(y-k),\qquad
 E_5(k)=(F_5(k)-1)/2\quad(k>0),\quad E_5(0)=0.
$$

Indeed it clears the first $k-1$ disks from the two endpoints before that departure. Use the five-peg line at $\mu/2$ and $K_5(\mu)=2K_5(\mu/2)+K_4(\mu)+4$.

If $k<s$, some smaller disk stays on a peg other than $P$ from the departure of disk $k+1$ on. If that peg differs from 1, Case B of the cited reduction already suffices. In brief, the earlier upper moves avoid $P,1$ and can be transferred in reverse as a preparation on the left, paid for by their unused letters. Each right-exclusive disk transferred adds $\lambda$ to the left estimate and drops out of the right-exclusive count. The right problem is now on four pegs, with high moves still avoiding 1. Its next tower removal uses at most two common preparation pegs, where one shared disk pays the entire requirement $\lambda-1$ and disjoint arms use a single virtual move. A further Case B reduces to the three-peg tower estimate. No erasure of the two shared disks on the left is made in this branch.

Otherwise the remaining right path uses only $P,2,3,4$. For $k=s$ forbid its portion before the lower replay start. For $k<s$ forbid the portion before disk $k+1$ departs. Either forbidden portion avoids $P$, and the remaining right path moves $y-k+2$ disks. Upper replay letters after this boundary can be combined with the actual lower replay because the small disks clear their endpoints at those times.

### The two preparations

On the left erase both shared disks, gaining at least two unused letters. Plant the ordinary tower of height $l-1$ on peg 2 just below $f_2$ in rank. The stationary $f_2$ protected its peg. All retained residents on 2 through 4 are larger than the tower. Moving it backwards through the bottom departure on those three pegs costs $\lambda$. Thus the [five-peg suffix estimate](general-replay-finite.md) gives

$$
 B(L)\ge A_5(x)+\lambda(l-1)-\lambda+2.
$$

On the four-peg right path add a single stationary disk $d$ on peg 3 just below $f_3$ in rank. Every original right move touching 3 is smaller than $d$ by the stationary $f_3$. In backwards preparation on pegs 2 through 4 perform

$$
 a:2\to K,\qquad b:J\to2,\qquad a:K\to2,\qquad d:3\to4.
$$

These are legal because $a,b$ are the smallest retained residents on these pegs and residents on 4 other than these exceed $d$. Reverse the four moves to form the prefix. This is exactly the detour of Section 1 with $I=2$. Include the old forbidden portion too. Together they avoid $P$. By (1), the upper contribution after deducting the four preparation letters is at least

$$
 A_4(y-k+2)+\lambda-4+\mathbf{1}.
$$

The two gains over $A_5(x)$ and $A_4(y-k+2)$ sum to

$$
 [\lambda(l-1)-\lambda+2]+[\lambda-4+1]
 =\lambda(l-1)-1=K_3(\lambda).
$$

Since $D_4(n)=A_4(n)+K_3(\lambda)$, adding the lower contribution gives $A_5(x+2)+D_5(y)$, exactly the required price. The extra unit removes the need for test S in the [first-price argument](six-price-zero.md). The other overlap cases at that index still use external searches.

## 5. Checks and scope

~~~sh
python -S checks/verify-replay-detour.py
python -S checks/verify-two-shared.py
python -S checks/verify-general-replay.py
~~~

The first script checks the constants through level 80, the two shortening rules for 5,214 small prefixes, and the six cyclic replays at each size from 3 through 15. Among 3,336 small tower completions with at most three extra moves it tests the cyclic shortcut in all 979 tight clips. A separate breadth-first search over boards and moved-disk sets gives the minimum essential lengths with the specified detour for 2 through 9 disks.

| Disks | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Minimum with detour | 4 | 4 | 5 | 6 | 7 | 9 | 11 | 13 |

The tests exercise pieces of the proof. The argument for all sizes is the slope induction and reduction above. Three or more shared disks can cost more than one extra move to gather. This lemma alone does not recover that larger loss.
