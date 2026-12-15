# Changing the replay weight and restarting the tower

[日本語](../replay-frontier.md) · [Two cuts](replay-packets.md) · [Lean](../../lean/HanoiReplayFrontier.lean) · [Audit](../../checks/CheckReplayFrontier.lean) · [Checker](../../checks/verify-replay-frontier.py)

**Scope.** This is a manuscript reduction of the auxiliary six-peg price $Q_6(l)$. Lean proves the change of weight on actual words and two accounting lemmas. The [cuts and transfers](replay-switch.md) have since been formalized. The argument still uses the [four-peg asymmetric estimate](replay-corner.md#6-consequence-for-the-six-peg-reduction) on paper. [A later manuscript](six-replay-covers.md) treats arbitrary outside sets at every level from 12.

Two restrictions on a possible failure follow.

* Fewer than $7l-5$ small shares are still live at the **first cut** $t$.
* For the low group $G$ defined in §3, if $l\ge14$ **at least two members of $G$ must be off the right private peg at every board through $v\ge t$**. Even at smaller levels a board with zero outside suffices to prove the price. At level 518 and above the necessary minimum rises to **14**. The thresholds concern replay weights, not numbers of disks.

## 1. A replay can itself be replayed

Let $B_\mu(W)=|W|+\max_X(\mu j-|X|)$, over essential plays on $j$ disks of subsequences $X$ of the pair word $W$, including the empty choice. Suppose every play on $n$ disks on the peg set in use satisfies $B_\mu(W)\ge 2\mu n-A$. For any word on those pegs,
$$
 B_\mu(W)\ge B_{2\mu}(W)-A. \tag{1}
$$
Take a maximizing $X$ at weight $2\mu$. Apply the free bound to $X$ itself. A subsequence of $X$ is a subsequence of $W$, so $B_\mu(W)\ge |W|-|X|+B_\mu(X)$. This also works if the original choice is confined to an allowed suffix.

Put $T_{q,l}=\binom{l+q-3}{q-2}$ and $\mu=2^{l-3},\ \lambda=2\mu$. The free bounds at consecutive levels give, for a play on $n$ disks on $q$ pegs,
$$
 B_\mu(W)\ge 4\mu n-2\mu T_{q,l+1}-\mu T_{q,l}. \tag{2}
$$
The Lean theorem **higher_line** takes the prices through the next index. The four- and five-peg specializations are unconditional. Iterating (1) adds the free constants of the intervening levels.

## 2. The first cut

Use [the two-cut notation](replay-packets.md#2-choosing-the-cuts). The first common exclusive disk $f$ is left-owned on $I$. The right-active disks smaller than $f$ consist of the ordinary tower $u_1<\dots<u_s$ on the private peg $P$ and shares $S$ on the four common pegs. Move $v$ follows board $v$. Liveness at $v$ includes that move.

The first ordinary departure finding a finished smaller disk is that of $u_{k+1}$ at $\tau$. If none exists take $k=s$ and $\tau=t$. Here $t$ is the first departure of $u_k$, or zero for $k=0$. Put $c=u_{k+1}$ when $k<s$, and $c=f$ otherwise. Let $R$ be the $r$ shares below $c$ live at $t$. Of the other shares in $S$, those live at $\tau$ form $X$ and the rest form $F$. Let $b_*$ count the members of $F$ still live at $t$.

Set $T=\binom{l+1}2,\ K=2\mu(l-1)-1,\ C_4=\mu T-K$, and
$$
 e(k)=(F_5(k)-1)/2\ (k>0),\quad e(0)=0,\qquad
 \sigma=C_5-C_4-\mu k+e(k)\ge0.
$$
Let $y$ count the right exclusives, and $w$ those above $f$ finished before $\tau$. Their prefix costs at least $2\mu w-K$ on three pegs. On the suffix at $\tau$ omit the first $k$ ordinary disks and $R$. Let the resulting four-peg word $V$ have $n=y-k-w+\nu$ active disks. Thus $\nu\ge |X|$ includes any other shares active there. The free left estimate suffices if the right score reaches $2\mu y-C_5$.

First keep the actual moves from $t$, omitting just the slots above $f$ before $\tau$. A disk above $f$ still moving at $\tau$ is initialized at its position at $\tau$. Until then every retained move is smaller, so the change is legal. At $\tau$ the boards agree on all retained ranks. The active count is $k+r+b_*+n$. Also count the ordinary prefix before $t$ and the disjoint high prefix before $\tau$. Failure requires
$$
 \mu(T+r+2\nu+b_*)+\sigma < \mu n+2K. \tag{3}
$$
Next keep the same low group of $k+r$ from $t$ but use (2) on $V$, dropping the $F$ letters. All replayed upper slots start at $\tau$ and fit above the low group. Failure requires
$$
 2\mu n+\mu(r+2\nu)+\sigma <2\mu(T+l+1)+2K. \tag{4}
$$
Twice (3) plus (4) gives
$$
 \boxed{2b_*+3r+6\nu+10<14l.} \tag{5}
$$
This puts $b_*+r+|X|<7l-5$. All other members of $S$ finish before $t$ on the four common pegs. The earlier result $|S|=\binom l2-O(l\log l)$ therefore applies to the number finished before $t$ as well. Also (3)–(4) put $n$ within $O(l)$ of $T$, without a move cap.

## 3. Choosing the low group

Use only right-active disks for the following selection.

1. If a disk below $c$ is finished before $t$, let $a$ be the smallest such disk. Take all disks smaller than $a$ for $G$, put $v=d=t$ and let $B$ be the peg of $a$. This disk is a share larger than $u_k$ when $k>0$ and could not touch $P$ before $t$.
2. Otherwise take all disks smaller than $c$ for $G$. For $k=s$ use $v=d=t,\ B=I$. For $k<s$ put $d=\tau$ and let $v$ be the earliest last move index among members of $G$. Take $B$ to be its destination. Then $t\le v<\tau$ and $B\ne P$ since $u_{k+1}$ must leave.

Thus $G$ consists of $k$ ordinary disks and $g\le r$ shares. All are live at $v$. All upper moves, meaning right moves outside $G$, avoid $P$ before $d$ and $B$ from $v$ onwards. In the last case move $v$ itself is low. For any $\alpha\le v$, **each member of $G$ on $P$ at $\alpha$ departs by move $d$ inclusive**. For $d=\tau>v$ this follows from the departure at $\tau$. For $d=t$ the residents in question can only be at most $u_k$ in size and its departure suffices. If $d=t=0$ and $k=0$ there are none.

Put $h=\min_{0\le i\le v}|\{a\in G:a\text{ is off }P\text{ at }i\}|$. Our criterion for the pair is
$$
 \boxed{ h=0\quad\text{or}\quad
 [h=1\ \text{and}\ 4\max(0,k+g-2)+3\le\mu]
 \quad\Longrightarrow\quad Q_6(l). } \tag{6}
$$

## 4. What one marker costs

On $q$ pegs take a tower of $b$ disks on $P$ ending with $P$ and one more peg clear in $N$ moves. Follow the largest disk currently off $P$. Count one event whenever its identity changes, including appearance and disappearance, or when it moves while remaining the largest outside. For any lower bound $E$ on the indicated evacuation the event count satisfies
$$
 J\le N-E+(q-1)b. \tag{7}
$$

**Proof.** For disk $i=1,\dots,b$ take the last board $a_i$ with disks $i,\ldots,b$ all on $P$, and put $a_{b+1}=N$. At $a_i$ disk $i$ must depart, and the times strictly increase. Before $a_i$ discard every move of $i$. On $[a_i,a_{i+1})$ erase loops of its single-disk walk, including loops returning to $P$. Keep all its moves thereafter. The final board is unchanged. At every retained move each smaller disk is already past its own loop erasure interval, hence in its actual position. This proves legality even when larger disks made temporary excursions.

A counted event by $i$ cannot occur from $a_{i+1}$ on for $i<b$. The departure there belongs to $i+1$ and some larger disk remains outside thereafter. Among retained letters only the simple walk of $i$ can contribute, at most $q-1$ times. There were at most $N-E$ discarded letters. This proves (7), including $b=0$.

## 5. An evacuation in either time direction

Let $\alpha$ realize the minimum $h$, and put $m=k+g-h$. Exactly $m$ members of $G$ are on $P$ there. Let $L$ count all $G$ moves before $v$.

**Lemma.** There is a subinterval of $[0,v)$ and a projection onto $b=\max(0,m-1)$ disks giving a tower evacuation from $P$ on five pegs, possibly read backwards. In particular $D=L-e(m)\ge0$.

* If $m=0$ take the empty interval.
* If $\alpha\le t$ and $m>0$, the bottom of these $m$ is $u_k$. Indeed the unstarted $u_k$ prevents anything larger from touching $P$. When $k=0$ this case is empty. Read forwards from $\alpha$ to just before the move at $t$, omitting the bottom.
* If $\alpha>t$, there is a board between $t$ and $\alpha$ at which no member of $G$ is on $P$. For $k>0$ this is the board just **after** the departure of $u_k$. Larger shares could not have entered $P$ before that departure, and all smaller members had to be clear. For $k=0$ use board zero. Hence, going backwards from $\alpha$, the largest of the $m$ must depart. Stop immediately before this reverse departure and project onto the other $m-1$.

The second empty peg is supplied by the actual departure in the chosen direction. In the reverse case the original destination of $u_k$ need not be empty of larger shares.

## 6. Counting changes at several ranks

Suppose $h\ge1$. Let $d_0=\max(h,2h-4)$. In this section $d_0$ is a count, distinct from the time $d$ in §3. On all boards through $v$ list the members of $G$ outside $P$. Give the $b$ evacuation disks priority in decreasing size, followed by the other disks in any fixed order. Mark the first $d_0$ of this list, or all if fewer. A move involving a marked disk at either endpoint is an event. Set
$$
 C(b,d_0)=5\sum_{u=1}^{d_0}4^{u-1}\binom bu ,
 \qquad C(b,1)=4b\ \text{by the sharper (7)} .
$$
Here the second convention overrides the first for one marker. **The total number of events is at most $D+C(b,d_0)$.**

Only the evacuation letters need proof since all other low moves are in $D$. Work in its chosen orientation. For each rank $i=1,\ldots,b$, erase loops from the projected walk of the **entire set $i,\ldots,b$**. Perform these passes in increasing order of $i$. If two projected boards coincide, delete the intervening moves of these ranks and leave smaller moves alone. Smaller disks can move irrespective of the larger ones, and every retained upper move still sees the correct positions of the smaller disks. The endpoint is unchanged.

Before each surviving move of $i$, its projected board on $i,\ldots,b$ equals the original one. Earlier passes deleted whole excursions involving these ranks and returned to the same projected board. In the pass at $i$, the remaining projected walk is simple. Later passes can drop moves of larger disks, but never introduce another move of $i$. Count the original boards of moves of $i$ surviving that pass. An event requires fewer than $d_0$ larger evacuation disks outside, since those disks do not change position in the move. Thus there are at most
$$
 5\sum_{a=0}^{d_0-1}4^a\binom{b-i}a
$$
possible such boards for $i$. This count also works backwards. Summing gives $C$. The erased letters number at most the evacuation length minus $e(m)$, proving the claim. For $d_0=1$ the marked evacuation moves are among the events of §4.

## 7. From a word of requests to a left preparation

Use the upper letters before $v$ as requests to clear their two endpoints on the four common pegs. Scan them in order. Each time the union of the requests since the last start covers all four pegs, count a complete interval and restart **including** its last request. Let $\rho$ be the count. A single representative can satisfy the requests with at most $\rho$ changes of peg from a free start. In each run take a peg missed up to but excluding the request completing the interval. Change before that request. For the final incomplete run use a peg missed throughout.

**Each complete interval contains at least $d_0$ events.** The intervals use disjoint low moves because only the endpoint requests are shared.

* If the number outside reaches $d_0$ at any board of the interval, assign $d_0$ names to the marked places, allowing empty places elsewhere in the interval. Keep names on unchanged members and pass the vacated name to an incoming member. One move affects at most one name. Each name occupied at that board must change occupant or peg somewhere in the interval, since no fixed occupied peg can survive a complete cover. This costs at least $d_0$ events.
* Otherwise every low move counts. Choose $h$ outsiders at the start. All must move. Suppose $q$ end on $P$ and $w$ of the other chosen disks move just once. Each such single move joins an initially occupied common peg to a finally occupied common peg. Each endpoint board has at most two occupied common pegs because it is a request. Two single movers cannot use the same unordered pair, since the smaller always blocks one endpoint. Hence $w\le4$. At least $q$ additional disks outside at the end also moved, as a stationary outside disk is impossible. The total is at least $q+w+2(h-q-w)+q=2h-w$, as well as at least $h$.

Consequently
$$
 d_0\rho\le D+C(b,d_0). \tag{8}
$$

Choose any integer $0\le j\le g$. Keep $j$ of the low shares on the left and erase the other $g-j$. In the backwards left preparation, gather those $j$ onto the initial representative peg for at most $2F_4(j)$ by the [gathering lemma](replay-packets.md#3-a-paid-share-is-necessary). Copy the upper moves before $v$ and transfer this group as a tower at every change. Finally park it on $B$. The extra cost is at most $W=(\rho+3)F_4(j)$. These disks are smaller than every other common resident. With $j=0$ the cost is zero.

The unused upper letters pay for their copy. Each right-exclusive disk moved there earns the left activation and becomes shared if it still moves on the right. Charge the entire preparation even when subsequently erasing a left copy. The right upper suffix avoids $B$ and both boards agree on the three remaining common pegs. Thus the [asymmetric four-peg estimate](replay-corner.md#6-consequence-for-the-six-peg-reduction) applies with the earlier preparations. Keep all $G$ moves from $v$ in actual rank, interleaving the upper replay. They provide $\mu(k+g)+L$ including the unused low prefix. We need
$$
 2\mu(k+g-j)+W\le\mu(k+g)+L+C_5-C_4.
$$
Using $\mu m\le e(m)+C_5-C_4$ gives the sufficient condition
$$
 \boxed{(\rho+3)F_4(j)+\mu h\le D+2\mu j.} \tag{9}
$$
This is the key freedom to use a different number of disks on the left and in the right tower estimate. For $h=0$ take $j=0$, without needing (8). For $h=1$ choose $j=1$ and apply (7)–(8) to get (6).

## 8. Thirteen possible minima

Interpolate the values $F_4(0),\ldots,F_4(7)=0,1,3,5,9,13,17,25$ linearly. Let $s$ solve $F_4(s)=d_0$ and put $\omega=2s-h$. For $1\le h\le13$ the neighboring integer sizes used in this interpolation are at most $h$. If
$$
 C(b,d_0)+3d_0\le\mu\omega , \tag{10}
$$
then the interpolated version of (9) at $s$ follows from (8). At least one of the two integer sizes satisfies (9) because the difference of the sides is affine between them. The [Lean proof](../../lean/HanoiReplayFrontier.lean) chooses an actual split plan given the event and size inequalities. It does not use fractional disks.

For example at $h=13$, $d_0=22$ and $s=6+5/8$. The choice is between six and seven disks. At $h=14$ the same test gives $d_0=24$ and $s=6+7/8$, so $\omega<0$. This identifies the limit of this uniform test. Particular pairs can still satisfy (9).

In a failure the earlier estimate $\sigma+\mu r<4\mu(l-1)$ gives $k+g\le\binom{l+1}3+4(l-1)-1$ since $\sigma\ge\mu\max(0,k-\binom{l+1}3)$. Use $b\le b_l=\binom{l+1}3+4(l-1)-h-2$. The following levels $l_0$ suffice for (10) and every higher level.

| $h$ | $d_0$ | $\omega$ | $l_0$ |
|---:|---:|---:|---:|
| 1 | 1 | 1 | 14 |
| 2 | 2 | 1 | 31 |
| 3 | 3 | 1 | 50 |
| 4 | 4 | 1 | 70 |
| 5 | 6 | 3/2 | 113 |
| 6 | 8 | 3/2 | 159 |
| 7 | 10 | 3/2 | 206 |
| 8 | 12 | 3/2 | 255 |
| 9 | 14 | 3/2 | 305 |
| 10 | 16 | 3/2 | 356 |
| 11 | 18 | 5/4 | 409 |
| 12 | 20 | 3/4 | 463 |
| 13 | 22 | 1/4 | 518 |

For each row substitute $b_{l_0}$ into (10). For $0\le i<d_0$ the ratio $(b_{l+1}-i)/(b_l-i)$ is at most $(l+1)/(l-2)$ by expansion. At the listed starting level $((l+1)/(l-2))^{d_0}\le2$, and this ratio decreases. Thus the left side grows at most twofold at each step while $\mu$ doubles. This proves the unbounded assertion without sampling larger boards.

The two steps of the method are independent. The loop count for a tower on $q$ pegs becomes $q\sum_{u=1}^{d_0}(q-1)^{u-1}\binom bu$. With $q-1$ common pegs and pair requests the two endpoint supports have size at most $q-3$, giving $\max(h,2h-(q-3)^2)$ in place of $d_0$. Applying the full price argument at another peg count also requires the appropriate tower, gathering and asymmetric estimates there.

## Reproduction

~~~sh
lake build HanoiReplayFrontier
lake env lean checks/CheckReplayFrontier.lean
python -S checks/verify-replay-frontier.py
~~~

The checker tests the bounds at the listed levels, verifies the ratio test and compares the thresholds with direct evaluation through level 700. The sample includes 13,610 legal cuts, 208 reverse evacuations and 99 complete request intervals. It also tests an alternative recut for at most one outsider. Sampling does not establish the unbounded geometric steps.
