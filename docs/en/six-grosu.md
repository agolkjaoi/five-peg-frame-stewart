# How far can the six-peg essential price fall?

[日本語](../six-grosu.md) · [Lean](../../lean/HanoiSixEssential.lean) · [Integer calculations and cut tests](../../checks/verify-six-grosu.py)

**Status.** There is still no disk cutoff here for the first failure of [Grosu's Conjecture 6](https://arxiv.org/pdf/1508.04272) on six pegs. The [six-peg tower cutoff](six-peg-cutoff.md) bounds a different first failure. This note bounds the **number of moves by which the essential price can fall short**. The sharper loss bounds are manuscript results. They require no six-peg tower optimality hypothesis.

Let $S_L=\binom{L+3}4$, $S_L<n\le S_{L+1}$, $L\ge4$, and $\lambda=2^{L-2}$, $\mu=\lambda/2$. Put $G_p(n)=(F_p(n)+2p-1)/4$ for $n\ge p-1$ and $n$ below that. The [group construction](general-peg-propagation.md) gives $\Gamma_6(n)\le G_6(n)$, with equality through $S_4=35$ by the pair count. Write $\Delta(n)=G_6(n)-\Gamma_6(n)$.

* At a first failure, $1\le\Delta(n)\le E_L=O(2^L L\log L)$.
* At every size in the cell, $\Delta(n)\le D_L$, with $D_3=0$ and $D_L=2D_{L-1}+E_L$. In particular $\Gamma_6(n)/G_6(n)\to1$ with relative loss $O(\log L/L)$. At a first failure the relative loss is $O(\log L/L^2)$.

The explicit integer $E_L$ is given in §3. The estimates improve relative precision as $L$ grows. An absolute loss of even one move would still matter.

The [computer-assisted proof through 70 disks](free-slots.md) gives $\Delta(n)=0$ up through $S_5$. A first failure would require at least 71 disks. With that extra input one may start at $D_4=0$. The original estimates in this note and the table below do not require the searches.

## 1. Replay prices

Use the [two-arm cut and replay notation](general-peg-replay.md), **without** a cap on the number of replay disks. Set $T_{p,L}=\binom{L+p-3}{p-2}$, $K_p(c)=\max_{u\ge0}(cu-G_p(u))$ and $K_2(\lambda)=\lambda-1$. Merging the FS increments gives
$$
 K_p(\lambda)=K_p(\mu)+\mu T_{p,L}
 =2K_p(\mu)+K_{p-1}(\lambda)+p-1.
$$
In particular $K_3(\lambda)=\lambda(L-1)-1$ and $K_4(\lambda)=\lambda(\binom L2+1)-2$.

A word records unordered peg pairs. A replay is an essential path on a subsequence, with a new board, disk ranks and directions allowed. For a word $W$, write $B(W)=|W|+\max(\mu j-|V|)$ over replays $V$ on $j$ disks including the empty replay.

Take two six-peg paths from the same board, each avoiding one peg and with the two forbidden pegs distinct. Every one of the $m$ disks moves on at least one path. Let $z$ be the number moving on both. The target for the two words is
$$
 B(W_1)+B(W_2)\ \ge\ \lambda m-K_5(\lambda)-4-E.               \tag{1}
$$

On five pegs use the free price $A(a)=\lambda a-\mu T_{5,L}$ on an essential path of $a$ disks. One may forbid an initial segment that avoids one peg from contributing any replay letters, while counting its length. This follows from [the suffix cut](general-peg-replay.md#2-a-free-arm-with-an-entire-prefix-forbidden) using the unconditional [five-peg pair price and essential bound](../../lean/HanoiReplayFiveExact.lean). The suffix proof works verbatim after dropping its replay-size conclusion. The auxiliary cut on five pegs uses the four-peg replays supplied by the five-peg pair price. No hypothesis on six pegs is involved.

Projecting each arm onto its active disks, the active counts add to $m+z$. Thus the two free prices suffice with loss
$$
 K_4(\lambda)-\lambda z.                                      \tag{2}
$$
A negative loss is a surplus. In particular $z>\binom L2$ pays (1) with $E=0$. This part is formalized as **overlap**, with $t=L-4$.

## 2. Passing to an actual essential path

Suppose (1) holds at level $L$ for all such pairs with loss $E_L\ge0$. Cut the original essential path as in [the common cut](grosu-replay.md#2-common-cut-and-the-implication). A central move, if present, is included in both outward readings. The two arms of the upper disks start at the same board and avoid different pegs. Replay their words by (1) and reinsert the actual lower moves on each arm. An upper replay uses only times when both endpoints are clear of the lower disks. The resulting essential paths use $n_1,n_2$ disks and cost $d_1,d_2$. Writing $d$ for the original length gives
$$
 \lambda n+d_1+d_2\le d+1+\mu(n_1+n_2)+K_5(\lambda)+4+E_L.    \tag{3}
$$
This is [Fork.price](../../lean/HanoiReplaySupport.lean). The two sizes need not coincide.

For the all-size assertion use the previous supporting line
$\mu n_i\le d_i+K_6(\mu)+D_{L-1}$, valid at **all** sizes. The base line at slope two is the unordered-pair bound $2n\le d+15$. Substitution in (3) proves the next line at every size, with loss $D_L$. In the stated cell the line equals $G_6$. **cell** formalizes this induction given the small-overlap bounds, and **coarse_cell** proves the unconditional version with $E_L=K_4(\lambda)$.

For the first-failure assertion we only need the previous line at smaller sizes, without its loss. Choose a shortest essential path at $n$. Use the common cut with both outward paths strictly shorter than $d$ before substitution. Indeed, if the smallest $r>0$ move on both sides, each side contributes a noncentral move. The case $r=n$ would already have a shorter essential subpath. If $r=0$, set aside the sole move of the smallest disk. If this is an endpoint move the other $n-1$ disks move on five pegs only, giving
$$
 d\ge1+\Gamma_5(n-1)\ge G_6(n)
$$
by $F_6(n)\le2+F_5(n-1)$. Otherwise both sides again have a noncentral move. The replayed paths cannot be longer than the respective outward paths. If either had at least $n$ disks, projecting onto $n$ would contradict shortest length. Thus $n_i<n$, which justifies using $\mu n_i\le d_i+K_6(\mu)$. This proves the one-step loss. It also shows why an uncapped five-peg theorem is enough here.

## 3. An explicit smaller loss

Order the four exterior pegs by smallest exclusive disk and append empty thresholds as in [ordered projections](replay-layers.md#2-a-criterion-for-any-peg-count). Each peg with exclusive disks has a unique owner, since opposite exclusives would block one another. Let $a$ be the number of shared disks smaller than the first threshold, $b=z-a$, and $i\le b$ the number in the second packet between the first and second thresholds. All disks in the second packet start on the last three exterior pegs.

Define
$$
 c(a)=\sum_{j=0}^{a-1} F_4(j),\qquad h(i)=2^i-1-i .
$$
The first packet can be gathered on peg 1 using four pegs for $a+c(a)$ moves. If the largest is off target gather the others on a spare, move the largest and transfer the tower. If it is on target just recurse. The same construction gathers the second packet on peg 2 using three pegs for $i+h(i)$ moves.

Here are the two extra bounds on the loss, in addition to (2):
$$
 c(a)+K_3(\lambda)-\lambda b,\qquad
 c(a)+h(i)+
 \begin{cases}0&i=b,\\K_2(\lambda)-\lambda(b-i)&i<b.\end{cases}      \tag{4}
$$
For the first bound, keep packet 1 on its owner's arm, saving at least $a$ erased letters on the opposite arm. In the backwards preparations gather it onto peg 1 on its owner's side. On the opposite side insert a stationary tower on peg 1 just smaller than the first threshold but larger than all earlier disks. The stationary exclusive disk there made all real moves touching this peg smaller than the new tower. Activate the tower in the backwards preparation by moving it through its bottom's first departure on four pegs. Its gain, $\lambda$ times the number of additional active disks less the preparation length, equals $K_4(\lambda)-K_3(\lambda)$ at height $T_{4,L-1}$. Reverse the preparations to obtain forbidden prefixes. All $b$ remaining shared disks are counted on both sides, giving the first bound.

For the second bound process the first two packets, always gathering to their respective single pegs. In backwards time gather packets in increasing order, then move the virtual towers in decreasing order. The earlier gathered disks stay outside the later preparation pegs. The tower at peg 2 earns $K_3(\lambda)-K_2(\lambda)$ on three pegs. If there is no packet left, insert a final single disk at peg 3 on the opposite arm. Moving it once earns $K_2(\lambda)$. Otherwise the remaining shared disks pay at least $\lambda$ apiece. This proves (4), including empty packets. The argument uses only a prefix avoiding the special peg on each arm.

Since $h$ is increasing and $K_2(\lambda)<\lambda$, the second term in (4) is at most $c(a)+h(b)$. Consequently an admissible loss is
$$
 E_L=\max\left(0,\ \max_{\substack{a,b\ge0\\a+b\le\binom L2\\ b\le L-2}}
 \min\left\{
 K_4(\lambda)-\lambda(a+b),\
 c(a)+\min(K_3(\lambda)-\lambda b,h(b))
 \right\}\right).                                            \tag{5}
$$
Larger $a+b$ are covered by (2). At $b\ge L-1$ both terms in the outer minimum are at most their values at $b=0$ for the same $a$. For each $b$ the two terms are respectively decreasing and nondecreasing in $a$. The checker tests the two adjacent integers at the crossing or an endpoint. It also compares with exhaustive optimization of (2) and (4) through level 16.

There is also an absolute bound at fixed overlap. Since $F_4(j)\le 2^j-1$, we have $c(a)\le h(a)$ and $h(a)+h(b)\le h(a+b)$. Thus at a first failure with overlap $z$,
$$
 1\le \Delta(n)\le\min(K_4(\lambda)-\lambda z,\ 2^z-1-z).
$$
In particular $z=0,1$ are impossible and **$z=2$ forces exactly one missing move**, at any level. If the two disks occur in separate packets, use the second estimate in (4) with each packet of size at most one, or stop before the last two pegs. That costs nothing, so they must be together in packet 1 or 2.

For the order estimate put $g=\lceil\log_2 L\rceil$, $t=L-g$. If $a\le\binom{t+1}2$, summing over four-peg cells gives $c(a)\le 2t^2 2^t$. Indeed cell $j<t$ has $j+1$ entries each at most $F_4(\binom{j+2}2)=j2^{j+1}+1$. Also $h(b)\le\lambda$ in (5). For larger $a$ use (2), with $\binom L2-\binom{t+1}2\le gL$. Thus $E_L\le (g+10)L\lambda$. Unrolling the recurrence for $D_L$ gives $O(2^L L^2\log L)$. The value $G_6(S_L)$ has order $2^L L^3$, which gives the two relative bounds.

| $L$ | Last size $S_{L+1}$ | Maximum relative loss at a first failure | Maximum relative loss without minimality |
|---:|---:|---:|---:|
| 16 | 4,845 | 6.0345% | 36.8539% |
| 32 | 58,905 | 2.1684% | 28.3438% |
| 64 | 814,385 | 0.6929% | 19.0320% |
| 128 | 12,082,785 | 0.2091% | 11.8293% |
| 256 | 186,043,585 | 0.0608% | 7.0212% |

The percentages divide by $G_6(S_L+1)$ and round up to the next part per million. These are worst-case bounds from the estimates, not measured errors.

## 4. A one-move improvement with an exception

The [two-shared-disk note](two-shared.md) describes an obstruction with three gathering moves and only two erased letters. Here is an extra test at that obstruction. It also works for other preparation arguments with a one-move shortage.

Suppose a five-peg path has a forbidden prefix avoiding a peg $U$. There are $a$ ordinary active disks and **one additional marked disk**. The marked disk is absent from the prefix and is inserted at the boundary in any position consistent with a legal suffix. It moves $M>0$ times there. Include the prefix length in the price but replay only from the suffix. Then the score is at least $A(a)+M$ by erasure. For $M=1$ we obtain $A(a)+M+1$ except possibly when the modified cut below has a sole central move **of an ordinary disk smaller than the mark**.

For each disk record its first and last move indices, starting at zero. For a cut at position $t$ the past comprises indices below $t$. Grow the initial rank segment through $r$ disks while there exists a cut at or after the boundary where every ordinary member has moved in the past and every member, **including the mark if present**, still moves in the future. Its feasible interval $[u,v]$ starts at the maximum of the boundary and the ordinary first indices plus one. It ends at the minimum last index of all members, using the path length for an empty set.

If all disks qualify, replay the entire future. The past costs at least $\mu a-K_5(\mu)$ by projection. The score is at least $\lambda a-K_5(\mu)+\mu$ and gives at least $A(a)+\mu$. Otherwise consider the next disk in rank order.

1. If its last move is before $u$, cut at $u$. The past upper moves avoid $U$ when $u$ is the boundary. Otherwise they avoid the source of the smaller ordinary disk making its first move just before $u$. The next disk is fixed on a different peg throughout the future. At the boundary it must be ordinary, as the mark has not yet moved. In the later case its last move was made while the smaller ordinary disk still blocked the source.
2. If its first move is after $v$, cut at $v$. The next disk is ordinary since a mark with a last move at or after $u$ would have qualified. It blocks its starting peg in the past. The smaller disk making its last move at $v$ blocks its destination in the future. These pegs differ since the next disk must still move.
3. Otherwise the next disk is ordinary and moves only once, in $[u,v]$. Set aside this move and use its endpoints as the two forbidden pegs.

Use $\epsilon=1$ in the third case, zero otherwise. Let $s$ count the ordinary disks in the initial segment, $R=s+\epsilon$, and $\eta=1$ if the mark is in that segment. Apply the five-peg pair price to the $a-R$ upper **ordinary** disks. The prefix is legal on the ordinary projection. For the past substitution use only ordinary lower disks. In the future substitution retain the marked disk too if $\eta=1$. It is smaller than all replayed upper disks and was present for every chosen letter. The two smaller replays need no common low board. The two endpoints of a central move, when present, are clear of all retained smaller disks. All $M$ marked letters are omitted if $\eta=0$.

In the free-arm calculation this gives
$$
 B\ \ge\ A(a)+1-\epsilon+\eta\mu+(1-\eta)M.
$$
Here the marked past moves can always be counted as unused. If $\eta=1$, also compare with the score obtained by erasing the mark altogether. For the one-letter application $M=1$ and $\mu\ge2$, so there is a gain of at least one whenever $\eta=1$ or $\epsilon=0$. For general $M$, the guaranteed gain in the retained case is only $\mu-M+1-\epsilon$ over erasure. The one-move improvement stated above is for **$M=1$**.

For two shared disks in the unresolved alternating pattern select either erased disk as the mark, continuing to erase the other. Its single move is compatible with the stationary virtual towers on the suffix. For a tower inserted immediately below a stationary exclusive threshold, every original move on that peg is smaller than the inserted tower, including that of the mark. Thus a failure needs a smaller ordinary central pivot for **each** of the two separate choices. A virtual disk cannot serve as that pivot since all its moves are in the prefix. The owner side must also have a central pivot in the unmarked suffix proof, and the outer cut must have a central move, since either missing move saves a unit. These are necessary conditions. No incompatibility of the pivots has been proved.

The exceptional cut type exists in general. For example with empty prefix move a smaller ordinary disk once, then a larger marked disk once across a disjoint pair. The initial segment is empty and the smaller disk is the central pivot. This does not give a failure of (1).

## 5. Reproduction and scope

~~~sh
lake build HanoiSixEssential
lake env lean checks/CheckSixEssential.lean
python checks/verify-six-grosu.py
~~~

The [Lean file](../../lean/HanoiSixEssential.lean) proves the unrestricted two-free-arm comparison, the reduction to small overlap, the error recurrence with its exact intercepts, and a coarse unconditional bound. The sharper error (5), the shortest-path application and the marked suffix argument are manuscript results. The [Python checker](../../checks/verify-six-grosu.py) computes (5) through level 256. It tests the cut invariants on sampled paths with an inserted disk, including the exceptional central case. It does not check the full price inequality by enumeration.

For a numerical **disk** cutoff the missing step is to exclude the remaining positive integer losses at all levels above some explicit level. The earlier [ordered projections](replay-layers.md) handle at most one shared disk. The calculations here still leave $2\le z\le\binom L2$ and an exceptional two-disk pattern.
