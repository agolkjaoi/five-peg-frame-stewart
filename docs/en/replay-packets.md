# Almost every shared disk must finish before the second cut

[日本語](../replay-packets.md) · [Uniform four-peg estimate](replay-corner.md) · [Lean](../../lean/HanoiReplayPackets.lean) · [Statement audit](../../checks/CheckReplayPackets.lean) · [Checker](../../checks/verify-replay-packets.py)

**Scope.** These are necessary conditions for a failure of the uncapped six-peg price $Q_6(l)$ at any $l\ge4$. The derivation uses the [four-peg prefix manuscript](replay-corner.md) and the existing asymmetric reductions. Lean proves the gathering construction and the conditional accounting. A [subsequent formalization](replay-switch.md) extracts the cuts and transfers preparations. None of the conditions asserts that a failing pair exists.

[A later argument](replay-frontier.md) bounds the number still live at the first cut by $7l-6$ and counts intervals covering all four common pegs.

## 1. The size and time restrictions

Put $\mu=2^{l-3}$ and $\lambda=2\mu$. Use the [six-peg pair](general-replay-finite.md) with opposing private pegs and four common pegs. Each disk moves at least once in the two arms together. Call a disk exclusive if it moves on only one arm, shared if on both. Cases with an exclusive set empty or a tower already satisfy the price. Orient the smallest common exclusive $f$ to be left-exclusive. Write $I$ for its peg and $P$ for the right private peg. Let $S$ consist of the $a$ shares smaller than $f$, and $z$ be the total shared count. On the right the other active disks below $f$ start on $P$. Write them in increasing order as $u_1,\ldots,u_s$.

**Claim.** A failed price would require
$$
 \boxed{\mu+a\le 2F_4(a),\qquad a\le z\le\binom l2 .} \tag{1}
$$
There is a time $\tau$ and a partition of $S$ into three groups of sizes $r,x,b$, with
$$
 \boxed{1\le r,\quad r+2x<4(l-1),\qquad b=a-r-x .} \tag{2}
$$
All $b$ disks move **only before the cut on the right, entirely on the four common pegs**. For an ordinary count $0\le k\le s$ all $x+b$ disks are larger than $u_k$ when $k>0$, and
$$
 \binom l3-8(l-1)< k <\binom{l+1}3+4(l-1). \tag{3}
$$

In particular $a,z,b=\binom l2-O(l\log l)$ in any sequence of failures at increasing levels. This closes every fixed overlap size at sufficiently high levels. A [later manuscript](six-replay-tail.md) uses the first cut to bound the level of all possible failures.

## 2. Choosing the cuts

Use zero-based move indices and a boundary $v$ immediately before move $v$. A disk is live there if it has a move with index at least $v$. Ignore disks fixed on the right when testing liveness. Include **both** the ordinary disks and $S$ in the following test.

Take the first $u_{k+1}$ whose first departure finds a smaller disk no longer live. If there is none set $k=s$. Let $t$ be the first departure index of $u_k$, or zero for $k=0$.

* If $k<s$, take $\tau$ just before the first departure of $u_{k+1}$. Some smaller disk is already fixed on a peg $B\ne P$. That disk is allowed to be shared.
* If $k=s$, take $\tau=t$ and $B=I$.

By construction all $u_1,\ldots,u_k$ and all members of $S$ smaller than $u_k$ are live at $t$ when $k>0$. Define the three groups:

1. $R$ consists of members of $S$ live at $t$ and smaller than $u_{k+1}$ if $k<s$. For $k=s$ use just liveness.
2. $X$ consists of the remaining members live at $\tau$.
3. $F$ consists of all others. Put $(r,x,b)=(|R|,|X|,|F|)$.

Every $X$ disk is above $u_{k+1}$ if $k<s$, and $X$ is empty otherwise. Every $F$ disk has finished before $\tau$. If larger than $u_{k+1}$ it could not touch $P$ before $\tau$. Otherwise it finished before $t$, and is larger than $u_k$ when $k>0$, so could not touch $P$ before finishing. This also works for $k=s$. There are no disks finished before $t=0$.

Let $H$ be the cost of gathering $S$ onto $I$ from its initial board on four pegs. Let $M$ count all its right moves. Write
$$
 C_i=K_i(\mu)+i-1,\quad
 K=K_3(\lambda)=2\mu(l-1)-1,\quad
 e(k)=\begin{cases}0& k=0,\\ (F_5(k)-1)/2& k>0,\end{cases}
 \quad \sigma(k)=C_5-C_4-\mu k+e(k).
$$
Here $K_i$ takes the slope as argument. The ordinary tower calculation gives $\sigma\ge0$. The replay of the first $k$ ordinary disks from $t$ earns at least $\mu k+e(k)$ including the omitted ordinary prefix. Including the $r$ disks of $R$ from $t$ in actual size order earns $\mu r$ more, plus their earlier moves. These selected disks are smaller than the upper disks still used at or after $\tau$.

## 3. A paid share is necessary

Use the [five-peg arm reduction](replay-triple.md#5-reducing-the-six-peg-pair) with the [all-overlap four-peg estimate](replay-corner.md#6-consequence-for-the-six-peg-reduction). The ordinary cut used there needs only liveness of the first $k$ at $t$ and a barrier to every remaining ordinary and high disk at $\tau$. Both are available with this new choice.

If $H\le M+\sigma(k)$, gather on the left and erase $S$ on the right. If $H\le\mu r+a-r+\sigma(k)$, do the same gathering, retain the $R$ moves from $t$ with the ordinary low replay, and count at least one discarded letter per other share. In each case one needs the four-peg estimate for the rest.

* For $B=I$, the remaining right path above the low group, after dropping $S$, avoids $I$. Its prefix before $\tau$ avoids $P$. Apply the asymmetric four-peg estimate with that forbidden prefix.
* For $B\ne I$, reverse the high prefix onto the left, using only the three common pegs other than $I$. The remaining ordinary tower starts on $P$, and high disks avoid $I$. On the suffix they all avoid $B$. The [ordinary tower removal](general-peg-replay.md#5-removing-a-tower-on-one-arm) now uses only the other two common pegs for additional left preparations. It does not disturb the gathering on $I$.

If $r=0$, the prefix before $\tau$ with the first $k$ ordinary disks omitted avoids $P$ even **including** all shares. Reverse that whole prefix onto the left. The suffix after omitting the same ordinary disks avoids $B$. Indeed every surviving member of $S$ belongs to $X$, hence is larger than the barrier if $k<s$. For $k=s$ no such member survives. Apply the four-peg estimate on the three remaining common pegs and $P$. In this shift the left covers each right-exclusive disk moved in the prefix and pays its entire cost with the omitted letters. A disk moving again on the right is now shared. Erasing its left copy if needed debits the previous activation, leaving its right copy credited. This is precisely the full-prefix shift in [the earlier §7](replay-triple.md#7-a-stronger-restriction-at-the-second-price), now with no overlap restriction.

Thus a failure requires
$$
 r\ge1,\qquad H>\sigma(k)+\max\{M,\ \mu r+a-r\}. \tag{4}
$$

### A uniform gathering bound without an empty peg

For every board on four pegs the cost to any corner is at most $2F_4(a)$. [Lean proof](../../lean/HanoiReplayPackets.lean) for every split plan.

For a split with $u$ small and $v$ large, use two distinct pegs $A,B$ different from the target. Gather the $u$ onto $A$ inductively. Gather the large disks **not on $A$** onto the target using three pegs, leaving the large disks on $A$ alone. Transfer the small tower to $B$. Now all large disks are on $A$ and the target, so a second three-peg gathering finishes them. Finally transfer the small tower onto the target. Both passes cost at most $2^v-1$ each. Total cost is at most $4F_4(u)+2(2^v-1)$ when the subplans are optimal.

This and (4) give the first inequality of (1). The free estimates give $\lambda z<K_4(\lambda)=\lambda(\binom l2+1)-2$ as in [the finite reduction](general-replay-finite.md). With $d=\max(1,l-\lceil\log_2 l\rceil-4)$ we have $2F_4(\binom d2)\le\mu$ by $F_4(\binom d2)=1+(d-2)2^{d-1}$. Thus $a>\binom d2$.

## 4. The second price at the same cut

Here we do **not** spend $H$. Keep the free left estimate on every left-active disk. If $y$ is the right-exclusive count it suffices to prove $B_R\ge\lambda y-C_5$.

Keep the low replay of §2 including $R$. Let $U$ count the moves of disks larger than $f$ strictly before $\tau$. These moves avoid $I$ by $f$ and $P$ by the unstarted ordinary bottom at the boundary (or the prefix is empty). Their projection uses only three pegs. Let $w$ count right exclusives among them with no later move. Then $U\ge\lambda w-K$. Let $V$ be the score on the suffix from $\tau$ on removing the $k$ ordinary disks and $R$. This suffix avoids $B$, so the free four-peg price gives
$$
 V\ge\lambda(y-k-w+x)-C_4-K.
$$
Every suffix disk retained in this estimate is above all selected low disks, so the replay fits. No right-exclusive ordinary disk above $u_k$ has moved before $\tau$.

The $b$ frozen disks alone cost at least $\Gamma_4(b)$ in the prefix. Their letters belong to none of the preceding counts. Thus
$$
 \begin{aligned}
 B_R&\ge\mu(k+r)+e(k)+U+V+\Gamma_4(b)\\
 &\ge \lambda y-C_5+\sigma(k)+\mu(r+2x)+\Gamma_4(b)-2K .
 \end{aligned}
$$
A failed price requires
$$
 \boxed{\sigma(k)+\mu(r+2x)+\Gamma_4(b)<2K.} \tag{5}
$$
This proves (2). For (3), $\sigma$ is zero on $[\binom l3,\binom{l+1}3]$ by the FS increments. To the left it grows by at least $\mu/2$ per step going away from that interval, and to the right by at least $\mu$. Compare with $2K<4\mu(l-1)$.

## 5. Sizes and verification

These are necessary numerical filters, not counts of counterexamples. For the table use (1), (5) with $\sigma\ge0$, $\Gamma_4(b)=(F_4(b)+7)/4$ for $b\ge2$ and the [small corner bounds](../../lean/HanoiCornerPreparation.lean) through five disks. For fixed $b$, $r+2x\ge a-b$. The smallest surviving $b$ is computed by testing the smallest surviving $a$ and relaxing the other constraints.

| $l$ | Lower bound on $a$ | Upper bound on $a$ | Lower bound on $b$ |
|---:|---:|---:|---:|
| 5 | 4 | 10 | 0 |
| 6 | 5 | 15 | 0 |
| 10 | 12 | 45 | 0 |
| 20 | 84 | 190 | 9 |
| 30 | 244 | 435 | 129 |
| 50 | 846 | 1,225 | 651 |
| 100 | 4,046 | 4,950 | 3,651 |
| 1,000 | 486,631 | 499,500 | 482,636 |

~~~sh
lake build HanoiReplayPackets
lake env lean checks/CheckReplayPackets.lean
python -S checks/verify-replay-packets.py
~~~

The checker recomputes the table, compares the formulas with the FS recurrence at small sizes and tests the geometric membership and peg restrictions at 3,730 sampled cuts. The estimates in §§1–4 do not depend on this sampling.
