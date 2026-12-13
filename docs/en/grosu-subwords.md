# A subword conjecture on four pegs sufficient for Grosu's five-peg conjecture

[日本語](../grosu-subwords.md) · [Arithmetic and examples](../../checks/verify-grosu-subwords.py) · [Common cut](grosu-switch.md) · [1,140-disk reduction](grosu-gaps.md)

The [later draft Q](grosu-replay.md) changes the restriction on replay size and treats all levels from 4 onwards. The numerical caps below refer to P.

**Open conjecture.** The implication below uses the existing computer-assisted manuscripts. The proposed test no longer needs a path for the small disks on five pegs. It does require compatibility of two four-peg paths at a common starting configuration.

| Quantity | Upper bound needed |
| --- | ---: |
| Distinct disks moving on either individual arm | 212 |
| Distinct disks in the union of both arms | 388 |
| Disks used to replay a subsequence on one arm | 153 |

If the size of an instance of (P) is the larger of its two active counts, a first failure has size at most 212. The corresponding existing upper bound for the first failure of Grosu's conjecture remains 1,140. The two input paths cannot be tested independently without their common configuration.

## Conjecture (P)

Write $T_l=\binom{l+2}3$, $U_l=\binom{l+1}2$. For each $5\le l\le17$ set

$$
 \lambda=2^{l-2},\qquad\mu=\lambda/2,\qquad u=U_{l-1},\quad v=U_l.
$$

On five pegs take two legal paths out of the same configuration of $m\ge2u+1$ disks. No move of the first arm touches peg $P$ and no move of the second touches a different peg $Q$. Every disk moves on at least one arm. Let $M_i$ be the lengths, $h_i$ the numbers of disks moving on the individual arms, and $W_i$ their sequences of unordered peg pairs. After removing inactive disks each arm is a four-peg path.

For a word $W$ on the six edges of four pegs, take any subsequence $V$, possibly empty. Keep its order and edge pairs. Allow new directions, disk labels and endpoints. Say it is playable on $j$ disks if it can be realized this way by a legal four-peg path moving all $j$ disks. Define

$$
 J_l(W)=\max_{0\le j\le v,\ V\text{ playable on }j}\{\mu j-|V|\}.
$$

The empty word scores zero. The known four-peg value $G_4=\Gamma_4$ gives $J_l(W)\le K=\mu u-G_4(u)=\mu v-G_4(v)$.

**Conjecture (P).** For every such pair,

$$
 \boxed{M_1+J_l(W_1)+M_2+J_l(W_2)\ge\lambda(m-u-1)-1.}
$$

In $M_i+J_l(W_i)$ each unused edge is worth one point and each disk activated in the chosen replay is worth $\mu$ points.

## Implication

Set $G(n)=n$ through three disks and $G(n)=(F_5(n)+9)/4$ thereafter. By the [lower bound through 35](through-35.md) and [upper bound of 1,140](grosu-gaps.md), a first failure $\Gamma_5(n)<G(n)$ has $T_l<n\le T_{l+1}$ for one of these thirteen levels. We make no claim about the unrestricted version of the word conjecture at larger levels. Put $C=G(T_{l-1})-\mu T_{l-1}$. The FS increments give

$$
 G(t)\ge C+\mu t\quad(0\le t\le n),\qquad
 G(n)=2C+\lambda n-\lambda(u+1)-2. \tag{1}
$$

Use [Sections 1–2 of the common cut](grosu-switch.md) on a shortest path. Maximize the number $r$ of consecutive smallest disks moving on both sides. The case $r=0$ is excluded by $1+G_4(\lfloor(n-1)/2\rfloor)+G_4(\lfloor n/2\rfloor)\ge G(n)$, checked throughout this range. Omit the single central move when required, setting $\epsilon=1$ in that case and zero otherwise. Set $R=r+\epsilon$ and $m=n-R$. Each arm moves all $r$ small disks, at cost $S_i$. The remaining large disks form the two input paths above.

The numbers $a_i=r+h_i$ of disks active on each arm are strictly below $n$ by shortest length. Thus $G(n)>G(a_1)+G(a_2)$ implies $m+2\epsilon\ge2n-a_1-a_2\ge2u+3$ by (1). In particular $m\ge2u+1>v$.

On one arm retain the small moves and replace the large moves by a replay attaining $J_l(W_i)$. Every retained edge is clear of all small disks at its original time. Place the $j$ new disks above the small disks in the size order. For $\epsilon=1$ prepend the central move, directed into the peg blocked on this arm, and keep its disk there. Its size is intermediate between the $r$ and the $j$ disks. Both endpoints are clear of the small disks, and a new disk underneath is harmless. The two applications of minimality are separate, so their new disks need no common starting configuration.

We have an essential path on $R+j<n$ disks. Therefore

$$
 S_i+\epsilon+|V|\ge G(R+j)\ge C+\mu R+\mu j,\qquad
 S_i+\epsilon\ge C+\mu R+J_l(W_i).
$$

Adding and correcting for the central move gives the contradiction

$$
 D\ge 2C+\lambda R-\epsilon+\sum_i(M_i+J_l(W_i))
 \overset{\rm(P)}{\ge} G(n)+1-\epsilon\ge G(n).
$$

## Finite range

For $h>0$ take the $k=\min(h,v)$ disks with the fewest moves on an arm. Their projected cost is at most $kM/h$. Since $M\ge G_4(h)$, integrality gives

$$
 M+J_l(W)\ge B_l(h)=\max\left(G_4(h),\mu k+\left\lceil(h-k)G_4(h)/h\right\rceil\right).
$$

Put $B_l(0)=0$, $d_l(h)=\lambda h-B_l(h)$. Since $m\le h_1+h_2$, failure requires $d_l(h_1)+d_l(h_2)>\lambda(u+1)+1$. The upper bound $\lambda h-G_4(h)$ on each summand is maximal at $v$ and decreasing past $U_{l+1}$. The checker uses this maximum for the other arm to truncate the search and then enumerates the remaining pairs. This yields $h_i\le212$ and $h_1+h_2\le412$.

To reduce the total further, for $l\ge9$ use [Sections 3 and 8 of the common cut](grosu-switch.md). These need only the common board, different blocked pegs and coverage of the disks. If either exclusive group has at most two disks, the opposite four-peg support suffices. The numerical conditions are $1+2^{j-2}(2-U_{j-1}+j-2)<0$ and $G_4(U_{j-1}-2)>2^{j-2}$ for $j\ge9$. Thus

$$
 M_1+M_2\ge P_j(m)=3+2^{j-2}(m-j^2+2j-3),\qquad
 P_l(m)+2K=\lambda(m-u-1)-1.
$$

If $P_j(m)-P_l(m)\ge2K$ for any $j=l,\ldots,l+7$, (P) follows. This gives $m\le388$. The bound of 212 per arm is independent of this refinement.

A counterexample minimizing $m$ at its level, with $m>2u+1$, has fewer than $\lambda$ moves per disk over both arms. Removing a more expensive disk cannot increase either $J_l$ and preserves failure. In any case the total length of a counterexample is below the right side of (P).

## A proved case and tight examples

For an arm with $h\le v$ active disks keep all the moves. Then $M+J\ge\mu h\ge2+\lambda(h-v+l-1)+K$.

Suppose the $y$ active disks of the other arm start as one tower. For $y\ge3$,

$$
 M+J\ge\mu\min(y,v)+G_4(y)-3\ge1+\lambda(y-u+l-2)+K.
$$

To see this, project to the active disks and stop at the first bottom move. In the preceding part take a shortest legal subsequence that still clears the same two pegs. The largest visitor to each destination can stay there from its first arrival, so in this subsequence it is the final bottom. Use [prefix deletion](README.md#essential-paths-at-the-same-disk-count) at the ordered destination bottoms. Each rank group retains its moves starting at its own bottom's first move. Together with the original bottom move this activates all $y$ disks.

For at most two groups of sizes $s_i$ with $p_i=5-i$ pegs available, the deleted length is at least $\sum_i(F_{p_i}(s_i)-1)/2$. The construction transferring each group as a tower to its own destination gives $\sum_iF_{p_i}(s_i)\ge(F_4(y)-1)/2$. Hence at least $G_4(y)-3$ moves were removed. If necessary project further to $v$ disks. The second inequality uses the supports of $G_4$ of slope $\mu$ for $y\le v$ and $\lambda$ above $v$. For $y<3$ use $\mu y$ directly.

The two prices add to $\lambda(h+y-u-1)-1$, sufficient since $m\le h+y$. The general case with arbitrary initial piles remains open.

For each of the thirteen levels the checker replays a standard free path of length $G_4(v)$ on the left and a tower path through the first bottom move on $u$ disks on the right. The right disks are smaller and start on the peg blocked on the left. Both words contain playable subsequences on $u$ disks of length $G_4(u)$, attaining $K$ and giving equality in (P).

On the right, retaining only whole disk trajectories fails to attain $K$. Fewer than $u$ disks score strictly less and keeping all $u$ costs too much. These examples also rule out reducing the replay cap below **136 disks** at level 17 while retaining this scoring rule. Whether a cap of 136 suffices is open.

Run `python checks/verify-grosu-subwords.py` from the repository root. The arithmetic and the thirteen examples are checked. The universal inequality is neither exhaustively tested nor formalized in Lean.
