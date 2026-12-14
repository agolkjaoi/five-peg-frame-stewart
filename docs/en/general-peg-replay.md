# Replaying a suffix and adding towers on an arbitrary number of pegs

[日本語](../general-peg-replay.md) · [Five-peg draft](grosu-replay.md) · [Arithmetic checks](../../checks/verify-general-replay.py)

**Update.** [Shared disks and ordered projections](replay-layers.md) gives a counterexample to unrestricted $V_3$ and a replacement using erasures. It covers disjoint active sets and one shared disk at any peg count, conditional on the lower-peg bounds. See also [the six-peg reduction for two shared disks](two-shared.md).

**Current status.** [Slope induction and finite tests](general-replay-finite.md) removes the replay-size restriction. The five-peg theorem, the uncapped suffix lemma and the conditional reduction for arbitrary peg counts have Lean proofs.

**Scope of this earlier draft.** This version uses a cap on replay size. The later [five-peg proof](five-exact.md) uses uncapped replay. For the six-peg question raised in §6, see the [Lean results for at most one shared disk](replay-residue.md) and the subsequent manuscripts for [two](replay-detour.md) and [three](replay-triple.md).

## 1. Constants and statement

Let $H_p$ be tower distance and $\Gamma_p$ the shortest length of a path moving every disk at least once. Put $G_p(n)=n$ through $p-2$, and $(F_p(n)+2p-1)/4$ thereafter, where $F$ is the Frame–Stewart cost. For an integer $l\ge4$ use

$$
 T_{p,l}=\binom{l+p-3}{p-2},\qquad
 \lambda=2^{l-2},\qquad \mu=\lambda/2,\qquad
 K_p(c)=\max_{n\ge0}(cn-G_p(n)).
$$

For bookkeeping set $K_1(c)=0$, $K_2(c)=c-1$, $T_{2,l}=1$ for $c\ge1$. On two pegs an essential path moves at most one disk. The [FS increments](https://arxiv.org/pdf/1508.04272) give the maximum for $c=\lambda$ at $T_{p,l}$, and the maximum for $\mu$ there as well. In particular

$$
 K_p(\lambda)=K_p(\mu)+\mu T_{p,l}
 =2K_p(\mu)+K_{p-1}(\lambda)+p-1. \tag{1}
$$

The second equality follows by splitting the FS cost at the start of its cell into twice the previous level and the same level on one fewer peg. For $p=3$ check it directly. The identity with $\lambda$ replaced by $\mu$ holds as well, including $\mu=2$ where $K_p(1)=0$ and $K_p(2)=\binom p2$.

A replay of an edge word chooses a subsequence of its unordered pairs in order and realizes them as an essential path with new directions, disk assignments and endpoints allowed. Its score is $|W|+\mu j-|V|$ for a replay $V$ on $j$ disks. We always require $j$ at most the original active count on the arm, and write $B$ for the best such score. The empty replay is allowed.

**$Q_p(l)$.** Two paths start from the same board on $p=q+1$ pegs. The left avoids peg $P$ and the right avoids a distinct peg $Q$, in the sense of never touching them. The union of active sets has size $m$. Remove inactive disks when constructing each individual replay. The claim is

$$
 B_{\rm left}+B_{\rm right}\ \ge\ \lambda m-K_q(\lambda)-(q-1). \tag{2}
$$

The two useful single-arm bounds are
$$
 A_q(a)=\lambda a-\mu T_{q,l},\qquad
 D_q(b)=\lambda b-K_q(\mu)-(q-1).
$$
By (1) their sum is (2) when $a+b=m$. Also $A_q(a)=D_q(a)-K_{q-1}(\lambda)$.

## 2. A free arm, with an entire prefix forbidden

Assume $Q_d(l)$ and $\Gamma_d(t)\ge G_d(t)$ for all $t$. On an essential $d$-peg path on $a$ disks suppose an initial segment avoids a peg $U$. Then

$$
 B\ge A_d(a)
$$

**even if the replay must lie in the remaining suffix and use at most its active count.** The length term counts the entire word. This includes an empty prefix. For $d=2$ the result is direct since a prefix avoiding one peg is empty. $Q_3$ holds since each arm has at most one active disk and $\mu m\ge\lambda(m-1)$ for $m\le2$.

Here is the cut argument in detail. Maximize $r$ such that the smallest $r$ have moved on both sides of some cut **at or after** the prescribed boundary. If $r=a$ replay the right side and charge the left at least $\mu a-K_d(\mu)$, sufficient by (1). Otherwise take the earliest eligible cut, the later of the boundary and the last first move of the smallest $r$ (use the boundary for $r=0$).

* If disk $r+1$ has finished at that cut, use the cut with $\epsilon=0$. At the boundary the left side avoids $U$, and disk $r+1$ is now fixed on another peg as it moved in the prefix. At a strictly later cut the disk just moved for the first time had blocked its source throughout the past. Disk $r+1$ moved in that past and is fixed on a different peg. In either case these are distinct forbidden pegs for the two large projections.
* Otherwise disk $r+1$ has yet to move, by maximality. It cannot have a first and a last move separated by an eligible cut through just before the earliest last move of the smallest $r$ (use the end for $r=0$). If it moves once within this interval, set its move aside with $\epsilon=1$. If it starts after the interval, cut immediately **before** the earliest last move of the smallest $r$, with $\epsilon=0$. This is the reversed first case. The disk of that last move blocks its destination in the future, and disk $r+1$ is fixed on a different peg in the past. All replayed letters on the right, including any omitted central move used again, lie beyond the original boundary.

Set $R=r+\epsilon$. Count the $r$ small moves on each side by $S_i$. Read the arms outwards and let $W_i$ be the words on the $a-R$ larger disks. For a central move its endpoints are the two forbidden pegs. The larger disks have the same board on the two arms. Let $J_i=\mu j_i-|V_i|$ from (2) for $Q_d$. On either arm we can keep the small moves, substitute the replay and prepend the central move when present. Its disk is intermediate in size and stays on the forbidden peg. The larger moves have both endpoints clear of the small disks at the original times.

For the left arm this implies $S_L+\epsilon\ge\mu R-K_d(\mu)+J_L$. On the right actually use that replay. Its score in the entire word is
$$
 \mu R+J_R+S_L+|W_L|+|W_R|
 \ \ge\ A_d(a)+1-\epsilon
$$
by (1) and (2). The right arm together with its central move activates at least $R+j_R$ original disks in the allowed suffix.

**Use as preparation.** A legal prefix avoiding one peg, costing $c$ and activating $u$ new disks in addition to the $a$ disks active in the original path, gives score at least $A_d(a)+\lambda u-c$ on the original word. Existing disks may also move in this prefix. Several such preparations can be combined if their union avoids the same peg.

## 3. Implication for tower distance

Assume the free bound on $q=p-1$ pegs and $Q_p(l)$ at every $l\ge4$. The first failure of $\Gamma_p\ge G_p$ would have $T_{p,l}<n\le T_{p,l+1}$ for some $l\ge4$. Indeed two once-moving disks cannot use the same peg pair, giving $\max(n,2n-\binom p2)$ through $T_{p,4}=\binom{p+1}3$.

Apply the cut above with empty prefix to a shortest counterexample. A proper subpath cannot already cover every disk, hence $r<n$ and $m=n-R>0$. If one arm activates all $m$ larger disks, the free bound on that arm alone, losing at most $\mu$ by deleting a replay disk if necessary, suffices for (2) since $K_q(\mu)+q-1\ge\mu$. Otherwise (2) already gives $j_i<m$. Each substitution is therefore at a smaller disk count. Adding the two inequalities from minimality gives the lower bound

$$
 \lambda R-2K_p(\mu)-\epsilon+\lambda m-K_q(\lambda)-(q-1)
 =G_p(n)+1-\epsilon.
$$

This is a contradiction. The [same-size tower argument](README.md#essential-paths-at-the-same-disk-count) then gives $H_p=F_p$. Thus the family $Q_p$ suffices by induction on peg count, with no growing base search beyond the unordered-pair count.

We will use the following tower bound when the lower peg counts are available. On $q$ pegs any essential arm from a tower of $y$ disks scores at least $D_q(y)$. Before the bottom first moves, choose a shortest legal subsequence still clearing the same two pegs. Each target's largest visitor stays there from first arrival, since deleting later moves of that disk would otherwise shorten the subsequence. Group by increasing target bottoms as in the same-size argument. Start each group at its bottom's first departure. These starts are ordered, and every smaller disk of the group must still move for that bottom to arrive below it. Keep the final bottom move too. For group sizes $a_i$ this saves at least $\sum_i(F_{q-i+1}(a_i)-1)/2$ letters. Transferring the groups as towers in order is a clearing, so $\sum_i F_{q-i+1}(a_i)\ge (F_q(y)-1)/2$. With at most $q-2$ groups the saving is at least $(F_q(y)-2q+3)/4\ge G_q(y)-(q-1)$. Add $\mu y$ and use the support at $\mu$. Empty and single-disk cases are immediate.

## 4. Virtual towers on a common set of pegs

Consider two paths with a common starting board on a set $D$ of $d$ pegs. Other pegs may differ. On $D$, a disk active on just one path must remain fixed on the other. Allow each path a separate prefix using only $D$, ending at its starting board. For this purpose we may add disks to a path, subject to legality throughout the original path. The gain is $\lambda$ times the newly active count minus the prefix length. The two prefixes need not have common starting boards.

Write $V_d$ for the proposed assertion that the sum of gains can reach
$$
 K_d(\lambda)-\lambda z,
$$
where $z$ disks on $D$ move on both paths. Only the following cases are used as facts.

* If $\lambda z\ge K_d(\lambda)$ use no prefixes. This and the next case settle $d\le2$.
* If $z=0$, discard disks inactive on both. Each peg has just one owner, since a smaller disk inactive on the opposite arm would block any larger opposite disk. Order the pegs by increasing top disk, empty pegs last. Assign empty pegs either owner. At each peg with $i\ge2$ pegs remaining including itself, put a virtual tower on the **opposite** path. Place its ranks just below the actual top in size, above all earlier tops and virtual towers. On empty pegs use progressively larger ranks. The tower can remain stationary throughout the original path: all moves touching this peg are by smaller disks because the actual top was fixed there. On an empty peg the new tower is larger than all original disks.

  Going backwards from the original board on each path, process its towers from last to first. Move each tower just until its bottom first moves, using only its peg and the later pegs. All disks on the later pegs are larger, including previously processed towers. Reverse these operations for the prefix. For $i\ge3$ choose height $t=T_{i,l-1}$. The FS construction costs $(F_i(t)+1)/2$ through the bottom move. Its gain is exactly
  $$
   \lambda t-(F_i(t)+1)/2=2K_i(\mu)+i-1=K_i(\lambda)-K_{i-1}(\lambda).
  $$
  For $i=2$ use a single move. The gains telescope to $K_d(\lambda)$.
* The same construction works for an initial segment of the order by **exclusive** tops, up to the last top smaller than every shared disk. The virtual towers in this segment are smaller than all shared disks. If $e$ pegs remain, this suffices whenever $\lambda z\ge K_e(\lambda)$.

In particular $V_3$ is established when $z=0$, when $z\ge l-1$, or when $z>0$ and the smallest exclusive top precedes every shared disk. The [subsequent example](replay-layers.md#4-why-the-original-v3-is-false) rules out the unrestricted assertion.

## 5. Removing a tower on one arm

Here is the reduction that uses §4. Assume the smaller-peg free and tower bounds. Denote the exclusive sets by $X,Y$ and the common active set by $Z$. The left arm avoids $P$, the right avoids $Q$. The other $q-1$ pegs are exterior. All shared disks are exterior. If either exclusive set lies on one peg or is empty, use its tower bound and put all shared disks on the other arm.

Otherwise let $f$ be the smallest exterior exclusive disk, say in $X$ on $I$. Temporarily assume all shared disks are larger than $f$. On the right the $s$ disks smaller than $f$ start on $P$. All other active right disks are high and avoid $I$. Write $D$ for the $q-2$ exterior pegs other than $I$. All high disks start on $P$ or $D$. Shared disks start on $D$, since a larger disk on $I$ could not move on the right. We seek a preparation for the left using only $D$, of gain $g$, and a right replay such that
$$
 g+B_{\rm right}\ge D_q(y),\qquad y=|Y|. \tag{3}
$$
This suffices by §2 on the left. In (3) it is enough that the left is an arbitrary path compatible on $D$ with the right, with all shared disks on $D$ and all low disks right-exclusive. Disks outside $D$ on the left can be ignored for constructing prefixes on $D$. This more general formulation lets us recurse.

Choose the **largest** $b\le s$ such that all of the first $b$ low disks move at or after the first departure of disk $b$. For $s=0$ take $b=0$ and start at the beginning. Replay these $b$ disks from that departure. At least $E_q(b)=(F_q(b)-1)/2$ of their moves are omitted for $b>0$, by clearing the $b-1$ smaller disks from two pegs before departure. Use $E_q(0)=0$. Their contribution is at least
$$
 \mu b+E_q(b)\ge\lambda b-2K_q(\mu/2)-q.
$$
By (1) at $\mu$, this plus $D_{q-1}(y-b)$ suffices for (3). Every later replay of larger disks starts after the lower replay has begun.

**Case A.** If $b=s$, the high path is on $q-1$ pegs excluding $I$. Its part before the lower start avoids $P$. If $b<s$, some smaller disk stays fixed from the first departure of disk $b+1$ onwards, by maximality. Its peg $L$ differs from $P$. When $L=I$ we have the same situation: before that departure only high disks among the remaining disks can move and they avoid $P,I$. Afterwards all remaining moves avoid $I$. Take the part before that departure as the forbidden prefix.

In both versions the remaining path has $y-b+z$ active disks. Use $V_{q-2}$ on $D$ with the left and this entire remaining path. The right preparation and the forbidden prefix together avoid $P$. The suffix lemma gives $A_{q-1}(y-b+z)$ plus the right gain, with the replay starting late enough for the low disks. Adding the left gain gives at least $D_{q-1}(y-b)$, as required.

**Case B.** Suppose $b<s$ and $L\ne I$. Before the departure of disk $b+1$, the high word $U$ uses only $D$, since $P$ is blocked and $I$ forbidden. At the cut immediately before this departure, read $U$ backwards as a preparation for the left, keeping the original left-exclusive disks fixed. This is legal by the actual right path. The preparation adds $c$ active disks, namely the right-exclusive disks moved in $U$. Its gain is $\lambda c-|U|$.

Now discard the first $b$ low disks on the right and use only the suffix. This is a problem of type (3) on $q-1$ pegs, excluding $L$. Its $s-b$ remaining low disks still start on $P$, and high moves still avoid $I$. Its left path is the augmented left path. The new exterior set for preparation is $D\setminus\{L\}$. All shared disks there are high, since no low disk above $b$ has moved before the cut. Any disk on $L$ or $I$ cannot be shared because it cannot move on the right suffix. A disk active in $U$ and again on the suffix is now shared. The new right-exclusive count is precisely $y-b-c$, since every original exclusive high disk absent from the suffix has moved in $U$.

Applying (3) recursively yields $D_{q-1}(y-b-c)$. The $|U|$ unused right letters pay for the preparation. Its $\lambda c$ term restores $D_{q-1}(y-b)$. The new preparation precedes the reversed $U$ and still uses only $D$. This proves the reduction by descent. At $q=3$ Case B leaves only $P,I$ for the suffix and hence no active high disk. The remaining low tower has at most one disk, scoring at least $D_2$ directly.

Consequently for **six pegs and $z=0$**, the first call in Case A needs only $V_3$ with no shared disks. After any Case B all subsequent calls need at most $V_2$, including when shared disks have been created. For $p\ge7$ the first Case B can lead to an unresolved shared case of $V_{p-4}$.

## 6. Shared disks and the six-peg boundary

Two free bounds already give (2) if $\lambda z\ge K_{q-1}(\lambda)$. Below that threshold let $Z_0$ be the shared disks smaller than $f$. Let $H$ be the least cost to gather $Z_0$ on $I$ using just the $q-1$ exterior pegs, and $M_0$ their right move count. If $M_0\ge H$, put the reverse gathering before the original left path and drop $Z_0$ on the right. This is legal since every other exterior disk is larger. In §5 the later preparations use only $D$ and leave the gathered disks on $I$. The cost $H$ is paid by the discarded letters. In particular $|Z_0|\le1$ always passes this test. The shared count in the first use of §4 is now $z'=z-|Z_0|$.

For $p=6$ the proposed inequality is
$$
 B_L+B_R\ge\lambda\left(m-\binom{l+1}3-l+1\right)-2.
$$
Here $K_4(\lambda)=\lambda(\binom l2+1)-2$. Subject to the lower-peg assumptions, a remaining failure must therefore have $1\le z\le\binom l2$, neither exclusive group a tower, and at least one of the following obstructions.

1. $M_0<H$ (in particular $|Z_0|\ge2$).
2. After the gathering reduction, Case A needs $V_3$ with $1\le z'\le l-2$ and no exclusive disk on the three pegs smaller than every remaining shared disk.

These are necessary filters. The argument does not exhibit a failing path. At $l=4$ the outer overlap range is 1 through 6 and the inner range 1 through 2. A disk count or level cutoff for all the remaining cases does not follow.

The [checker](../../checks/verify-general-replay.py) tests scalar formulas for 3–40 pegs at levels 4–80, 48,572 cuts and 144 direct suffix score bounds on three pegs. Of 8,239 sampled tower cuts including recursive calls, 1,056 used Case B and 106 of those created a new overlap. These tests check finite instances of the bookkeeping. The universal claims rely on the manuscript arguments.
