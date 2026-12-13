# Replaying subsequences across two cuts on five pegs

**Formal status.** The [Lean proof](../../lean/HanoiReplayFiveExact.lean) establishes both five-peg conclusions for every applicable disk count. [The proof guide](five-exact.md) explains how to check it. Lean uses the uncapped two-arm inequality described in §2. The manuscript also discusses the stronger cap in §1 and an alternative same-size argument. Those details and the exposition warrant separate review.

[Japanese version](../grosu-replay.md) · [Tests](../../checks/verify-grosu-replay.py) · [Earlier, capped formulation](grosu-subwords.md)

The [general-peg extension](general-peg-replay.md) introduces a stronger auxiliary statement about virtual towers. The [counterexample to unrestricted V3](replay-layers.md#4-why-the-original-v3-is-false) concerns that extension. The five-peg construction in §§7–8 below uses a separate gathering argument.

## 1. Scores and the proposed intermediate statement Q

A path is essential if it moves every disk at least once. Endpoints are free unless specified. Write $F_p$ for the Frame–Stewart number, $H_p$ for tower distance and $\Gamma_p$ for essential distance. We use [Grosu, Theorems 4–5 and Conjecture 6](https://arxiv.org/pdf/1508.04272) and the four-peg tower theorem of Bousch. Thus

$$
 G_3(n)=\Gamma_3(n)=1+2^{n-2}\quad(n\ge2),\qquad
 G_4(n)=\Gamma_4(n)=(F_4(n)+7)/4\quad(n\ge3).
$$

Below these ranges use $G_p(n)=n$. On four pegs the cost of clearing a tower of $b$ disks from its peg and one other is $e_4(b)=(F_4(b+1)-1)/2$, by reflection about a new bottom move. On three pegs the analogous value is $2^b-1$.

Use $T_i=\binom{i+2}3,\ U_i=\binom{i+1}2$. Throughout fix an integer $l\ge4$ and put

$$
 \mu=2^{l-3},\quad \lambda=2\mu,\quad u=U_{l-1},\quad v=U_l,\quad
 w=U_{l-2}+1=u-l+2,\quad v+w=2u+2 .
$$

A word lists the unordered endpoint pairs of moves in order. A replay chooses a subsequence and any legal essential path using exactly these pairs in that order, with arbitrary disk assignments, directions and starting positions. For a word $W$ on $p$ pegs let

$$
 J_p(W)=\max_V(\mu j-|V|),\qquad B_p(W)=|W|+J_p(W).
$$

Here $j$ is the number of disks of the replay $V$ and the empty replay is allowed. **There is no cap on $j$ in this definition.** The proof will explicitly bound sizes when a replay is substituted into an induction. Reversal preserves the scores. We may delete letters at will before constructing a replay. Each deleted letter still contributes one to $B_p$. Relabelling pegs in only part of a word would require justification and is avoided below.

**Q.** Take two legal paths out of a common five-peg board on $m$ disks, covering every disk between them. No move on the first touches $P$, and none on the second touches $Q$, for two distinct pegs $P,Q$. Each arm becomes a four-peg path on removing the disks inactive on it. Write $W_1,W_2$ for their words. There are replays on at most the respective numbers of active disks such that

$$
 \sum_{i=1}^2 (|W_i|+\mu j_i-|V_i|)
 \ \ge\ \lambda(m-u-1)-1. \tag{Q}
$$

For $m=0$ the assertion is immediate. A convenient pair of prices adding to the right side for arguments summing to $m$ is

$$
 A(a)=\lambda a-\mu v,\qquad D(b)=\lambda b-\mu w-1.
$$

We give a proposed proof of Q below. All lower bounds for $B_p$ refer to witnessed scores. In particular the replay size in (Q) will follow from the constructions.

## 2. Common cut and the implication

Here is the [common cut](grosu-switch.md) in the form used twice below. In an essential path on $n>0$ disks maximize $r$ such that at a cut the smallest $r$ disks have all moved on both sides. If $r=n$, just keep this cut. If $r=0$, the smallest disk has a unique move. Set that move aside. Otherwise, for $0<r<n$, let $a$ be the latest first move and $b$ the earliest last move of the smallest $r$. Then $a<b$. Disk $r+1$ cannot have moves on both sides of any cut from just after $a$ through just before $b$. Up to reversal it either finishes before $a$, or moves just once between $a,b$.

In the first case cut just after $a$ and put $\epsilon=0$. The disk moved at $a$ previously blocked its source peg. Disk $r+1$ is now fixed on a different peg since it moved while that source was blocked. In the single-move case, including $r=0$, omit that move and put $\epsilon=1$. Use its two endpoints as blocked pegs. Set $R=r+\epsilon$. Reading both arms outwards, the $m=n-R$ disks above $R$ have a common board. Their moves on each arm avoid the corresponding blocked peg, different on opposite arms. The $r$ small disks all move on each arm.

Let $S_i$ count small moves and $W_i$ record the large moves. A replay on $j$ disks can be substituted for the large moves on one arm, retaining all small moves. Both endpoints of each replayed edge are clear of the smaller disks at the original time. For $\epsilon=1$ prepend the omitted move in the outward direction, with its disk between the two size classes. It ends on the forbidden peg and stays there. The two endpoints are initially clear of the small disks. This gives an essential path on $R+j$ disks of cost $S_i+\epsilon+|V|$. The two substitutions may have different starting boards.

For the five-peg application put $G(n)=n$ for $n\le3$, otherwise $G(n)=(F_5(n)+9)/4$. Through 20 the inequality $\Gamma_5(n)\ge G(n)$ follows from $\max(n,2n-10)$: two disks moving once cannot use the same unordered pair, since the smaller blocks one endpoint at the other's move. Assume a first failure on a shortest path, $T_l<n\le T_{l+1}$, so $l\ge4$. A proper subpath cannot cover every disk, hence $r<n$ and $m>0$. Indeed if $m=0$, either arm together with the omitted central move already covers all disks. The FS increments give, with $C=G(T_{l-1})-\mu T_{l-1}$,

$$
 G(t)\ge C+\mu t,\qquad G(n)=2C+\lambda n-\lambda(u+1)-2.
$$

We can require $j_i<m$. Indeed, if neither arm moves all $m$, this follows from Q. Otherwise apply the free-arm lemma of §4 to the arm moving all $m$. Delete one replay disk if necessary, losing at most $\mu$ in score. This alone suffices since $A(m)-\mu\ge\lambda(m-u-1)-1$. Use the empty replay on the other arm.

Minimality gives $S_i+\epsilon\ge C+\mu R+\mu j_i-|V_i|$. Adding, the original length is at least

$$
 2C+\lambda R-\epsilon+\lambda(m-u-1)-1
 =G(n)+1-\epsilon\ge G(n).
$$

This would prove the desired lower bound. The [same-size argument](README.md#essential-paths-at-the-same-disk-count) gives $H_5(n)\ge4\Gamma_5(n)-9$, hence $H_5(n)=F_5(n)$ for $n\ge4$, with the smaller cases immediate. For clarity, in a shortest tower evacuation on $n-1$ disks a largest visitor to each target stays at its first arrival. Group by increasing final bottoms. Each group starts replay at its own bottom's first departure. Smaller groups are already replaying then. Each group member still moves because the final bottom must arrive below it. The deleted prefixes cost at least $\sum_i(H_{6-i}(s_i)-1)/2$ for group sizes $s_i$, since larger groups avoid earlier targets. Transferring groups as towers to successive targets gives $E\le\sum_i H_{6-i}(s_i)$ for the evacuation length $E$. With at most three groups, appending one new bottom move gives $\Gamma_5(n)\le (E+5)/2$. Reflection gives $H_5(n)=2E+1$.

### Lean proof by induction on the slope

[HanoiReplay](../../lean/HanoiReplay.lean) proves the substitution lemma. [HanoiReplayCut](../../lean/HanoiReplayCut.lean) includes a central move in both outward paths when needed. The resulting lengths sum to at most the original length plus one.

In [HanoiReplaySupport](../../lean/HanoiReplaySupport.lean), suppose every essential path of length $L$ on $n$ disks satisfies $\mu n\le L+K$. If the two-arm price is at least $2\mu m-D$, applying the old line to both substituted paths gives

$$
2\mu n\le L + 2K + D + 1.
$$

This works for every replay size because the old line already holds for **all** disk counts. Thus the Lean hypothesis `QFive` drops the cap on replay size from §1. Starting at $\mu=2$, $K=10$, take $D=2\mu(U_{l-1}+1)+1$ at $l=4,5,\ldots$. [HanoiReplayFive](../../lean/HanoiReplayFive.lean) proves the exact constants and the conditional theorems `QFive.grosu` and `QFive.frame_stewart`. The latter uses [propagation from the next level](../../lean/HanoiPropagation.lean). Neither theorem assumes a four-peg distance formula or any finite search result. [The final file](../../lean/HanoiReplayFiveExact.lean) supplies `qFive : QFive` to both theorems.

### What the four-peg proof settles

[Selection and peg removal](../../lean/HanoiReplaySelect.lean) let us restrict an arm to its active disks. On [three pegs](../../lean/HanoiReplayThree.lean) each projected arm at the next cut has at most one active disk. Keeping the right replay proves the first-letter estimate. When that arm would use the first letter, at most two disks are active in total. [The tower argument](../../lean/HanoiReplayTower.lean) saves a prefix before the first move of the second-largest disk. [Combining two such arms](../../lean/HanoiReplayFour.lean) yields `pairFour`. The [exact four-peg theorems](../../lean/HanoiReplayFourExact.lean) then follow by slope induction and propagation.

On five pegs, let $x,y$ count disks exclusive to either arm and $z$ shared disks, with $m=x+y+z$. Write $w=U_{l-2}+1$. [RemainingFive.sufficesForQ](../../lean/HanoiReplayFiveCases.lean) reduces the Lean goal to cases satisfying all four inequalities

$$
z\le l-2,\qquad m>2(U_{l-1}+1)+z,\qquad x>w+z,\qquad y>w+z.
$$

Indeed one may use the free four-peg price on both arms, retain both arms in full, or combine a free price with the full opposite arm. These restrictions are on a possible failure of the **auxiliary price**. They do not bound the size of a tower counterexample.

### Reduction to the right arm

The [tower proof](../../lean/HanoiReplayClip.lean) gives the price $D$ for an ordinary tower. Thus either exclusive group starting on one peg suffices. In [the remaining geometry](../../lean/HanoiReplayGeometry.lean), orient the arms as in §7, with the first exterior exclusive disks $f<g$. Every exterior left-only disk below $g$ starts on the peg of $f$. A second blocker would give a tower replay on the right.

Let $y$ be the number of right-only disks. [RightPrice](../../lean/HanoiReplayBalance.lean) asks for the following right-hand score in this orientation.

| Position of the shared disks | Sufficient score on the right |
| --- | --- |
| Some shared disk is larger than $f$ | $D(y)$ |
| All shared disks are smaller than $f$ | $D(y-1)+1+H$, where $H$ is the minimum gathering cost onto the peg of $f$ using the three exterior pegs. |

The [prefix estimate](../../lean/HanoiReplayPrefix.lean) and [legal preparation](../../lean/HanoiReplayGather.lean) prove that the second row suffices. The preparation consists of a single edge and the reversal of a gathering of length $H<2^z$. The replay uses only letters of the original left path. This gives the left score $A(x+z+1)-H-1$. The two scores therefore cover (Q). [Recovering the gathering cost](../../lean/HanoiReplayRecover.lean) and [projecting the observation](../../lean/HanoiReplayFocus.lean) reduce both rows to the following sufficient condition.

### The single-path estimate

[MixedPrice](../../lean/HanoiReplayMixed.lean) concerns one essential path on four usable pegs. Lean retains a fifth, unused peg to preserve the original labels. There is a rank threshold above which disks cannot use $I$. The low disks start on $P$ except for a designated set of $b\le2$ additional disks. At the first high move, each additional disk must either be off $I$ or have visited $P$ by then. One exception is permitted when a larger additional disk meets that condition.

Write $n$ for the number of disks including the additional ones. The score required on that path is

$$
 B_4(W)\ge D(n-b-1)+1+\min(\mu b,2\mu-1).
$$

The cap uses $H<2^z\le2\mu$. Lean proves [`ObservationPrice → MixedPrice`](../../lean/HanoiReplayEarly.lean), then `MixedPrice → RightPrice → QFive` and both all-size conclusions. [The general case](../../lean/HanoiReplayRegular.lean) uses the three-peg estimate. With one or two high disks the reduction uses [the clearing estimate](../../lean/HanoiReplayObservation.lean) from (7) in §5, including its strengthened and disjoint versions. [The proof of `observation_price`](../../lean/HanoiReplayRoute.lean) covers those cases.

## 3. Three pegs

The proof only needs scores. One cannot in general extract a shortest transfer on the original pairs. For example a path restricted to two edges can move all three disks, whereas a three-move essential path on three disks needs three different edges.

**First-letter lemma.** For any three-peg essential path on $t$ disks we can obtain

$$
 B_3(W)\ge\lambda t-\mu l \tag{2}
$$

with at most $t$ replay disks. If $t\ge2$ we can even forbid the first letter in the replay while still counting it in $|W|$.

For $t\le l-1$ drop the first move and keep the projection on the at least $t-1$ disks still moving. For $t\ge l$ use $2^{t-3}\ge\mu(t-l+1)$. If every disk still moves in the suffix, take an occurrence of the largest move there. The other disks form a tower. On one side its bottom moves, requiring a transfer of the top $t-2$ disks. Project that entire suffix onto the largest $t-1$ disks. The discarded smallest disk contributes at least $2^{t-3}$ moves: on a three-peg transfer of $b$ disks the smallest moves at least $2^{b-1}$ times by induction at a largest departure and arrival.

If the first disk moved is lost, at most one larger disk exists, since all larger disks must subsequently move without its destination on just two pegs. If the lost disk was largest, the remaining $t-1$ start the suffix as a tower. Before its bottom moves the top $t-2$ transfer. Otherwise the $t-2$ smaller disks start on the unused peg, and before the unique larger disk moves they must all transfer to the peg blocked by the lost disk. In either case, in the suffix start replay at the first departure of the bottom of the transferring $t-2$. They all move from then on because they must complete the transfer, and the remaining larger disk still moves. The unused prefix including the first letter has length at least $1+(2^{t-3}-1)$. This proves (2). For $t=0,1$ without the restriction it is immediate.

**Tower price.** For $t$ disks initially a tower, we obtain $B_3(W)\ge\lambda t-\mu(l-2)-1$. For $t\ge2$ retain all $t$ starting at the first departure of the bottom of the top $t-1$ during their transfer before the largest move. This saves at least $2^{t-2}-1$ letters. Use $2^{t-2}\ge\mu(t-l+2)$. The same argument works if only the $t-1$ disks start as a tower and the remaining disk starts off the tower and moves onto its peg, forcing that transfer. The cases $t=0,1$ follow directly.

**Two arms on three pegs each.** On a common four-peg board let the two arms avoid different pegs and cover $m$ disks. Then

$$
 B_3(W_1)+B_3(W_2)\ge\lambda(m-l+1)-1. \tag{3}
$$

If any disk moves on both arms, sum (2) using at least $m+1$ active occurrences. Otherwise no exterior peg (one of the two pegs neither blocked) holds disks active on different arms, since the smaller would obstruct the larger on its arm. If either group is a tower, use the tower price on it and (2) on the other. Else take the smallest exterior disk, say active on the first arm. On the second arm all disks larger than it have just two pegs, so at most one such disk moves. There is one on the other exterior peg. Its move onto the special peg holding the rest forces their transfer. Apply the second version of the tower price. The replay counts are bounded by the individual active counts.

## 4. Free four-peg price, including a prefixed word

For any four-peg essential path on $a$ disks we claim $B_4(W)\ge A(a)$, using at most $a$ disks. If all disks move on both sides of some cut, keep one side and charge $G_4(a)$ to the other. This suffices since

$$
 G_4(t)\ge 2+\mu(t-u+l-2). \tag{4}
$$

Otherwise use §2 on four pegs. Apart from the empty case, write $a=R+m$. Let $W_X,W_Y$ denote the three-peg words of the two large projections, and let the witnessed scores from (3) be $J_X,J_Y$ after removing their length terms. Choose **either** arm $X$ for the replay. Keep all its small moves, the central move if present, and its three-peg replay. This activates $R+j_X\le a$ disks. With $S_Y$ the small moves on the other arm, the resulting score is at least

$$
 \mu R+J_X+|W_X|+|W_Y|+S_Y.
$$

The parallel substitution on $Y$ and (4) give $S_Y+\epsilon\ge 2+\mu(R-u+l-2)+J_Y$. Adding and using (3) gives at least $A(a)+1-\epsilon$. The empty case is immediate.

**Extension rule.** Suppose a legal prefix can be put before $W$ so that the augmented four-peg path activates $a+1$ disks. The prefix moves the new disk once and uses at most $z\le l-2$ of the $a$ original moving disks. We can bound

$$
 B_4(W)\ge A(a+1)-|\text{prefix}| \tag{5}
$$

with a replay of at most $a$ disks. For $a\le v-2$ just keep $W$. Otherwise apply the preceding argument to the augmented word choosing the replay side away from the prefix, provided the cut lies at or after the prefix and any omitted central move lies in $W$. The replay cannot use the new disk as an active disk: the original prefix is absent and the active count on the chosen arm including its central move is at most $a$. An all-disks double cut is impossible since the new disk moves only once.

If the cut or the omitted move is inside the prefix, every one of the $R$ smallest has moved there. At least $a-z$ original disks above $R$ move in $W$, avoiding a common peg. Thus $|W|\ge G_3(a-z)\ge A(a+1)$. At $a=v-1$ this follows from $1+2^{u-1}\ge 2^{l-3}v$ for $l\ge4$ (starts at $33\ge20$ and the exponential term grows by $2^l$ per level). Each next increment is at least $\lambda$. Use the empty replay. Reversal allows the same rule at the other end.

## 5. Clipping a tower and a board with additional disks

The following facts will also be used with a virtual final bottom move. All the replays described here use original edges in their original order.

Write $E(a)=e_4(a-1)$ for $a\ge1$, $E(0)=0$, and $L(k)=2^{k-1}-1$ for $k\ge1$, $L(0)=0$. By the supports of $F_4$ and powers of two,

$$
 E(a)\ge\mu(a-w+l-2),\qquad
 L(k)\ge\mu(k-l+3)-1,\qquad
 E(a)+L(k)\ge\mu(a+k+1-w)-1. \tag{6}
$$

For an ordinary tower of $y$ active disks we have $B_4\ge D(y)$. Stop at the first bottom move. In the preceding clearing take a shortest legal subsequence still clearing the same two pegs. Each destination's largest visitor can remain there from first arrival. As in §2 split the $y-1$ disks into at most two consecutive groups of sizes $a,k$ by increasing final bottoms. Start retaining each group's moves from its own bottom's first departure. No larger-group move is retained before that of the smaller group. This deletes at least $E(a)+L(k)$ moves and activates all $y$ including the original bottom. Apply (6). For $y=0,1$ the bound holds directly.

### A clearing with an intermediate observation

Use pegs $P,I,B,C$. There are $s$ ordinary disks starting on $P$ and $b$ additional disks. At a time $\tau$ all these disks are on $I,P$ and each additional disk has been on $P$ by then. At a later observation $\rho$ the disks are on $I,B$. Append a new largest move on $P,C$. If $M$ counts this move and all moves of the $s+b$ disks up to $\rho$, then

$$
 M+J_4\ge D(s+1)+\mu b. \tag{7}
$$

Moreover, if $b=1$ and there is another disk smaller than the additional one on $I$ at $\tau$, we can gain a further $\mu$ in (7), counting the moves of this other disk as well. This last disk need never have visited $P$. It is on $I,B$ at $\rho$. The replay uses at most the number of disks under consideration, including the appended one.

Here and below, deleting a prefix for a group means starting it at its actual board just before the first retained move, and keeping its subsequent moves. A group of larger disks so started cannot obstruct the earlier moves of the smaller ones.

**Proof of (7).** First ignore the optional other disk, denoted by $e$. A visit to a target is called relevant if the disk has already been on $P$. This includes all target visits by ordinary disks. We need a replay of all $s+b+1$ disks with at least $\mu(s+1-w)-1$ moves omitted. The case $s+b=0$ is immediate.

Let $m$ be the largest of the $s+b$. If it has a relevant visit to $I$ by $\tau$, start the whole group at its first departure from $P$. This omits at least $E(s)$ moves, since all but at most one ordinary disk had to clear two pegs. Every smaller disk moves after this start. A stationary one would be off $P$ at the departure and off $I$ at the arrival, impossible at $\tau$. The same argument activates $e$ in the strengthened case. Apply (6) with $k=0$.

Otherwise $m$ is on $P$ at $\tau$. After $\tau$ keep it at the first of $I,B$ it reaches, say $R_0$. Denote the other target by $L_0$. This change deletes only later moves of $m$ and preserves all smaller moves. Let $d$ be the largest disk below $m$ with a relevant visit to $L_0$ by $\rho$, or take the lower group empty if absent. The lower group consists of the disks through $d$ and contains $a$ ordinary disks. The upper group contains the remaining $s-a$ ordinary disks.

Start the lower group at the first departure of $d$ from $P$, which costs at least $E(a)$ omitted moves. Start the upper group at the first departure of $m$ from $P$ **after** $\tau$. The lower start precedes the upper start, since if $d$ has not already departed it is on $P$ at $\tau$ above $m$. All smaller disks of the lower group must move after its start:

* If the start precedes $\tau$, a stationary smaller disk must be on $I$ at $\tau$ since it cannot be on $P$ at the start. Either $d$ visits $I$ after the start ($L_0=I$), or $m$ does so after $\tau$ ($R_0=I$).
* Otherwise $d$ and $m$ visit the two targets after the lower start. A stationary smaller disk could be on neither at $\rho$.

All upper disks end on $R_0$ as they have already been on $P$ and cannot visit $L_0$ after $\tau$. Thus they all move from the upper start onwards. Before that start the ordinary upper disks below $m$ have avoided $L_0$ and at the start are stacked on the only remaining peg other than $P$, the destination of the move, and $L_0$. If the first departure goes to a non-target this still holds. Their transfer on three pegs omits at least $L(s-a)$ moves. This proves (7) by (6).

For the strengthening take $b=1$, calling its disk $z$. If $e$ is smaller than an existing $d$, retain its moves from the lower start. The same stationary-disk argument works as $e$ is on $I$ at $\tau$ and ends on a target. The following covers all possibilities including a missing $d$.

* If $R_0=B$ and $z$ is upper, all upper disks are on $P$ at $\tau$. Indeed none can then be on $I=L_0$. They avoid $I$ from then on. Count $L(s-a+1)$ instead of $L(s-a)$ by the three-peg transfer after $\tau$, and apply (6) with $k=s-a+1$. This already gains $\mu$, with no need to retain $e$. If $z$ is lower then $e<z\le d$.
* If $R_0=I$ and $d$ exists, then either $d=z$ or, when $d<z$, the ordinary disk $d$ has to leave $P$ before $z$ visits it by $\tau$. Thus in the only remaining case $d<e<z$ the lower start precedes $\tau$. Disk $e$ must move off $I$ after $\tau$ for $m$. The exact starting time and size order are given below.
* If $R_0=I$ and $d$ is absent, include $e$ from the upper start if it moves from then on. Otherwise it is on $B$ throughout that last part. Use one move onto $B$ from its history after $\tau$ and before the upper start, treating it as a new smallest disk. It never obstructs the retained upper moves which avoid $B$, or the appended move.

To settle the intervening-rank issue in the second item, $d<e<z$ implies that $e$ is larger than the entire lower group. If $e$ moves from the upper start onwards, start it with the upper group and use its actual moves. If not, it stays on $B$ there. Between $\tau$ and the upper start it must move from $I$ to $B$. During this interval all upper disks other than $e$ avoid $B$. To replay $e$ without moving the omitted upper disks, rank it **immediately above the lower group** and below all the upper disks. Start it with the lower group. Its retained moves are legal relative to the lower group, and no larger disk moves until the upper start. Once the upper group moves, $e$ is fixed on $B$. This completes the strengthening. The reordering changes no letters.

There is also a version where the pair of allowed pegs at $\rho$ is disjoint from $I,P$. Append the edge clearing $P,I$. Use exactly the same choice of $m$ and the two final targets $R_0,L_0$. The early case where $m$ visited $I$ by $\tau$ is unchanged. In the other case, when the lower start precedes $\tau$, a stationary smaller disk is impossible simply by disjointness of the observations. The ordinary upper disks still avoid $L_0$ throughout. For the strengthening use the argument for $R_0=I$ above, with disjointness forcing $e$ off $I$ in place of the arrival of $m$. With no lower group, $e$ stationary from the upper start can only be on $L_0$ by the arrival of $m$. Thus the single-move replay before that start still works.

## 6. A tower below a three-peg path

Use four pegs $P,I,J,T$. There are $s$ low disks initially on $P$, and $h\ge1$ high disks all larger than the low disks. All move. The high disks use only $P,J,T$. Write $y=s+h$. Group their moves into runs of an identical unordered edge, ignoring intervening low moves. For $h\ge2$ there are at least $1+2^{h-2}$ runs. Indeed each run moves one disk. Compressing it to one move and permuting its two pegs in the future of the **high projection only** in the even case gives a legal essential path. This count is the only use of such relabelling. It is never used to extract a subsequence.

Call the first high move time $\tau$. Assume first that $h\ge2$. Optionally include $b$ additional disks, smaller than every high disk. At $\tau$ each must be on the unused peg among $P,J,T$, or on $I$ having already been on $P$. The goal for this projected arm, including the additional moves, is

$$
 B_4\ge D(y-1)+1+\mu b. \tag{8}
$$

When $b=1$ and another disk $e$ below this additional disk is on $I$ at $\tau$, include its moves as well and increase the bound by $\mu$. It is assumed to be smaller than the high disks. All bounds use at most the number of disks included.

If the first edge is $JT$ and there are only two runs, $h=2$. At the first edge all low and additional disks are on $I,P$ having visited $P$. At the first edge of the second run they clear $P$ and its other endpoint. Apply (7) with this second edge as the appended move. Count the first high move separately. This proves both versions.

In the remaining cases choose the first high event, and then the first event in every subsequent run up to the last. At these events all low and additional disks are on $I$ or the current unused peg. If the first edge is $JT$ we have at least two events after the first. Otherwise we have at least two events including the first. Let $q$ be the largest low or additional disk visiting $I$ from the first event through the last, inclusive. Take the lower group through $q$ empty if there is no such disk. Say this group contains $a$ low and $c$ additional disks. The $k=s-a+b-c$ remaining disks avoid $I$ on this interval. They transfer together from the unused peg to the next at each change, on three pegs. Project them and the high disks from the first event through the last. If the last run contains further moves they are unnecessary. Every high disk moves in this projection as a run moves only one disk. Its first letter is a high move.

Here are the lower group's starting time and the justification that it can be replayed.

* If $q$ is on $I$ at the first event, start at its first departure from $P$. If $q$ is on $P$ at the first event, use its first departure from $P$ at or after that event. This precedes the next run since that run touches $P$. If the first event touches $P$ and $q$ is on the unused peg, start at the first event itself. In every case at least $E(a)$ earlier moves of low disks in the group can be discarded. In the last case the ordinary disks below $q$ have cleared two pegs by that event.
* Every smaller disk of the group moves from this start onwards. If $q$ was already on $I$ at the first event, a stationary smaller disk would have to be on $I$ by the distinct unused pegs and could not have let $q$ arrive there. If $q$ was on $P$, use the next two runs for the same argument. If it was on the unused peg distinct from $P$, use the first two runs. The later arrival of $q$ on $I$ prevents stationarity. In the first case $q$ itself moves by its departure, in the other two it has to reach $I$.

Apply (2) to the three-peg projection of $t=k+h$ disks, forbidding its first letter. In the case $q$ is on $P$ at the first event the lower replay can start late. Before $q$ leaves $P$ no larger member of the $k$ can move, and the high moves still in the first run may be omitted. In this case use the **last** move in that run before $q$ leaves $P$ as the first letter of the three-peg projection. This keeps the unique disk of the first run and all replayed letters occur after the lower start. All $k$ are still on $P$ at that letter. For the other cases use the original first event. Consequently the replay on $t$ disks or fewer fits above the lower group, which follows the original path. The score is at least

$$
 \mu(a+c)+E(a)+\lambda t-\mu l
 \ \ge\ D(y-1)+1+\mu c+\lambda(b-c). \tag{9}
$$

Here $w=u-l+2$ and (6) give the last inequality directly. Empty lower groups use $E(0)=0$. This proves (8). When $b=1,c=0$ the stronger bound follows directly. When $b=c=1$, include $e$ from the lower start. It is smaller than $q$ and must also move by the same stationary-disk argument.

### A single high disk

For $h=1$ any high edge incident with $P$ gives the tower price $D(s+1)$ directly by appending it to the preceding low moves as a new bottom. Otherwise let the first high edge be $JT$. If the low bottom has yet to move, apply (7) at this observation and its later first move, using $s-1$ ordinary disks. Additional disks satisfying the preceding condition have been on $P$ and are smaller than that bottom, as it has not moved. The separate high move gives (8) with its strengthening. With no low disks, (8) for $b=0$ is immediate and the stronger estimate $B_4\ge D(1)$ holds.

If the bottom has moved before $JT$, we claim the full price $D(s+1)$ on just these $s+1$ disks. Let its first departure be from $P$. If it goes to $I$, the other $s-1$ are on $J,T$ then and all move again by $JT$. Keep the bottom as a single move onto $I$, retaining just the smaller subsequent moves up to $JT$. Before $JT$ they are on $I,P$ and we can append $JT$ as a new largest move. At least $E(s)$ moves were dropped, sufficient by (6).

If the departure goes to $J$ or $T$, the $s-1$ smaller disks are then on $I$ and the other peg, and at $JT$ are on $I,P$. Let $q$ be the largest of them ever to visit $I$ through this last observation, and let $a$ be the size of the lower group through $q$ (zero if absent). Start this group at the first departure of $q$. Every smaller disk must move after that start, since the two observations have only $I$ in common and $q$ visits it. The other $k=s-1-a$ disks avoid $I$ and have transferred as a tower on three pegs before the bottom's departure. Start them at that departure. They all move again by $JT$. Replay the bottom's departure **in reverse direction**, so it ends on $P$ and may stay there. Keep the smaller moves and append $JT$ as before. We have deleted at least $E(a)+2^k-1\ge\mu(s+1-w)-1$ by $2^k\ge\mu(k-l+4)$. This proves the full price.

## 7. Combining the two arms

We adapt the geometry of [the earlier switch argument, §§3 and 8](grosu-switch.md) to the scores. Write $X,Y,Z$ for disks moving only on the left, only on the right and on both arms, with sizes $x,y,z$. The left avoids $P$, the right avoids $Q$. Call the other three pegs exterior. Disks of $X$ are on $Q$ and the exterior pegs at the common board. Disks of $Y$ are on $P$ and the exterior pegs. No exterior peg holds both an $X$ and a $Y$, as the smaller would block the larger on its active arm. All $Z$ are exterior.

If $z\ge l-1$, summing the free prices of §4 suffices, as $v-u-1=l-1$. Otherwise $z\le l-2$. If either exclusive group is a tower or empty use its tower price on that arm and the free price on the opposite arm, assigning all shared disks to the latter.

Otherwise let $f$ be the smallest exterior exclusive disk, say from $X$ on $I$. Write $g$ for the smallest exterior $Y$, on $T$, and $J$ for the remaining exterior peg. On the right the $s$ disks in $Y$ smaller than $f$ start on $P$, and the $h=y-s\ge1$ larger ones avoid $I$ and use only $P,J,T$. The latter include $g$.

If any shared disk is larger than $f$, add it to these high disks and apply (8) with $b=0$ to get at least $D(y)+1$ on the right. If the single-high full-price alternative applies to $Y$, use it directly. If an $X$ on $J$ is smaller than $g$, all disks of $Y$ at least as large as $g$ have only two pegs on the right. Thus only $g$ is in this class and its move from $T$ onto $P$ clears both pegs of the other $y-1$ originally on $P$. Reverse the direction of that edge for a tower replay. In all these cases the free price on $x+z$ completes the proof.

Now every shared disk is smaller than $f$. Let $H$ be the minimum gathering cost of the initial $Z$ onto $I$ using just $I,J,T$. Recursion on the largest gives $H\le2^z-1$. Prepend to the left arm a move of $g$ from $J$ to $T$ and the reversal of this gathering. At the original common board no smaller $X$ is on $J$ and all exterior $X$ are larger than $Z$. The construction is legal: start with $X$ as at the common board, $Z$ on $I$ and $g$ on $J$, omitting all other $Y$. If there are larger disks on $J$ they can support $g$. It then remains on $T$ throughout the original arm. By (5) the original left score is at least

$$
 A(x+z+1)-H-1.
$$

On the right (8) without any selected disks gives $D(y-1)+1$ plus every omitted shared move. Together these pay (Q) if the shared moves cost at least $H$.

## 8. Recovering the gathering cost

At the first high event on the right, every shared disk is on $I$ or on the unused peg of $P,J,T$. Select up to two shared disks which are on the unused peg or have visited $P$ by then. If there are none, the shared disks have already gathered on $I$ without using $P$, sufficient by §7. With two available use (8) to gain $2\mu=\lambda>H$. In the one-high case requiring (8), the low bottom has not moved by this event, so (7) applies including its disjoint-target version.

Suppose exactly one disk qualifies. The gain $\mu$ suffices for $z\le l-3$. For $z=l-2$, if any other shared disk is smaller, it is on $I$ at the event. Use the strengthening of (8) to gain $2\mu$. Otherwise the selected disk is the smallest shared disk. The others have gathered on $I$ using only the three exterior pegs by this event. Their moves were omitted from (8). If $H'$ is their minimum gathering cost, reinserting the smallest disk takes at most one move per step of a shortest gathering, to the unused peg, and one final move. Hence

$$
 H\le 2H'+1\le H'+2^{z-1}=H'+\mu .
$$

This supplies the entire difference. Every replay on the right has used only as many disks as were in its projection. On the left the extra disk of the prefix never counts in the replay. This concludes the proposed proof of (Q).

## Review and reproduction

Run `python checks/verify-grosu-replay.py` from the repository root. The tests are separate from the claimed deductions for arbitrary lengths. The most delicate points to audit are the staggered starts in (7), the extra disk in that lemma, and the three-peg projection in (9). The Python 3.10 run checks 36,452 three-peg essential paths (2–5 disks through eight moves with the smallest disk initially on peg 0), 20,802 sampled intermediate clearings, 5,145 repeated-change examples and 2,337 free-arm tests including prefixed words. It checks scalar inequalities at levels 4 through 80. The one-high-disk cases and the assembly of the two arms in §§7–8 still require a mathematical audit. The bound at 20 uses just the count of unordered peg pairs and the FS increments. No large-size cutoff or SAT certificate is used in this draft.
