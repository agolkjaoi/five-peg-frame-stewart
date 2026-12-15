# A four-peg prefix bound for any number of shared disks

[日本語](../replay-corner.md) · [Checker](../../checks/verify-replay-corner.py) · [Earlier three-disk bound](replay-triple.md) · [Four-peg descent](replay-detour.md)

**Manuscript result.** This removes the restriction $z\le3$ in the strict prefix estimate and in the right-owned case of [the asymmetric four-peg estimate](replay-triple.md#4-a-four-peg-right-arm-with-three-common-pegs). In particular the latter estimate holds for every overlap and every level $l\ge4$ when erasure on the opposite arm is permitted. The [later treatment of the five-peg arm](six-replay-covers.md) uses this estimate for all levels from 12.

## Lean verification

**Lean proves the four-peg estimate used on six pegs.** [`corrected_all` and `short_all`](../../lean/HanoiReplayCornerComplete.lean) cover every slope index $t\ge0$. The [five-peg capacity bound](free-slots.md) is also verified. The [remaining hypothesis for six pegs](replay-switch.md#remaining-assumptions-and-checks) asks for affordable schedules.

* [Corner distances](../../lean/HanoiReplayCornerMetric.lean) include optimal paths, the lower bound for every legal path on the triangle and the scaling inequality (3).
* [The return count](../../lean/HanoiReplayCornerReturns.lean) gives the base at slope two for arbitrary packet size. The proof constructs the preparation with a bound on the number of different disk and destination pairs. After removing matching bottom disks, if the two largest start together in the gathering direction, the nearer landing is cheap. Otherwise the second largest avoids the bottom's original peg throughout the chosen gathering. This saves one pair. The proof needs no enumeration of small boards.
* [The opening and induction](../../lean/HanoiReplayCornerOpening.lean) use the guard move and the chosen shortest packet path as the forbidden prefix. Every subsequent letter is eligible. The [six-peg application](../../lean/HanoiReplayCornerBridge.lean) needs exactly this form. The stronger version with further forbidden moves in §1 is outside the Lean statement.
* [The cut](../../lean/HanoiReplayCornerCut.lean) preserves the actual prefix, including its disk labels and its final board. [Arm charges](../../lean/HanoiReplayCornerArms.lean) and [compression of inactive ranks](../../lean/HanoiReplayCornerSparse.lean) reduce the induction to an inequality on the original left arm.

Let $r$ be the number of low ranks in the cut, $k$ the number of distinct higher ranks active on the left and $L$ the length of the left arm. Put $l=t+4$ and $\mu=2^{t+1}$. Lean asks for

$$
 \mu r+2\mu k+\delta(C)\le L+K_4(\mu)+D.
$$

For the free charge $D=\mu l$ this follows directly from the preceding line when $k\le l$. For the tower charge $D=\mu(l-2)+1$ the same argument works for $k\le l-2$. The ordinary line suffices if $\delta(C)=0$. These counts concern a cut inside the four-peg proof.

The whole low-packet case is verified at **every** $k$. If the guard is also low, [reinsertion](../../lean/HanoiReplayCornerKeep.lean) preserves the opening. If only its edge is high, a replay may use another disk or the reverse orientation. [Keeping this edge](../../lean/HanoiReplayCornerGuard.lean) gives a new opening with the same cost and join board. When the edge disappears, [free activation](../../lean/HanoiReplayCornerActivate.lean) saves at least $\delta(C)$ moves while reaching that board and preserving all necessary activations.

**Cutting inside the packet.** [Projection of a shortest path](../../lean/HanoiReplayCornerProject.lean) is also verified. Remove the $q$ low packet disks and write $C'$ for the remaining packet board. Every retained move changes the corner distance by exactly the same amount before and after projection. The number of high preparation moves, including the guard, is therefore $1+H_0(C')$. For the original low cost $L_{\rm low}$ and replacement cost $b$, `Opening.replacement_budget` gives
$$
 b\le (2^q-1)P(C')\quad\Longrightarrow\quad b+\delta(C)\le L_{\rm low}+\delta(C').
$$
### How Lean completes the step

The [left-arm inequality](../../lean/HanoiReplayCornerSubstitute.lean) uses only a length bound on the reconstructed left path. Its upper prefix may therefore be chosen freely. Only the upper letters after the join must occur in order in the original suffix. No such freedom is used on the right, where the replay must be an actual subsequence.

* [Reinsertion](../../lean/HanoiReplayCornerInterleave.lean) works backwards from the prescribed join board. Gather the low packet onto the unused peg before each high move. Any sequence of at most $P(C')$ high moves touching all three pegs activates every low packet disk, since a stationary disk would forbid its peg throughout. This costs at most $(2^q-1)P(C')$ low moves. An empty choice is covered by free activation.
* [A freely chosen prefix](../../lean/HanoiReplayCornerReplace.lean) activates $n+2$ disks in $2^n+1$ moves with any given last pair. For $n\ge1$, the first $2^n$ moves already use all three pegs. Thus when the budget is exactly $2^n$, any single later letter suffices. This replaces the cyclic matching argument in §4.
* For [the tower charge](../../lean/HanoiReplayCornerTerminal.lean), suppose some high rank first moves after the opening. [Keep through the last such first move](../../lean/HanoiReplayCornerRetain.lean). While that disk was stationary at most one larger disk could move, so at least $k-2$ smaller high disks remain. At its last move these smaller disks form a tower away from the final tower peg and must get back there. This saves at least $2^{k-2}-1$ high letters. If every high rank has already moved, the packet must reach a different corner, and the freely chosen prefix suffices.
* For [the free charge](../../lean/HanoiReplayCornerFree.lean), if the two largest active high ranks both move after the opening, the [third largest must move between them](../../lean/HanoiReplayCornerFront.lean). Starting with its departure gives a replay on at least $k-1$ ranks. If only one of the two moves afterwards, the other is the guard. [Extending the corner calculation](../../lean/HanoiReplayCornerExtend.lean) by the larger disks still on the starting peg recovers the excess when the third largest first moves later. Otherwise use the freely chosen prefix. If the opening already visited every high rank, the same construction fits entirely before the join.

The [conclusion check](../../checks/CheckReplayCornerComplete.lean) prints the exact statements and their axioms. It also checks a tight replacement using just one later letter and a noncyclic sequence with a repeated pair.

[The Lean test](../../checks/CheckReplayCornerMetric.lean) checks the axioms and the packet $C=(0,1)$ in increasing rank order. Here $H_0=3$, the nearer alternate distance is $1$, $P=2$ and $\delta=1$. Even with an empty allowed suffix the cut retains all four preparation moves and their final board.

## 1. The correction term

Use three pegs $0,1,2$ and a private fourth peg. For a board $C$ of $z$ disks write $H_i(C)$ for the distance from the full tower on $i$ **using three pegs**. Set
$$
 F_z=2^z-1,\qquad P(C)=F_z-\min(H_1(C),H_2(C)),\qquad
 \delta(C)=H_0(C)-P(C).
$$
Triangle inequality gives $\delta\ge0$. Let $W(0,C)$ denote the standard shortest path from the tower on 0. For a different target position $X$ of the bottom, it transfers the top $z-1$ to the third peg, moves the bottom to $X$, and recursively places the top disks. A detour by the bottom requires at least two complete transfers of $z-1$ before or between its first two different advances, and cannot improve the direct route. If the bottom already agrees, just use the smaller problem.

An essential four-peg path starts with a move $d$ between 1 and 2, followed immediately by $W(0,C)$ on smaller disks. The prefix may be followed by additional moves avoiding the private peg. All of this beginning, including the additional moves, may be forbidden for replay. As usual the entire length is counted. Set $\mu=2^{l-3},\ \lambda=2\mu$ for $l\ge4$ and let $K_p$ take slopes as arguments. The price $B_\mu$ is length plus the best $\mu i-|V|$ over legal replays on $i$ disks of subsequences $V$ from the allowed suffix. Write
$$
 A_p(n)=\lambda n-\mu\binom{l+p-3}{p-2},\qquad
 D_p(n)=\lambda n-K_p(\mu)-(p-1).
$$

**Theorem.** For the indicated prefix and every number of disks,
$$
 \boxed{B_\mu(W)\ge A_4(n)+\delta(C).} \tag{1}
$$
For every dyadic $t\ge2$ one also has
$$
 |W|\ge t n-K_4(t)+\delta(C). \tag{2}
$$

### Three elementary facts

* Discard a trailing bottom already on 0 from the description of $C$. The word is unchanged, and both other corner distances decrease by $2^{z-1}$, leaving $P,\delta$ unchanged. A disk removed from this description remains on the actual board. If no moving stack remains, the ordinary bounds suffice. Henceforth the bottom of the packet ends on $X\ne0$. Then $P(C)\ge2^{z-1}$ since $H_X(C)\le2^{z-1}-1$ and the other nonzero corner is further away.
* For $r$ smaller disks and $j=z-r>0$ larger ones, let $C'$ be the board of the latter. The projection of $W(0,C)$ onto them is $W(0,C')$. Each step of that projection costs a preceding full transfer of the $r$ disks and the step itself. Indeed the first high move touches 0 and successive moves of the three-peg corner recursion use different pairs. Equivalently, apply the corner recursion to obtain $H_i(C)=2^rH_i(C')+H_b(C_{\rm small})$ for an appropriate terminal peg $b$, also when the projected word is empty. Thus
  $$
    P(C)\ge 2^r P(C'). \tag{3}
  $$
* From a free start all $r\ge1$ disks can be activated **ending** at any specified three-peg board in at most $2^{r-1}$ moves. Read backwards. Gather the smaller $r-1$ onto a peg different from both the bottom position and the position of disk $r-1$. The latter must move, and all disks above it in size order must also move to allow its arrival and form the tower. Move the bottom. For $r=1$ use a single move.

## 2. What the descent must preserve

We use the [ordinary suffix cut and reinsertion](replay-detour.md#3-descent-on-the-slope). For clarity, maximize the number of smallest disks moving on both sides of a cut beyond the forbidden part. The usual possible duplicated central move is also counted as low. The two high words have at most three pegs each. Read the left word $U$ from the original beginning toward the cut. Low moves in this direction are all retained. Write $X_L$ for their interleaving with the chosen replay of $U$.

The four-peg proof uses the free price $A_3(k)=2\mu k-\mu l$ on both high arms if they overlap, or one free price and one tower price $D_3(k)=2\mu k-\mu(l-2)-1$ otherwise. Here $k$ is the corresponding active count. For the tower orientation on $U$, **after the last move of the largest disk the smallest $k-1$ transfer together between two different pegs**. This follows from the common-board tower or the exceptional initial arrival described in [§2 of the earlier proof](replay-triple.md#2-what-the-three-peg-estimates-must-preserve).

If the chosen replay on $U$ earns $g\ge0$ over its assigned price and $X_L$ has length at least $\mu i-K_4(\mu)+e$ on its $i$ active disks, the reassembly gives
$$
 B_\mu(W)\ge A_4(n)+g+e+1-\epsilon ,
$$
where $\epsilon\le1$ counts duplication. Indeed the two high prices give at least $\lambda m-K_3(\lambda)-2+g$ for their union of size $m$. Reinsert the low moves on both arms. The right reassembly is an allowed replay. Use $\mu\binom{l+1}2=K_4(\mu)+K_3(\lambda)+3$. We need $g+e\ge\delta(C)$.

If the actual prefix survives, apply (2) at $t=\mu$ to $X_L$. Otherwise we may **shorten the beginning of $X_L$**, keeping all disks active and the board at its join unchanged. Each saved move contributes one to $e$ by the ordinary four-peg bound at $\mu$. The shortened path is used only for a length bound.

If all $z$ disks are low, the prefix survives whenever the first letter survives, since a replayed first letter still moves a larger disk on the correct pair. If that letter disappears, replace the stack part with the free-start construction in §1. Its cost is at most $P(C)$, saving $\delta(C)$. All smaller disks outside the packet were on the fourth peg by the initial two letters and stay there during this replacement.

## 3. Splitting the packet

Suppose $r<z$ packet disks are low. The high word begins with
$$
 U_0=d,\ W(0,C'),\qquad j=z-r\ge1.
$$
The $j$ are the smallest active high disks. In fact the first two high letters already use all three pegs, and any smaller omitted intervening rank would have to be on the private peg throughout the prefix to allow the indicated stack moves. A high disk there cannot be active on this three-peg arm.

Use either a replay retaining this actual beginning or the following alternative:
$$
 g\ge\delta(C'),\qquad
 \text{the retained part of }U_0\text{ is empty or has }b+1
 \text{ cyclic letters with }1\le b<P(C'). \tag{4}
$$
A cyclic word here means the sequence of omitted pegs runs around a three-cycle. All retained letters from the prefix precede every chosen later letter.

**Why this suffices.** If $r=0$, the gain already suffices. Otherwise the actual low cost in the packet is $H_0(C)-H_0(C')$. When no high letters remain there, replace it by a path ending at $C_{\rm small}$ of length at most $2^{r-1}$. With $b+1$ retained letters, start the $r$ disks on the peg omitted by the first. Transfer them between the successive omitted pegs and finally place them at $C_{\rm small}$. This uses at most $(b+1)F_r$ moves and activates all of them because $b\ge1$. In both cases the cost is bounded by
$$
 P(C')F_r\le P(C)-P(C').
$$
The high replay is unchanged, each high move still has its endpoints clear, and the same board is reached before all later letters. Thus $e\ge\delta(C)-\delta(C')$, as required.

## 4. Choosing the three-peg replay

Put $h=2^{j-1}$. The first $h+1$ letters of $U_0$ are cyclic. They consist of $d$, the transfer preceding the first departure of disk $j$ and that departure. This is immediate from the three-peg recursion, coding each move by its unused peg. Any cyclic block of $1+2^{k-2}$ letters plays on $k\ge2$ disks. For first and last symbols $A,B$ and third peg $T$, move the largest from $B$ to $T$, transfer the top $k-2$ from $A$ to $B$, and move disk $k-1$ from $A$ to $T$. The initial $k-1$ are on $A$. The cyclic order agrees by the same recursion.

Here are the two useful clips. On $k>l$ active disks a replay of $k-1$ disks saving at least $2^{k-3}+g$ gives the free price plus $g$. On $k\ge l-1$ a replay of $k$ disks saving at least $2^{k-2}-1+g$ gives the tower price plus $g$. These use $2^{k-3}\ge\mu(k-l+1)$ and $2^{k-2}\ge\mu(k-l+2)$ respectively. For smaller $k$ the whole path suffices for the corresponding price.

### A transfer beginning at the first letter

The following case occurs in both clips. Immediately after $d$ the $j$ disks transfer from 0 to another peg. The part of that transfer in $U_0$ is $W(0,C')$. Its full length is at least
$$
 H_0(C')+\min(H_1(C'),H_2(C'))=2h-1+\delta(C').
$$
Keep the first $h+1$ letters including $d$. This leaves at least $h-1+\delta(C')$ transfer moves unused. If the prefix has ended by then, keep the actual assignments. If $P(C')>h$, the cyclic choice already meets (4).

**The equality case.** Now $P(C')=h$ and $U_0$ continues beyond the chosen block. Necessarily $j\ge2$. Replace the $h+1$ letters by **$h$ consecutive letters of that block followed by one letter strictly after $U_0$**. There are two possible starts, giving two different required successor symbols. Any two distinct later symbols suffice. The new block has the same length and $b=h-1$.

To see a choice exists, the rest of the transfer costs at least $h-1$ even in distance from $C'$ to either target. If $j\ge3$ this distance is at least three. A path confined to a single edge can only alternate the same disk and has endpoint distance at most one. For $j=2$, let $X$ be the final peg of disk 2 in $C'$. Continuing past the first departure with $P(C')=2$ forces the smaller disk to end on 0. If the rest uses only one edge it must take that disk to $X$, since the tower target differs from 0. This is the pair $0X$ of the last letter of the original block. Use the first $h$ letters and that later copy. The replacement requires no unused slack.

### Tower price

Use the full word if $k\le l-2$. Otherwise start with the last largest move, followed by the transfer of $k-1$ disks, and stop at the first departure of the bottom of that transfer. The unused tail costs at least $2^{k-2}-1$, so the clip works.

* If the last largest move is later than $d$, all of $U_0$ has been omitted, giving at least $\delta(C')$ extra.
* If it is $d$ and $j<k-1$, the clip retains the entire actual prefix.
* If it is $d$ and $j=k-1$, use the preceding transfer construction with $h=2^{k-2}$. The cyclic replay covers $k$ disks and the unused moves suffice.

### Free price

Use the full word if $k\le l$. Assume $k>l$.

* If $j=k-1$, use the initial cyclic block of length $1+2^{k-3}$ on $k-1$ disks. Since $|U_0|\ge1+h+\delta(C')$, the saving is at least $2^{k-3}+\delta(C')$. Here $b=h/2<P(C')$.
* For $j\le k-2$ choose consecutive moves of different disks in the projection onto the two largest. Between these two moves the smallest $k-2$ make a full transfer. Indeed the two moves use different pairs, since the untouched one of the two largest would otherwise have to be off the pair at the first move but on it for its own departure. If the first move is of the smaller of the two, it remains on its arrival peg and forbids that pair to the larger. The small tower goes from the peg omitted by the first edge to that omitted by the second.
* If the first of these edges comes after $d$, it is after $U_0$. Keep the transfer starting at the first departure of its bottom through the second edge. The smaller disks all move again to join that bottom. Thus $k-1$ disks move. The omitted first edge and prior evacuation cost at least $2^{k-3}$ besides all of $U_0$.
* If it is $d$ and $j<k-2$, use the same clip. Before the transfer bottom first moves, disk $j+1$ must depart, so the first $j$ disks must reach another tower from 0, passing through $C'$. This costs at least $F_j+\delta(C')$. Replace that initial part up to just before the first departure of $j+1$ by a shortest transfer of the $j$ disks for a lower bound on the omitted length. The remaining evacuation still has the same board. Thus the omitted first edge and evacuation cost at least $2^{k-3}+\delta(C')$, and no prefix letter remains.
* If it is $d$ and $j=k-2$, use the transfer construction with $h=2^{k-3}$. Its $h+1$ cyclic letters cover $k-1$ disks. The second edge of the two largest is also unused, bringing the saving to at least $h+\delta(C')$.

These alternatives prove (4) or retain the actual beginning. No assertion about shortest subsequences of arbitrary three-peg transfers is needed.

## 5. Closing the induction

For $t=2$ the [return bound](../../lean/HanoiReplayDetour.lean) counts as extra every move to a peg previously visited by that disk. Among the $z$ moving packet disks at most $2z-1$ moves go to new pegs because each has at most two and the bottom has just one. For $z\ge4$, $P(C)\ge2^{z-1}\ge2z-1$. Hence returns contribute at least $\delta(C)$. For $z\le3$, up to interchanging 1 and 2, the positive cases after trimming trailing zeros are as follows. The numbers follow by the corner recursion.

| $C$ in increasing order | $\delta(C)$ | Returns |
|---|---:|---:|
| 01 | 1 | 1 |
| 001 | 3 | 3 |
| 101 | 2 | 2 |
| 121 | 1 | 1 |
| 201 | 2 | 3 |
| 211 | 1 | 2 |

Given (2) at $t=\mu$, §§2–4 give (1). Every replay gain is at most $K_4(\mu)$ by the ordinary four-peg line. Since $K_4(2\mu)=K_4(\mu)+\mu\binom{l+1}2$, this gives (2) at $2\mu$ and completes the induction.

## 6. Consequence for the six-peg reduction

Use the setup of [the asymmetric estimate](replay-triple.md#4-a-four-peg-right-arm-with-three-common-pegs). The right arm uses four pegs and may have a forbidden prefix avoiding its private peg. The left arm may already have preparations and may erase shared disks, with the debit specified there. For right-exclusive count $v$, shared count $z$ and additional left gain $g_L$, the target is
$$
 B_R+g_L\ge D_4(v).
$$

The left-owned first resident case already holds at arbitrary overlap by the five-peg argument. For a right-owned first resident, $z\ge l-1$ suffices by the free bound. For $z<l-1$, two initial right owners or a share larger than the first exclusive resident are handled by the ordinary erasures and towers in the same reference. It remains to deal with all shares below the first exclusive resident, with successive owners right on 0 and left on 1.

The left uses a virtual tower of height $l-1$ on 0 with the actual $z$ shares as its top. Replace the initial transfer of $z$ by gathering them to the nearer of 1 and 2, choosing the orientation of the three-peg plan accordingly. This gives $\lambda z+g_L=\lambda(l-2)+P(C)$. On the right gather the shares to 0, then move a virtual disk from 1 to 2 placed just below the first exclusive of peg 1 in rank. Reverse this preparation. Its first letter followed by $W(0,C)$ now gives exactly the prefix of (1). Therefore
$$
 B_R\ge A_4(v+z)+\lambda-1-H_0(C)+\delta(C).
$$
Adding and using $K_3(\lambda)=\lambda(l-1)-1$ yields $D_4(v)$ at every $z$. For $z=0$ the ordinary towers suffice.

Consequently in the [five-peg arm reduction](replay-triple.md#5-reducing-the-six-peg-pair) the full shift with a forbidden prefix and the case $M\ge H$ work for all levels and all overlaps, with the same eligibility and erasure conventions. The outstanding difficulty is the cost of clearing the initial small shared disks on **four** common pegs, before this reduction applies.

## Reproduction

Run `python -S checks/verify-replay-corner.py`. The checker validates the distance calculations on 9,840 boards through eight disks and 42,648 rank splits. It checks 13,120 corner completions including 988 tight replacements, both possible successor choices through 15 disks and the price arithmetic through level 79. It does not verify the unbounded proof or the surrounding replay reductions.
