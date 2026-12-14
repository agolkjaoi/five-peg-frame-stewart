# Three shared disks on six pegs

[日本語](../replay-triple.md) · [Single detour](replay-detour.md) · [Cut with a forbidden prefix](general-peg-replay.md) · [Local checks](../../checks/verify-replay-triple.py)

The [uniform prefix argument](replay-corner.md) extends the asymmetric estimate in §4 to every overlap and weight. See also [new necessary conditions for six pegs](replay-packets.md).

**Computer-assisted manuscript.** On six pegs take two legal paths starting at the same board, each avoiding a different peg. Suppose exactly three disks move on both paths. Write $m$ for the size of the union of the moving sets. For every $l\ge5$ the uncapped replay inequality $Q_6(l)$ holds in this case:
$$
 B_\mu(L)+B_\mu(R)\ge\lambda m-K_5(\lambda)-4 .
$$
In particular the second price is $B_4(L)+B_4(R)\ge 8m-194$. Subscripts of $B$ denote weights. At this level §7 also forces at least four shares below the smallest exclusive disk on the common pegs in any failure. Sections 1–3 handle losses of up to three moves in a four-peg path. Sections 4–6 apply this to the six-peg pair. The [finite step in §6](../../checks/verify-replay-excursion.py) concerns at most four moves of just three disks.

The [first level](six-price-zero.md), $l=4$, uses a separate computer-assisted proof. With [at most one shared disk](replay-residue.md) and [two shared disks](replay-detour.md) this leaves **at least four shared disks** in any failure of $Q_6$. This is a restriction on failures of an auxiliary inequality. The six-peg distance problem remains open. The new argument needs independent review and is not formalized in Lean.

## 1. A strict price for a prescribed three-peg prefix

Use the [uncapped score](general-replay-finite.md) $B_\mu(W)=|W|+\max(\mu j-|V|)$, where $V$ is an ordered subsequence of unordered peg pairs playable as a legal path moving each of $j$ disks. We can require $V$ to lie after a boundary while counting the length of the whole word. For $l\ge4$ put
$$
 \mu=2^{l-3},\quad \lambda=2\mu,\quad
 A_p(n)=\lambda n-\mu\binom{l+p-3}{p-2},\quad
 D_p(n)=\lambda n-K_p(\mu)-(p-1).
$$
Here $K_p(c)$ is the supporting-line deficit at **slope** $c$. In particular $D_4-A_4=K_3(\lambda)=\lambda(l-1)-1$. We use the [ordinary prices and identities](general-peg-replay.md#1-constants-and-statement).

Label three pegs $0,1,2$ and encode a move by the peg it avoids among these three. For a board $C$ of $z\le3$ disks on these pegs, let $H_i$ be its distance from a tower on $i$. Write $W(0,C)$ for the path obtained recursively: if the bottom is already on its target, leave it fixed and recurse. Otherwise transfer the smaller disks to the third peg, put the bottom on its target, and recurse from that third peg. These distances for $z\le3$ can also be calculated directly by breadth-first search. Put
$$
 \delta(C)=H_0+\min(H_1,H_2)-(2^z-1).
$$

**Strict suffix bound.** On four pegs take a legal path moving every disk. Its beginning is one move of a disk $d$ between 1 and 2, followed by the above $W(0,C)$ on smaller disks. A prefix containing this beginning and avoiding the fourth peg may be forbidden for replay. Then
$$
 B_\mu(W)\ge A_4(n)+\delta(C).
 \tag{1}
$$

To check the claim, write boards from smallest to largest. Swap 1 and 2 so the largest disk off 0 starts the backwards gathering on 1. These are all positive gaps.

| $C$ | $H_0$ | $\min(H_1,H_2)$ | Symbols including $d$ | Gap |
|---|---:|---:|---|---:|
| 01 or 010 | 3 | 1 or 5 | 0121 | 1 |
| 121 | 5 | 3 | 021020 | 1 |
| 211 | 7 | 1 | 02102101 | 1 |
| 101 | 6 | 3 | 0210201 | 2 |
| 201 | 7 | 2 | 02102010 | 2 |
| 001 | 7 | 3 | 02102012 | 3 |

The first row is the [single detour](replay-detour.md). In the second and third rows, the smallest disk $a$ follows $0,1,2,1$ or $0,1,2,0,2$. Before **each** of its moves there is exactly one move of a disk larger than $a$. We call these the single patterns. In the last three rows we use the following paired patterns of weight $q=2,3$. For 201 use just the first seven moves.

| Step | Disk | Motion |
|---:|---|---|
| 1 | $d>b$ | between 1 and 2 |
| 2 | $a$ | $0\to1$ |
| 3 | $b>a$ | $0\to2$ |
| 4 | $a$ | $1\to2$ |
| 5 | $c>b$ | between 0 and 1 |
| 6 | $a$ | $2\to1$ |
| 7 | $b$ | $2\to0$ |
| 8, only for $q=3$ | $a$ | $1\to0$ |

For induction we allow either orientation of the indicated larger moves and $c=d$. All patterns pertain to actual disk assignments, not just the symbols.

## 2. What the three-peg estimates must preserve

We simultaneously prove (1) for the indicated patterns with weight $q$, and the length bound
$$
 |W|\ge t n-K_4(t)+q,\qquad t=2,4,8,\ldots,
 \tag{2}
$$
for essential four-peg paths beginning with that pattern. Single patterns have weight 1. At $t=2$ use the [return count](../../lean/HanoiReplayDetour.lean). The paired patterns give one or two returns by $a$, and another by $b$.

Assume (2) at $t=\mu$. Use the [suffix cut and reassembly](replay-detour.md#3-descent-on-the-slope) after the forbidden boundary. Call the small disks copied in both reassemblies low, including any duplicated center, and the remaining disks high. Read the reconstructed left path $X$ **from the original beginning toward the cut**. Its high portion is a replay of the left high word $U$, in the same direction. Let $Y$ be the reconstructed right path. If the two high replays gain $g$ over the four-peg pair price and $X$ has length at least $\mu i-K_4(\mu)+e$ on its $i$ active disks, the score using $Y$ is at least
$$
 A_4(n)+1-\epsilon+g+e
$$
where $\epsilon\le1$ is the duplicated center count. This follows by adding the two scores and using $\mu T_{4,l}=K_4(\mu)+K_3(\lambda)+3$. It suffices to get $g+e\ge q$. In particular **if the pattern survives on $X$, an ordinary high price suffices** by induction. Alternatively one may shorten $X$ by $e$ moves preserving its endpoint and coverage and use the ordinary length bound. Such a shortening is only for bounding the length.

On three pegs with $k$ active disks the two prices are
$$
 A_3(k)=\lambda k-\mu l,\qquad
 D_3(k)=\lambda k-\mu(l-2)-1 .
$$
The other arm always takes its ordinary price. If the high arms overlap, both take the free price $A_3$. Otherwise one takes the free price and the other the tower price $D_3$ as in [the four-peg proof](../../lean/HanoiReplayFour.lean).

We record the precise tower property of the arm assigned $D_3$. In the direction from the common board the active disks start on one peg, except possibly for the largest, which in that case first moves onto this peg. Indeed the smaller exclusive blocker on the opposite arm restricts all disks starting off the private peg and larger disks to one edge. At most one such disk moves. In our direction toward the cut, **after the last move of the largest**, the smallest $k-1$ form a tower on the unused peg and must transfer to a different peg. This also holds for the exceptional arrival, by looking at the smaller disks. No arbitrary relabelling of the initial pattern is needed.

Use these elementary facts:

1. For a complete three-peg transfer of $r\ge1$ disks, the smallest moves at least $2^{r-1}$ times. Equality forces those moves to go around the three pegs in a single direction. Before the first and after the last bottom move there are two transfers of $r-1$. With equality the smallest cannot move in between, so the two auxiliary tower pegs coincide. Both transfers turn the same way by cyclic symmetry and induction, since the directed endpoint pairs are successive edges of one triangle. For one disk the equality direction is fixed. In any essential path on $k\ge3$ disks there is a transfer of $k-2$ smallest disks, possibly read backwards: look from a largest move toward a move of the second largest, taking the nearest such move in that direction. Thus a turn reversal by the smallest anywhere gives at least $2^{k-3}+1$ of its moves.
2. When $k\le l$ the full word meets $A_3$. When $k>l$, deleting a turning smallest disk gives $A_3+1$ or more, since $2^{k-3}\ge\mu(k-l+1)$. Indeed the score is at least $\mu(k-1)+2^{k-3}+1$.
3. For the tower price, keep the whole word if $k\le l-2$. Otherwise $k\ge3$. Omit the $\alpha$ letters **before** the last largest move and retain that move through the first subsequent departure of disk $k-1$. All $k$ are active: the smaller $k-2$ first have to transfer to let disk $k-1$ depart. The remaining tail has length at least $h-1$, where $h=2^{k-2}$. Clipping earns at least $D_3+\alpha$, because $h\ge\mu(k-l+2)$. The retained moves keep their actual assignments.

## 3. Proof of the strict suffix bound

**Single patterns.** If $a$ is low, all its moves remain. If any larger slot disappears, drop the first move of $a$ if the first slot disappeared, or replace the two adjoining moves of $a$ by at most one. Other moves of $a$ remain. A direct shortcut is legal since the smaller disks are stationary during the pattern. This saves a unit. If all slots remain the pattern survives.

If $a$ is high it is the smallest active disk of $U$: its trajectory uses all three pegs before any smaller move. The free case follows from facts 1–2 above. For the tower case use fact 3. Only $\alpha=0$ and a tail of length $h-1$ need attention. Then the initial letter moves the largest. The subsequent transfer has a turn reversal by its smallest disk, so the whole word has length at least $2h+1$. As in the [cyclic replay argument](replay-detour.md#tower-estimate), the final $h$ letters, including the departure of disk $k-1$, are cyclic. The first three symbols are distinct. For $k\ge4$ they precede this block, so choose the required predecessor among them. For $k=3$ use the first three symbols. The cyclic word of length $h+1$ plays on $k$ disks and saves at least $h$ letters, enough for $D_3+1$.

**Paired patterns, $a,b$ both low.** Only the slots $d,c$ can be missing. If $d$ is absent, delete the first three small moves and start at their endpoint. Both $a,b$ remain active. If $d$ survives but $c$ is absent, put $b$ on 2 and $a$ on 1 at the start, play $b:2\to0$, $a:1\to0$, then $d$, then $a:0\to1$ only for $q=2$. Every stationary disk below $b$ other than $a$ is on the fourth peg, by the moves of $d$ and $b$. These shortenings keep the endpoint and save at least $q$. If both slots survive use induction.

**Only $a$ low among $a,b$.** In $U$ the initial moves are $d,b,c,b$ with $b:0\to2\to0$. This is the earlier detour. If $\mu=2$, take its strict three-peg price (free or tower) for one unit. The low moves of $a$ contribute $q-1$ returns in $X$ at slope two.

For $\mu\ge4$ use the full high word whenever fact 2 or 3 allows, preserving the entire paired pattern. In the other free case, $b$ is the smallest active disk of $U$ by the first two moves. Delete it for one extra unit. In $X$ the moves of $a$ around each erased $b$ now have no intervening move. Replace $0\to1\to2$ by $0\to2$ and, if $q=3$, $2\to1\to0$ by $2\to0$. This saves $q-1$ more. In the remaining tower case $k\ge l-1\ge4$. If $\alpha=0$ the four high letters survive clipping, as disk $k-1$ cannot depart before letter five. The value $\alpha=1$ is impossible since $b$ moves again. When $\alpha\ge2$ the first two high letters are gone. Drop the first two moves of $a$ in $X$ by changing its start, keeping at least one later move. Together this suffices.

**Both high.** Again keep the full word whenever allowed. For the tower price $\alpha\ge q$ suffices. If $\alpha<q$, then $\alpha=0$ since neither the first $a$ nor the first $b$ is their last move. For $k\ge5$ the first departure of $k-1$ after $d$ is at or after letter nine, so the pattern survives. For $k=3$, $d,c$ would have to coincide, impossible here. For $k=4$ the first five letters are cyclic and play on four disks. In the transfer of three disks after the largest, the board at the end of the pattern is $101$ for $q=2$, $001$ for $q=3$. Reaching either other tower takes at least three further moves. Hence $|U|\ge8+q$ and the cyclic replay earns at least $4\mu+3+q\ge D_3(4)+q$.

For the free price assume $k>l$, hence $k\ge5$. If $d$ moves later, remove the first $q$ letters and use the ordinary free price: every disk still moves. Otherwise $d$ is largest or second largest. Just after its move all smaller disks are on 0. Before the other one of the top two moves, a complete transfer of the smallest $k-2$ from 0 is required. Its first three disks are $a,b,c$ in this order: starting from the tower, the two moves of $a$ and the move of $b$ leave exactly those two on 2, so $c$ moves from 0 to 1. A larger disk above $d$ cannot be this $c$ because at least three smaller disks would have to be on 2.

For $k=5$ the initial transfer of three again gives length at least $8+q$, with one more letter for the other top disk. The first five cyclic symbols earn at least $4\mu+4+q\ge A_3(5)+q$ since $l=4$. For $k\ge6$, before disk $k-2$ leaves, its top $k-3$ transfer as a tower. Their cost exceeds $2^{k-3}-1$ by at least $q$. Indeed before the first move of disk 4 they have to gather the first three on a different peg. This initial part costs at least $(4+q)+3=7+q$ by the two three-disk boards above. Replacing it by a shortest seven-move transfer proves the excess. For $k=6$ disk 4 itself is the departing disk $k-2$. Start the replay at the departure of $k-2$. The whole transferring group still moves since the smaller disks must join its bottom, and the other top disk still moves. This saves at least $2^{k-3}+q$ including $d$, enough for $A_3(k)+q$.

This proves (1) at the new level. To deduce (2) at $t=\lambda$, use the ordinary length bound on $Y$ and $K_4(\lambda)=K_4(\mu)+\mu T_{4,l}$. The induction concerns only these fixed patterns, with no bound on the disk count.

## 4. A four-peg right arm with three common pegs

The original left path is on five pegs. It can have an already prescribed preparation avoiding its private peg. We count its active disks at the free price $A_5$, deducting the preparation length. The following additional assertion will be used at the *beginning* of this preparation. Keep three common pegs, called $0,1,2$, and a right arm on these and a private peg $P$. The right arm may have an initial part avoiding $P$ forbidden for replay. The two paths are compatible on the common pegs: there is a common initial board there, exclusive residents stay fixed on the opposite path, and disks shared between the paths start on these pegs. Ignore all irrelevant disks. Count $v$ disks exclusive to the right, and $z$ shared. We seek
$$
 B_R+g_L\ge D_4(v)
 \tag{3}
$$
where $g_L$ is the improvement from an additional preparation on these three pegs. The left free price already includes all shared disks. All added preparations are described backwards. Reverse them to prepend them. A new active disk gains $\lambda$ and each preparation move costs one. We can erase a shared disk on the left only when explicitly allowed, then lose its $\lambda$ and keep its actual erased letters as extra points.

### The first exclusive resident belongs to the left

Here (3) holds at **arbitrary overlap, without erasing left disks**. First move the forbidden right prefix in reverse to the left. The unused right letters pay exactly for it. Each right-exclusive disk moving there is a new left disk, gaining $\lambda$ and reducing $v$ by one. In the new common configuration, residents moved there and still active on the right become shared, and those ending their activity there are fixed on the right. No right-exclusive disk could have entered from $P$. The smallest exclusive resident therefore still belongs to the left, possibly a new smaller one. It is enough to prove (3) with the updated counts and no forbidden prefix.

Here is the part of the [five-peg proof](grosu-replay.md#7-combining-the-two-arms) needed in this asymmetric setting. If all right exclusives start on $P$, use the tower price. If $z\ge l-1$, $A_4(v+z)\ge D_4(v)$ suffices. Otherwise let $f$ be the first left-exclusive resident, and $g$ the first right-exclusive one, on different common pegs. The small right exclusives below $f$ start on $P$ and larger ones avoid the peg of $f$. If any shared disk exceeds $f$, add it to the larger ones in the [mixed estimate](../../lean/HanoiReplayMixed.lean) to get $D_4(v)+1$. If a second left-exclusive resident below $g$ is on the third peg, the right exclusives from $g$ upward have just two pegs. Only $g$ moves among them, and reversing its first edge gives the tower estimate.

Otherwise all shares are below $f$. Gather them backwards onto its peg at cost $H$ and move $g$ off its peg to the third one on the left. This is legal since $g$ stays fixed on the left path. The gain is $\lambda-1-H$. The [recovery argument](grosu-replay.md#8-recovering-the-gathering-cost) gives $D_4(v-1)+1+H$ on the right. This uses only the right-arm hypotheses and the indicated left preparation. In particular the five-peg proof does not require us to show that the actual left path takes place on four pegs.

### The first exclusive resident belongs to the right

Suppose the left may erase shared disks, charging all earlier preparation costs in full. In this part we prove (3) for $z\le3$ and for $z\ge l-1$. Order the three pegs by their least exclusive residents, with absent residents last and assigned arbitrary ownership and successively larger dummy ranks. Use the free right price $A_4(v+z)$. If $z\ge l-1$ we are done. The desired gain over this score is $K_3(\lambda)-\lambda z$.

* If the first two pegs belong to the right, erase all shares on the left and plant both ordinary [virtual towers](replay-layers.md#2-a-criterion-for-any-peg-count) there. Together they gain $K_3(\lambda)$ before accounting for erasures. This also handles the case without any exclusive residents by assigning them this way.
* If some share exceeds the first exclusive resident, keep just that share on the left among the shared disks. Plant the first tower there, below the first exclusive in rank. Its gain $\lambda(l-2)$ plus the one double count $\lambda$ suffices.

In the remaining case all shares are smaller than the first exclusive and peg 1 belongs to the left. Keep all shares. Let $C$ be their common board on $0,1,2$. Set $s=l-1>z$. The ordinary virtual tower on 0 would have $s$ disks. Instead use the real $z$ disks as its top, with $s-z$ new disks on 0 immediately below the first exclusive in rank. That exclusive stays on 0 throughout the original left path, protecting the new disks. For $z=0$ use the ordinary tower directly. Otherwise choose the direction of a three-peg transfer so that its initial transfer of the smallest $z$ ends on the nearer of 1 and 2. Replace those $2^z-1$ moves by a gathering from $C$ costing $\min(H_1,H_2)$. Continue until the tower bottom first moves. The contribution including the $z$ double counts is
$$
 \lambda z+g_L=\lambda(l-2)+(2^z-1)-\min(H_1,H_2).
$$

On the right use a new disk $d$ on 1, just smaller than its first exclusive and larger than all smaller originals. Gather the shares on 0 in $H_0$ moves and move $d$ from 1 to 2. The real right moves touching 1 are all smaller than $d$. The forward preparation is exactly the prefix of (1), followed by the original forbidden part. Both avoid $P$. Thus
$$
 B_R\ge A_4(v+z)+\lambda-1-H_0+\delta(C).
$$
Adding cancels the discrepancy and gives $A_4(v)+\lambda(l-1)-1=D_4(v)$. No bound on the number of letters in the forbidden part was used.

## 5. Reducing the six-peg pair

The left avoids $P$, the right avoids another private peg, and the four common pegs are $I$ and a set $D$ of three. Let $x,y$ be the exclusive counts and $z=3$. We need
$$
 B_L+B_R\ge A_5(x+z)+D_5(y).
$$
If an exclusive set lies on one peg or is empty use the usual tower and free prices. Otherwise orient the paths so that the smallest exclusive on the common pegs belongs to the left. Call this disk $f$ and its peg $I$. Split the shares into $S$ below $f$ and the rest above. On the right call the $s$ ordinary exclusives below $f$ the low tower $u_1<\cdots<u_s$, initially on $P$. All active disks above $f$ avoid $I$.

As in [tower removal](general-peg-replay.md#5-removing-a-tower-on-one-arm), let $k$ be largest such that all $u_1,\ldots,u_k$ move from the first departure $t$ of $u_k$ onwards. If $s=0$ use $k=0$ and the beginning for $t$. Let $\tau$ be the boundary just before $u_{k+1}$ departs for the first time if $k<s$, and just before $t$ otherwise. For $k<s$ some disk among the first $k$ stays on a peg $B\ne P$ from $\tau$ on, by maximality. For $k=s$ put $B=I$ to record the restriction on high disks.

Keep the first $k$ ordinary disks from $t$ on. They contribute
$$
 \mu k+E_5(k)\ge D_5(y)-D_4(y-k),
 \qquad E_5(k)=(F_5(k)-1)/2\quad(k>0),\quad E_5(0)=0.
$$
This is the [ordinary calculation](replay-detour.md#exposing-the-four-peg-arm). Any upper replay using only letters after $\tau$ fits above them. Throughout, we count only the omitted **ordinary** moves before $t$ for this estimate.

Let $M$ be the number of moves of $S$ on the right, and $H$ its gathering cost onto $I$ on the four common pegs.

### Erasing the small shares on the right

If $M\ge H$, project them out on the right and gather them backwards on $I$ on the left. Other common residents are larger. We need (3) at $v=y-k$.

* If $B=I$, the remaining upper path is on $P,D$. Before $\tau$ its letters avoid $P$ because the unmoved ordinary bottom blocks it (or the prefix is empty). Use §4, including the option to erase shares above $f$ on the left: their moves did not enter the gathering on $I$.
* If $B\ne I$, only high disks among the remaining ones move before $\tau$, on $D$. Shift this prefix in reverse to the left, just as in §4, keeping the gathered disks on $I$. On the right suffix the remaining ordinary tower starts on $P$, high moves avoid $I$, and the right pegs are $P,I,D\setminus\{B\}$. Apply the [ordinary tower removal](general-peg-replay.md#5-removing-a-tower-on-one-arm) on four pegs with high sharing allowed. Its preparations use only $D\setminus\{B\}$: at most two common pegs, where a single double count suffices or the disjoint case uses one virtual disk. This argument needs no left erasure.

The same reduction works when $M<H$ if some member $a$ of $S$ moves at or after $t$ and, for $k<s$, satisfies $a<u_{k+1}$. Keep all of its moves from $t$ on with the low group in real rank. The upper letters used after $\tau$ are larger. The additional score from $S$ is at least $\mu+|S|-1$ including the unused moves of other members. This pays $H$ since $\mu\ge4$ and a packet of one, two or three disks costs at most one, three or five moves to gather. In particular $s=0$ poses no problem.

### No such member, each moves once on the right

Project the prefix before $\tau$ onto $S$ and the high disks. This projected prefix avoids $P$. For $k<s$, members larger than $u_{k+1}$ cannot touch $P$ before $\tau$. Other small shares must make their sole move before $t$. They cannot land on $P$ because they would either be blocked by $u_k$ or prevent its departure. This last argument also covers $k=s$. Every small share still active past the boundary is above $u_{k+1}$ when $k<s$ and avoids $B$ on the suffix. For $k=s$ there are none still active.

If $B\ne I$, shift the projected prefix in reverse to the left. Use §4 on $P,I,D\setminus\{B\}$ with $f$ still fixed on $I$ on the right. Any new smaller exclusive is left-exclusive, so the first part applies even if the shift created many shares. If $B=I$ and a small share that moved in this prefix ends in $D$, shift in the same way and use §4 on $P,D$. This frozen disk is left-exclusive and smaller than all right-exclusive residents there.

Otherwise $B=I$ and every small share moved in the prefix has finished on $I$. The others are still in $D$, since they must move later and cannot then use $I$. Thus all of $S$ started on $D$. Transfer just the frozen moves, each from $D$ to $I$, to the left as a reversed preparation. This is legitimate on projecting away the larger high disks: the other common residents outside $S$ are larger, and the unmoved members of $S$ have not changed their positions. The omitted right letters pay for those moves. Keep the entire high path with its prefix forbidden, together with the surviving shares. Use §4 on $P,D$. At most three shared disks remain and none of their left moves has been spent in the preceding preparation. If a survivor is erased on the left its stationary presence during that preparation is simply removed.

These arguments cover $|S|\le2$, because $M<H$ would force two single moves. For three small shares, failing all these tests forces $M=4,H=5$. On four pegs distance five occurs precisely at
$$
 (a,b,c)=(i,j,X), \qquad i,j\in\{I,X\},\quad X\ne I .
$$
Here the triple denotes positions, smallest first. The 64-board breadth-first search in the checker verifies this local classification, including indirect moves of the largest disk.

## 6. The last unit when $M=4$ and $H=5$

Write $a$ for the twice-moving member of $S$. Write $U$ for the projection up to $\tau$ onto the three shares and the disks above $f$. Call a member of $S$ frozen if it has finished moving by $\tau$. We still assume no member qualifies for the lower replay in §5. In particular, when $k<s$, every member moving after $\tau$ is larger than $u_{k+1}$ and avoids $B$ thereafter.

There is one accounting detail about shifts. A new shared disk created by shifting a prefix can also be erased on the left for §4. In that case charge the **entire** old prefix cost, even the moves no longer used. Its new left count of $\lambda$ cancels the erasure debit of $\lambda$. Its right membership in the new union is retained. Never claim those prefix letters again as a bonus. No erasure is needed in the first, left-owned case of §4.

### If $U$ avoids $P$

For $B\ne I$, shift all of $U$ as in §5. For $B=I$ the same works if any frozen share lies in $D$. Otherwise all frozen members of $S$ are on $I$ at $\tau$. If no survivor has yet moved, transfer just the frozen moves as in §5. Even a two-move trajectory among them can be transferred since they used only common pegs. Remaining shares have unchanged positions in $D$.

Thus $a$ must move once before $\tau$ and once later. It has to be in $D$ at $\tau$. Neither single mover can have started on $I$: it would have to stay there until after $\tau$, or freeze away from $I$. Both therefore started on $X$. If no share touches $I$ up to $\tau$, the upper prefix is already confined to $D$, so use §4 directly.

Otherwise shift the projection through the **last** touch of $I$ up to $\tau$, keeping the remaining part forbidden. Peg $X$ is occupied by a share throughout this shift up to that last touch. Indeed if any single mover freezes, the last such move goes from $X$ to $I$, and $a$ must already have left $I$ if it started there. If neither freezes, both stay on $X$. All high letters in the shift therefore use the same two pegs of $D$ and can involve at most one disk. The suffix starting at the shifted board has the unshifted prefix on $D$ and then uses $P,D$.

If at least one share froze, at most two old shares and one new share survive. Apply §4. If neither froze, the shift ends with $a$ going from $I$ to a peg of $D$. Unless exactly one new share was made, §4 applies again. If that new disk moved at least twice during the shift, delete its first two moves from the original right path: it returns to its starting peg and moves again after the shift. Smaller moves are unaffected, and no other high disk moves between these two moves. The shorter right path gains two unused letters. To see that they suffice, gather all three on $I$ on the left, erase their four right letters and use ordinary tower removal on the right as in §5. The deleted pair does not affect the cut on the ordinary disks.

It remains to handle $B=I$, $k<s$, with the initial $S$ at $(I,X,X)$ or $(X,I,X)$. The only share on $I$ moves once before $\tau$ and once afterwards. Before its departure there is exactly one high move, say $h:Y\to Z$ with $D=\{X,Y,Z\}$. That disk moves again later. In the upper projection the first two letters are therefore $h:Y\to Z$ and $a:I\to A$ with $A\in D$. All four disks remain active after those two letters.

Consider the shift through these two letters. The upper arm then has four shares, hence $l=5$ is immediate by the free price. For $l\ge6$, §4 also settles the cases where the first exclusive resident on $D$ belongs to the left, the first two belong to the right, or some share exceeds the first exclusive. We need only the ordered ownership right then left, with both thresholds larger than $h$. Call the thresholds $f_2,f_3$. In particular, apart from $h$, all original exclusive residents on $D$ are larger than $h$ and are unchanged by the two letters.

**Use independent preparations.** Return to the left arm *before* making the shift. On the right drop the two letters, retaining their value **two** in the score. The part up to $\tau$ that remains is still forbidden and avoids $P$. Put $v=y-k$. The upper right path still moves $v+3$ disks, including $h$.

* If $f_2$ is on $X$ or $Z$, the original right residents $h$ on $Y$ and $f_2$ on its own peg are the two smallest exclusive tops on distinct pegs of $D$. Erase the three shares on the left and plant both ordinary virtual towers on these pegs there. Their gain $K_3(\lambda)$, together with the right price $A_4(v+3)$, suffices even without the two unused letters.
* Suppose $f_2$ is on $Y$. On the left use a tower of height $s'=l-1>4$ whose top four disks are the three small shares and $h$. At the original board put just $s'-4$ virtual disks on $Y$, larger than $h$ and smaller than $f_2$. Keep $h$ there throughout the original left path as it already was. In backwards preparation move $h:Y\to Z$ and collect the three small disks onto it. This costs **five** moves in all. In both starts take the smaller of the two on $X$ to $Y$, move their larger one to $Z$, then stack the two remaining disks in decreasing size on $Z$. The only disks using $I$ are below $f$. Choose the direction of the transfer of $s'$ on $Y,X,Z$ so that its initial transfer of four ends on $Z$. The five moves just described replace those first fifteen. Continue through the first move of the bottom. This adds $s'-3$ active disks on the left, including $h$, at cost $\lambda-15+5$. The gain over $A_5(x+3)$ is $\lambda(l-5)+10$.

For the latter case label $Y,X,Z$ by $0,1,2$. Gather the four disks on the right backwards onto $Y$, then move the new disk on the peg of $f_3$ to the remaining peg as in §4. The two letters that were dropped determine the starting board for this gathering. Its three-peg costs are

| Board after the two letters | 0112 | 1112 | 2112 | 1012 | 1212 |
|---|---:|---:|---:|---:|---:|
| $H_Y$ | 9 | 8 | 9 | 11 | 11 |

The right preparation uses only $D$. Use the ordinary forbidden-prefix bound, with no strict estimate for four disks. Over $A_4(v)$ we gain $3\lambda+2+\lambda-1-H_Y$. The two gains total
$$
 \lambda(l-5)+10+3\lambda+2+\lambda-1-H_Y
 =K_3(\lambda)+12-H_Y\ \ge\ K_3(\lambda)+1 .
$$
This proves (3) in the remaining case. In particular we did not both shift the two letters to the left and spend them on the right.

### If $U$ touches $P$

Only $a$ can do this. Its two moves go to $P$ and out, both before $t$, and $a<u_k$ because $u_k$ is still on $P$. In fact a larger share would be barred until $t$ or, if above $u_{k+1}$, until $\tau$. A smaller share cannot move from $t$ on by the failed qualification. The last move of $a$ cannot be onto $P$ since $u_k$ must leave. This also shows that a single mover cannot use $P$ here.

The final peg of $a$ must be $B$. Otherwise gather $S$ on $I$ on the left, erase their four letters on the right, and shift all high letters before $\tau$ to the left. These high letters avoid $I,P$ and their reversal is legal with the gathered disks on $I$. If $v$ right-exclusive disks remain after the shift and removal of the first $k$ ordinary disks, the suffix now uses at most **three** pegs: all remaining disks are larger than $a$ and avoid both its final peg and $B$. For $k=s$ the latter restriction is the original high restriction. Ignoring any new shares, $A_3(v)-D_4(v)=\mu(\binom{l-1}{2}+1-l)+1\ge1$. This covers the one-unit loss $H-M$.

Every share smaller than $a$ must also have finished before $t$, by the failed qualification. Its final peg must likewise be $B$, by the same three-peg argument. At $\tau$ no surviving share can be on $B$.

We use one small finite lemma. Write down just the three shares' boards $b_0,\ldots,b_j$ in $U$, at the start and after each of their $j\le4$ moves. In the gap corresponding to $b_i$, every high move has both endpoints in
$$
 E_i=D\setminus\{\text{pegs occupied by }b_i\}
$$
and we replace $E_i$ by the empty set if it has size less than two. We can keep **all** the high moves in each gap if we put the shares on a common-peg board disjoint from $E_i$ during that gap. Between gaps the shares may move freely on the four common pegs. They are smaller than every other common resident.

**Finite lemma.** With at most $j$ such moves, starting at $b_0$, one of the following is possible.

1. Make all gaps available and finish on $b_j$.
2. Make all gaps available with a free endpoint. All three shares have finished at $\tau$, and the **actual** $b_j$ occupies at least two pegs of $D$.

Here is a reproducible exhaustive proof. Relabel $I,X,P$ as $0,1,4$ and use $D=\{1,2,3\}$. From the four initial boards with $H=5$ and this $X$, list all legal three-disk paths through four moves on the five pegs. Only one disk may move twice, its moves must enter and leave 4, no other disk may use 4, and the path must include both moves. Set $B$ to its last peg. Require all smaller disks to have moved and finished on $B$, and every unmoved disk to be off $B$. This is a superset of the required projections. For the 64 common boards use their ordinary four-peg distances $d$ and the recurrence
$$
 c_{-1}(b_0)=0,\qquad
 c_i(u)=\min_w\{c_{i-1}(w)+d(w,u)\}
 \quad\text{if }u\text{ avoids }E_i ,
$$
with all other entries infinite. The [checker](../../checks/verify-replay-excursion.py) constructs and plays the witnesses. Of 431 projections, 403 have $c_j(b_j)\le j$. In each of the other 28, all three disks moved, the final board occupies at least two pegs of $D$, and $\min_u c_j(u)\le j$. The 28 reduce to 14 under interchange of 2 and 3. Their nonempty allowed pairs consist of repetitions of $\{2,3\}$ followed by repetitions of $\{1,e\}$ for $e=2$ or $3$. At the switch the shares can be put on $I$ and the remaining peg in at most four moves. These counts bound only a projection of three disks, with no bound on the number of high moves.

In case 1 replace $U$ by this common-peg realization when making a left preparation. The original unused letters pay for it. For $B\ne I$, or a frozen share in $D$, shift the entire altered prefix and use the left-owned case in §4. Otherwise $B=I$ and all frozen shares finish on $I$. The only survivors are single movers that have not moved yet. Transfer just the new small movements to the left, leaving the original high prefix on the right forbidden. The surviving shares have the same positions at both ends of the preparation even if moved temporarily. The common board on $D$ therefore agrees, and §4 applies to at most three shares. Charge the full cost even when deleting a temporary motion.

In case 2 shift the altered prefix to the left, activating every right-exclusive high disk moved in it. Remove those disks from the right suffix. No further left preparation is needed, so its endpoint need not match the actual one. In the **actual** suffix, high moves avoid $I$ and at least two pegs of $D$, leaving only $P$ and at most one other peg. At most one high disk moves there. The remaining right-exclusive disks are a tower on $P$, except possibly that one larger disk. If it starts elsewhere, its first move must be onto $P$. Reverse the direction of this edge and stop there, obtaining a tower replay since all the remaining ordinary disks had to leave $P$ before this move. This gives $D_4$ on the remaining count. As usual each shifted exclusive contributes the missing $\lambda$ on the left. This finishes the proof.

## 7. A stronger restriction at the second price

Take $l=5$, so $\mu=4,\lambda=8$, and now allow **any** number $z$ of shared disks. Orient as in §5. Put $a=|S|$, the number of shares below the first common exclusive $f$, and continue to count only their right moves in $M$. A failure would require
$$
 4\le a\le z\le10,\qquad 8(z-a)+M\le30,\qquad M<H.
$$
Moreover, **if $a=4$, then $5\le M\le8$**. In particular, knowing just $z\ge4$ understates the rank restriction.

Indeed $K_4(8)=86$ and $K_3(8)=31$. The two free scores suffice for $8z\ge86$. Erase all of $S$ on the right and plant the first virtual tower opposite $f$. This leaves a requirement of 31, against which the remaining double counts and erased letters give $8(z-a)+M$.

The main simplification is that (3) now holds at *every* overlap. For four or more shares $A_4(v+z)\ge D_4(v)$ already, and §4 treats the rest. Thus the $M\ge H$ and lower replay arguments of §5 still work, irrespective of how many shares exceed $f$. For any $a$, if no small share qualifies for the lower replay and $U$ avoids $P$, shift **all** of $U$ to the left. Every small share still moving on the right is above $u_{k+1}$ if $k<s$, with none if $k=s$. Hence the upper suffix avoids $B$ and is compatible on the three remaining common pegs. Use (3) with the updated counts, charging all previous preparation costs even on erasure.

For $a\le3$ only the excursion via $P$ could remain. The proof in §6 still applies. Additional shares above $f$ are just high disks. Those moving in the shifted prefix already active on the left bring no new credit and cause no reduction of the right-exclusive count. In the free-endpoint case they can be ignored in the right suffix. This proves $a\ge4$.

Here are details for $a=4$. The 256 four-peg boards give $H\le9$. Of these, 30 cost eight and six cost nine. In every one of those 36 boards the three smallest occupy at most two pegs. Assume $M=4$, so each moves once. From $t$ onwards include **all** qualifying disks in §5 with the ordinary lower group in real rank. If $r$ qualify, the credit is $4r+(4-r)=4+3r$. This suffices for $r\ge2$, and for $r=1$ unless $H\ge8$. The prefix $U$ avoids $P$ even with a qualifying disk: a single arrival on $P$ before $\tau$ would prevent the required departure at its boundary. When $r=0$ shift all of $U$ as above.

Suppose $r=1$ and $H\ge8$, calling the qualifying disk $c$. If it has already moved by $\tau$, the full shift works since every surviving small share is above $u_{k+1}$. Otherwise keep its sole move in the lower replay, gaining four, and remove $c$ from the upper suffix. We need it to be on $B$ at the shifted left board so that it cannot obstruct that suffix. If there already, shift $U$ as it stands.

All shares smaller than $c$ finished before $t$. If any finished off $B$, use the three-peg argument of §6, ignoring the extra shares above $f$ on the right. Here $A_3(v)-D_4(v)=9$ pays the whole shortfall $H-M\le5$. Otherwise all smaller shares have arrived on $B$, each in a single move. Their sources must be distinct: from the same source the smaller would have to go first and would then block the larger's arrival. There are at most two such shares, by the 36-board observation.

If there are none, move $c$ onto $B$ at the end of $U$ for one extra move. Otherwise, in the copy of $U$ used for the left preparation, replace the **last arrival** of a smaller share on $B$ by a gathering of $c$ and all its smaller shares onto $B$. This takes at most five moves on four pegs, since there are at most three disks. All other common residents are larger. The cost over the one replaced move is at most four. The remaining letters of $U$ are legal: the actual last arrival barred every larger disk from $B$ thereafter, and $c$ has only freed its old peg. This completes the shift, using at most the four points supplied by $c$. Apply (3). Thus $M=4$ cannot fail, proving the stated interval.

## 8. Reproduction

~~~sh
python -S checks/verify-replay-triple.py
python -S checks/verify-replay-excursion.py
python -S checks/verify-replay-excursion-alt.py
python -S checks/verify-replay-detour.py
~~~

The first script checks the three-peg distances for all 39 nonempty boards through size three. The counts at gaps $0,1,2,3$ are $25,8,4,2$. It checks 246 left preparations through level ten and both choices of the added right disk's peg. It verifies 3,696 legal shortenings with missing large slots in the paired patterns, including intervening stationary disks. A 0–1 shortest-path search counts smallest-disk moves in three-peg transfers through eight disks, with an extra state recording a turn reversal. A separate 64-board search finds 12 four-peg boards at distance five. It also verifies the five four-disk boards in §6 and 30 independent preparations. For §7 it checks the four-disk histogram and 72 last arrivals. The second script supplies the finite lemma of §6. The [third script](../../checks/verify-replay-excursion-alt.py) builds adjacency by comparing pairs of boards and searches by moves spent and gaps already covered. Its independently generated projections and classifications agree case by case. The fourth script checks ingredients of the earlier single-detour proof. None of these scripts verifies the unbounded induction.
