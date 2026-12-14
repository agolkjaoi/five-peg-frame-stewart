# Two shared disks in the six-peg replay inequality

[Projection criterion](replay-layers.md) · [Tower removal and notation](general-peg-replay.md#5-removing-a-tower-on-one-arm) · [Local checks](../../checks/verify-two-shared.py) · [日本語](../replay-layers.md)

The [Lean proof of `single_survivor` and `second_threshold`](replay-residue.md) establishes the rank interval here when the smallest exclusive threshold precedes all shared disks. The remaining claims below are manuscript arguments. The [follow-up manuscript](replay-detour.md) treats the configuration isolated here.

**Conditional manuscript argument.** Assume the free-arm and tower estimates up to five pegs in the previous notes. The following narrows the possible two-shared-disk failures of $Q_6$. It does not assume $V_3$ in general, which [fails](replay-layers.md#4-why-the-original-v3-is-false).

Write $P$ for the special peg available only on the right, $Q$ for the special peg available only on the left. List the four other pegs in the order of their first exclusive disks, with empty thresholds last. When there are exactly two shared disks $a<b$, a failure must satisfy all of the following, up to exchanging the arms.

* The first three exterior owners are left, right, left. The shared disks satisfy $f_1<a<b<f_2$.
* Disk $a$ starts on peg 2 and $b$ on peg 3 or 4 in that order of pegs.
* Each shared disk moves exactly once on the **left**.

The [rank-order criterion](general-replay-finite.md#4-reordering-the-retained-disks) adds a necessary reachability condition to this alternating case. The [split case](replay-split.md) also requires a path on the right, weighted cut bounds on both arms and, at the first index, a single right move of the larger shared disk. These conditions do not establish the existence of a failure.

[Test S of the index-zero manuscript](six-price-zero.md) excludes the alternating case at the first index using an additional computer search. The later [strict suffix argument](replay-detour.md) covers this case at every index, subject to the manuscript proof below.

## 1. A right arm with two small shared disks

Use $q=4$ or $5$ pegs on the right, consisting of $P,I$ and a set $D$ of $q-2$ pegs. The ordinary low disks start as a tower on $P$. The two small shared disks $a,b$ may interleave them in rank. High disks exceed all of these and avoid $I$. Others on the left are fixed obstacles during the right path. As in [the previous reduction](general-peg-replay.md#5-removing-a-tower-on-one-arm) seek

$$
 g+B_R\ge D_q(y),
$$

where $y$ counts right-exclusive disks and $g$ is the gain from a left preparation on $I,D$. The left suffix estimate will be used just once, after all preparations. We require that the two small disks can be gathered on $I$ using $I,D$, ignoring the high disks: all exterior disks other than the pair are larger. For $q=4$ high shared disks on $D$ are allowed. For $q=5$ assume there are none. The only case needing work has both small disks moving once each on the right and their gathering cost equal to 3. Indeed otherwise the right letters pay for gathering and the ordinary tower-removal argument applies. Without small shared disks, that argument at $q=4$ only needs $V_2,V_1$ even with high shared disks. At $q=5$ the initial call then has no shared disks.

The two initial shapes at cost 3 are $a$ on $I$ and $b$ on $J\in D$, or both on $J$. If both start on $J$, $a$ necessarily moves before $b$. In the split case $a$ cannot finish on $I$. In the stacked case both cannot finish there either, since $a$ would block $b$. They may finish together elsewhere.

### The cut

Index the ordinary disks by increasing size $u_1,\ldots,u_s$. Select the largest $k$ for which all $u_1,\ldots,u_k$ move from the first departure of $u_k$ onwards, and call this start $t$. If $s=0$ take $k=0$ and $t$ at the start. For $k<s$ let $\tau$ be immediately before the first departure of $u_{k+1}$. Otherwise let $\tau$ be immediately before $t$. A move at the start is included in the replay.

If $k<s$, some ordinary disk through $u_k$ stays on a peg $L\ne P$ from $\tau$ onward. Otherwise $k+1$ would work. If $k=s$, put $L=I$ to record the peg the high disks already avoid. In this latter case we will only use $L$ for the high disks.

Retain the first $k$ ordinary disks from $t$, earning at least $\mu k+(F_q(k)-1)/2$ for $k>0$, or zero for $k=0$. The omitted ordinary moves give the tower clearing bound even with other disks present, by projection. As in the earlier note it now suffices to obtain $D_{q-1}(y-k)$ for the rest.

### If an extra disk can be retained

If one small shared disk moves at or after $t$ and is smaller than $u_{k+1}$ (no rank restriction for $k=s$), retain that move with the ordinary lower group, in its actual rank. All later upper replays begin at or after $\tau$ and use only letters originally above this added disk. The retained lower group fits because its smaller members follow their actual trajectories there.

Use the ordinary reduction after projecting out the two small shared disks on the right, with the left first gathering them on $I$ in backward time. Its subsequent backwards preparations avoid $I$. Adding the retained move to the lower replay improves the two erased letters to $2+\mu-1\ge3$, paying for the gathering. This also treats $s=0$.

### If neither disk qualifies

Before $\tau$, project onto the two small shared disks and the high disks, obtaining $U$. It avoids $P$. For high disks and shared disks above $u_{k+1}$ this follows from that disk on $P$ when $k<s$. Any other shared disk moving before $\tau$ must have moved before $t$, or it would qualify. Its sole move cannot end on $P$: it would either land on a smaller $u_k$ or stay above $u_k$ and prevent its departure. The argument for $k=s$ uses this same observation.

Transfer $U$ to the left as a reversed prefix. Its letters are paid by the unused right letters. Each previously right-exclusive disk moved there adds $\lambda$ to the left estimate and reduces the right-exclusive count by one. A formerly shared disk moved in $U$ still counts only once in the left active set. All these statements use the actual common board at $\tau$ after ignoring the lower ordinary disks. In particular either small disk moved in $U$ has become left-exclusive and is a fixed obstacle on the new right suffix. Call it frozen. Every still active small shared disk is larger than $u_{k+1}$ if $k<s$, so it avoids $L$ on that suffix.

**When $L\ne I$.** The right problem has one fewer peg. The remaining ordinary tower starts on $P$ and high moves still avoid $I$. All further left preparations may use $I,D\setminus\{L\}$. At three right pegs the exclusive projection alone suffices. High disks can move only on the two pegs other than $I$, so at most one high disk moves. If it starts off $P$ its move onto $P$ clears the same two pegs as a tower bottom departure, and its edge can be reversed to obtain a tower replay. Otherwise use the initial tower directly.

At four right pegs use the following cases. If both small shared disks remain, their positions are unchanged and their sole moves are still ahead. Recurse on the four-peg version of this argument, now allowing high shared disks. If neither remains use ordinary tower removal. If one remains and no smaller frozen disk is on $I$, use its one right letter to put it on $I$ in the backward preparation, then use tower removal. To justify this last move, a smaller frozen disk cannot be on the source since the remaining disk must move. If a smaller frozen disk is on $I$, it blocks every larger disk there for the whole suffix. Take only the ordinary disks smaller than that blocker as low. All other active disks, including the remaining shared one, now avoid $I$ and count as high. This is the ordinary four-peg removal with high sharing.

**When $L=I$.** The suffix after removal of the lower group uses $P,D$. For $q=4$ it suffices to use $V_2$ on $D$. For $q=5$, if a frozen disk lies in $D$, it is a left-exclusive disk smaller than all remaining shared disks there, or such a disk exists on that peg. Indeed if $a$ is still active then it did not start on $I$ (otherwise the fixed disk there prevents its move), and from a common stack $b$ cannot have moved first. When $k=s$ both small disks have already moved. Thus the established early-exclusive case of $V_3$ suffices, including any new sharing of high disks. Apply the free estimate on the right suffix and add the gains as in Case A of the preceding note.

The last possibility for $q=5$ has no frozen disk in $D$. Here both small disks originally formed a tower on $J$. In the split shape $a$ must have left $I$ and cannot finish there. In the tower shape either neither has moved or just $a$ has moved to $I$. In this case **do not shift the high prefix to the left**. Keep it as a forbidden prefix of the right upper replay. If $a$ went to $I$, transfer only this one reversed move to the left, paying for it with its discarded right letter. The other upper letters before $\tau$ use only $D$: high disks avoid $I,P$ and no other small shared move occurred there. We now have the original high disks, with no high sharing, and at most two small shared disks on $J$. With one, use the projected one-disk criterion. With two, use the [stacked case on three exterior pegs](replay-layers.md#3-using-an-initial-transfer-already-present), or the ordinary projection criterion if the packet falls later in the order. To see the latter, with just two exterior pegs remaining $\lambda z\ge K_2(\lambda)$, so stop before that packet. These applications give exactly the missing $K_3(\lambda)$ between the free and tower prices, including any erased letters. They require only a prefix avoiding $P$. The left projection in this last branch is on the initial unaugmented arm or that arm with the one reversed move of $a$. The only possible erased shared disk in the latter case is $b$, so no count of an already paid prefix letter is reused.

This proves the stated right-arm reduction. In recursive calls the projected criterion requiring an erasure on the left was used only for the initial $q=5$ case. All smaller cases use actual preparations and right replays.

## 2. Location of the remaining pair

At six pegs the [projection criterion](replay-layers.md#2-a-criterion-for-any-peg-count) leaves only the first or second packet, each followed immediately by a change of owner. The first packet is handled by §1 with $q=5$. In the second, there are only three exterior pegs from its threshold onwards, so the stacked shape is covered by the transfer in the preceding note. The smaller shared disk must therefore be on peg 2. Both move just once on the arm opposite the owner of peg 2.

Suppose pegs 1 and 2 are both left-owned. Apply ordinary tower removal at peg 1. Its Case B reduces to $q=4$ with high sharing allowed and no small sharing. In Case A shift the forbidden prefix on the last three exterior pegs to the left, exactly as for $U$ above. Peg 2's exclusive remains in place. The two shared disks each moved only once on the right. Any of them moved in this prefix becomes left-exclusive. No new right-exclusive disk smaller than peg 2's original exclusive can appear on these pegs, since the prefix avoids $P$. Thus take the smallest exterior exclusive, necessarily left-owned. Any shared high disks created by the shift exceed it. At most two smaller shared disks remain, each with its unique right move still ahead. Apply §1 at $q=4$ if both remain, and the one-move gathering or ordinary four-peg removal otherwise. This excludes equal ownership of pegs 1 and 2. The change of owner after peg 2 gives the claimed alternating order.

## Scope of the tests

`python checks/verify-two-shared.py` checks the cut and frozen-disk alternatives on the low projection for sampled four- and five-peg paths. It found examples with two once-moving disks ending together away from $I$. The proof above uses only the weaker statement that both cannot finish on $I$. No score optimization or general induction is certified by that test.
