# Shared disks, ordered projections, and an obstruction on three pegs

[日本語](../replay-layers.md) · [Definitions and earlier reduction](general-peg-replay.md) · [Projection tests](../../checks/verify-replay-layers.py) · [Counterexample checker](../../checks/verify-virtual-obstruction.py)

This research note proves cases of the intermediate inequality $Q_p$ for arbitrary peg count, conditional on the free-arm bound at the preceding peg count. It also disproves the unrestricted preparation assertion $V_3$ in the earlier note. The counterexample is specific to that auxiliary assertion. The Frame–Stewart problem remains open in this work.

The [formal proof for zero or one shared disk](replay-residue.md) now gives these cases unconditionally for six pegs, using the [five-peg result](five-exact.md). The other arguments below retain their stated hypotheses.

## 1. What a projection buys

Keep the [notation of the preceding note](general-peg-replay.md#1-constants-and-statement). Each arm uses $q=p-1$ pegs, of which $d=q-1$ are exterior, i.e. accessible to both. Let $x,y,z$ count the disks active only on the left, only on the right, and on both. Write $m=x+y+z$. The two free bounds, when the active counts add up to $m$, fall short of $Q_p$ by exactly $K_d(\lambda)$.

On either arm we may erase every letter of a disk, retaining its contribution to the original length. A preparation on the exterior pegs alone avoids that arm's special peg, so the [suffix lemma](general-peg-replay.md#2-a-free-arm-with-an-entire-prefix-forbidden) applies after erasure. A disk retained on both arms gives an extra $\lambda$ from their two active counts. Consequently, if we retain every disk at least once, the sufficient inequality is

$$
 \lambda z_{\rm both}+\sum_{\text{arms}}\bigl(M+\lambda u-C\bigr)
 \ \ge\ K_d(\lambda). \tag{1}
$$

Here $M$ counts erased letters, $u$ counts new disks activated by preparation and $C$ is its length. This accounting uses independent replays on the two projected words. A discarded shared disk is absent from the projected board on that side, so it cannot obstruct a virtual tower there. A replay uses no more disks than the original arm.

## 2. A criterion for any peg count

Remove disks inactive on both sides. At the common board call a disk exclusive if it moves on just one side. Each exterior peg with exclusive disks has a unique owner, since a smaller opposite exclusive would be stationary when a larger one had to leave. Each shared disk on that peg is smaller than its first (smallest) exclusive disk. Order the exterior pegs $1,\ldots,d$ by increasing first exclusive $f_i$. Append pegs having none and give them arbitrary owners. Treat their thresholds as successive artificial values above all original disks. For indexing take $f_0$ below every disk.

For $1\le i<d$ let $Z_i$ consist of shared disks between $f_{i-1}$ and $f_i$. They all start on $D_i=\{i,\ldots,d\}$. Put $r_i$ equal to the last peg of the consecutive run of owners starting at $i$. Let $C_i$ be the cost of parking this packet entirely on $\{i,\ldots,r_i\}$ using $D_i$. Use a joint legal plan on each arm in increasing $i$, allowing earlier packets to remain in the same run. Let $M_i$ be its number of letters on the arm **opposite** the owner of $i$.

**Criterion.** For any $0\le k\le d-1$ it suffices that

$$
 \sum_{i=1}^k(M_i-C_i)+
 \lambda\left(z-\sum_{i=1}^k|Z_i|\right)\ \ge\ K_{d-k}(\lambda). \tag{2}
$$

Only the free bound on $q$ pegs with exterior preparations is assumed. In particular $Q_p$ follows if each packet can be parked for at most its erased move count. At $k=d-1$ the residual constant is zero.

**Proof.** For each $i\le k$, retain $Z_i$ on its owner's arm only, and insert a virtual tower on the other arm at peg $i$. Choose ranks immediately below $f_i$, greater than all original disks smaller than $f_i$ and all earlier towers. On a peg without exclusives use ranks larger than all original disks. In the original path on the opposite side the stationary $f_i$ prevents any larger move from touching that peg. The virtual tower can thus stay there. Projection may remove the obstacle itself, but the original letters still obey this restriction.

Construct each preparation **backwards** from the projected starting board. For $i=1,\ldots,k$, park packet $Z_i$ on its owner's side for $C_i$ moves. Later packets and towers are larger. Earlier packets from a different run finish outside $D_i$. Earlier packets in the same run may obstruct a later operation, so the costs must come from a joint legal plan. Using the single target $i$ for each $Z_i$ keeps earlier packets outside $D_i$.

Now process the towers in descending order of $i$. When the opposite arm uses $D_i$ for the tower at $i$, no earlier retained packet on that arm can be present on $D_i$. Indeed its run must end before $i$, since the owners differ. Later packets and already moved towers are larger. The tower at $i$ can therefore be moved until its bottom first moves, using just $h=d-i+1$ pegs. For $h\ge3$, height $T_{h,l-1}$ gives gain $K_h(\lambda)-K_{h-1}(\lambda)$ as in [the virtual tower calculation](general-peg-replay.md#4-virtual-towers-on-a-common-set-of-pegs). For $h=2$ use one disk. Reverse the constructions for the prefixes. The gains telescope to $K_d(\lambda)-K_{d-k}(\lambda)$, which proves (1) by (2).

### Consequences with no search

* If each packet has at most one disk, park that disk on peg $i$ in at most one move. In particular **any two arms with at most one shared disk satisfy $Q_p$**, subject to the lower-peg hypothesis.
* Another sufficient condition is at most one nonempty packet per run with $|Z_i|\le r_i-i+1$. Leave those already on the run in place. Move the others in increasing size order to distinct targets free of that packet. The number of available targets suffices and $C_i\le |Z_i|\le M_i$.
* If only one owner occurs, assign all ownerless pegs to it. Every packet is already parked, regardless of size.
* With exactly two shared disks a failure requires both in a single packet $Z_i$, $h=d-i+1\ge3$, and $r_i=i$. Otherwise the singleton rule, the one-packet parking rule or stopping before the last two pegs suffices. In addition $M_i=2$ and the two-disk gathering cost onto $i$ must be 3. If the larger disk is already there the cost is at most 1. If the larger is elsewhere, the smaller must start either on peg $i$ or on top of the larger for cost 3. In any other position two direct moves suffice.

## 3. Using an initial transfer already present

Here is another way to handle a packet of $w$ shared disks. For simplicity assume it is the only nonempty packet, at $i$, and it is stacked on a peg $J>i$. Let $h=d-i+1\ge3$. Suppose $1\le w\le T_{h,l-1}$ and no virtual tower on the **opposite** arm at indices $i<j\le J$ needs to be moved. This last condition holds if all those indices with towers have owner opposite to the owner of $i$.

Keep this packet on **both** arms. On the owner's arm transfer it onto peg $i$ at cost $F_h(w)$. On the opposite arm its peg $J$ does not interfere with later towers by hypothesis. Choose a tower height $t$ on the optimal linear segment so that a first transfer of $w$ disks is part of the FS construction through its bottom move.

To see that this is possible, choose $1\le j\le l-2$ with $T_{h,j}\le w\le T_{h,j+1}$. Set $e=w-T_{h,j}$ and $t=T_{h,l-1}+e$. Split along the same-peg child down to level $j$, keeping offset $e$ in that child and offset zero in the other. Child widths are increasing with level, so this fits. Each split is optimal by [the FS increment argument](general-peg-propagation.md#the-gain-in-a-single-split). On three pegs use the ordinary split $t-1,1$. By permutation of the other pegs the first transfer can end on $J$.

Use only $t-w$ virtual disks on peg $i$. Start with the $w$ actual shared disks already on $J$, in exactly the position after that first transfer. The rest of the cost through the bottom move is $(F_h(t)+1)/2-F_h(w)$. Thus the tower gain together with the packet's extra active count and the other side's transfer is

$$
 \lambda(t-w)-\left((F_h(t)+1)/2-F_h(w)\right)
 +\lambda w-F_h(w)=K_h(\lambda)-K_{h-1}(\lambda).
$$

All earlier towers have smaller ranks and may be processed as usual. In particular if the last three pegs contain the sole nonempty packet at their first threshold, two shared disks stacked together are covered: either the next owner agrees so they can park on two pegs, or the next tower is on the other arm. With two shared disks the only remaining three-peg obstruction to these criteria has the **smaller** disk on the first peg and the **larger** on a different peg.

## 4. Why the original V3 is false

Use the earlier $V_3$ with no erasing on either side. At level 4, $\lambda=4$ and $K_3(4)=11$. Let $D=\{A,B,C\}$. Use additional pegs $I,Q$ on the left and $P$ on the right. Number disks from 1 upward in size. At the common board the lists from top to bottom are

| Peg | Disks |
| --- | --- |
| $A$ | $1,3,4,5,6,11$ |
| $B$ | $2,7,8,9,10$ |
| $C$ | $12$ |

The left path moves $1:A\to Q,\ 2:B\to I,\ 1:Q\to I$, transfers $3,\ldots,6$ from $A$ to $B$ via $Q$, moves $11:A\to C$, and transfers $3,\ldots,10$ from $B$ to $Q$ via $A$. The right path uses

$$
 1:A\to P,\quad 2:B\to C,\quad 2:C\to A,\quad
 2:A\to B,\quad 1:P\to B,\quad 12:C\to P .
$$

The two shared disks are 1 and 2. The demanded gain is $11-4\cdot2=3$. Analyze each prefix backwards from its original board.

**Left maximum 0.** A new disk stationary at $A$ or $B$ during the original arm must lie beneath the original active stack there. At $C$ it must be larger than disk 11 because disk 11 arrives. Thus every new disk is larger than disks 1 through 10. Before the first new move at least four of disks 3 through 10 have moved, since every edge touches $A$ or $B$. For one new disk this already costs at least five moves. For $k\ge2$ new disks, projection onto those disks and disks 1 and 2 requires all of them to move. A stationary small disk would leave just two pegs for the new disks. The projected length is at least $1+2^k$ by the three-peg essential bound, in addition to the four moves just counted. This exceeds $4k$ for every $k\ge2$. Use the empty prefix.

**Right maximum 2.** Every new disk is larger than 2, which touches every peg of $D$ during the original arm. One new disk costs at least two moves since 1 and 2 start on different pegs. For $k\ge2$ project as above. The length on the $k+2$ disks is at least $2+2^k$. Indeed equality in the usual bound $1+2^k$ requires the smallest $k$ disks to start as a tower. At a largest move the other disks form a tower and, on one side, the second largest must move. This forces a complete transfer of the smallest $k$ between those two moves, with no other moves available at equality. The two shared disks start split. Therefore $4k-(2+2^k)\le2$. For attainment, insert a disk between sizes 2 and 3 on $A$ beneath 1, move 1 to $B$ then that disk to $C$ in the backward preparation. Its forward prefix has gain 2.

The combined maximum is exactly 2. For the projected criterion in §2, the only nonempty packet has owner left and the right arm erases five letters. Three moves gather disks 1 and 2 on $A$ by moving 1 away, moving 2 to $A$ and returning 1. Thus the same board causes no difficulty for (2).

## Checks and limits

Run `python checks/verify-replay-layers.py` and `python checks/verify-virtual-obstruction.py`. They test 431 nested transfers and 4,280 pairs of preparations, follow the two concrete arms and search the projected three-peg costs through four additional disks. The all-size bounds in §4 use the argument above. The projections and parking estimates leave unresolved configurations with several shared disks. They give no general finite cutoff or complete FS proof.
