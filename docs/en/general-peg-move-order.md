# Which large moves have to precede the last use of a peg?

Let $d_u(k)$ be the cost of evacuating a tower of $k$ disks on $u$ pegs, leaving the source $A$ and a specified peg $X$ empty. Let $D_{u,q}(j)$ be the cost of moving $j$ disks from a tower into $q$ prescribed pegs outside the source. Fix any actual $k$-disk evacuation of length $M$ and any allowed final peg $V$. If $q$ pegs outside $A,V$ are absent from the moves that have to precede or include the last use of $V$, then for **every** $j\ge0$,

$$
                      d_u(k+j)\le M+2D_{u,q}(j).                 \tag{1}
$$

Here $1\le q\le u-2$. The added disks are fictitious. The inequality depends only on the large moves and which pegs they use. If the actual path also has smaller disks, first project them away. [Lean proof](../../lean/HanoiPegOrder.lean)

## Finding the required moves

Give every move its actual source and destination. Scan the moves **backwards**, initially marking only peg $V$. If either endpoint of the current move is marked, keep the move and mark both endpoints. Otherwise defer it. The kept moves are precisely the moves touching $V$ and their predecessors under the following ordering rule: two moves touching the same peg keep their original order. A peg is absent from this history if no kept move touches it.

Do all kept moves first, in their original order, then do all deferred moves, also in their original order. Any deferred move originally preceding a kept one has endpoints disjoint from those of that later move. Such adjacent moves commute: the two stacks used by either move are unchanged by the other, and their final boards agree. Swapping just these pairs gives the claimed reordering with the same length and final board. No deferred move touches $V$.

For example, let two disks start on $A$. The smaller moves $A\to B$, the larger $A\to C$, then the smaller $B\to U$ and the larger $C\to V$. Peg $U$ is used before $V$ settles in this chronology. The last two moves use disjoint pegs, so the use of $U$ can wait until afterwards. The backwards scan gives exactly this reordering. [Legality of the reordering and backwards scan](../../lean/HanoiPegOrder.lean)

## Parking on several pegs

Place $j$ new smallest disks above the large tower. Evacuate them onto the $q$ absent pegs for $D_{u,q}(j)$ moves. Do the kept large moves with the small disks fixed. At this point gather the small disks onto $V$: interchange $A,V$ in the reverse of the preparation path. Its starting configuration is unchanged since the parked disks occupy neither peg. This costs the same $D_{u,q}(j)$, even above the current large configuration. Do the deferred large moves. None uses $V$, so the small tower stays there. The result evacuates all $k+j$ disks and proves (1). The peg $X$ may be used for parking during preparation and is empty again at the end. [Lean proof for arbitrary parked configurations](../../lean/HanoiDirectSchedule.lean)

**Consequence for a first failure at any FS level.** Consider a shortest parent evacuation on $p=u+1$ pegs with $N$ disks. Choose its smallest final bottom $b$ and its peg $P$. The $k$ larger disks never use $P$. Project them to the other $u$ pegs and apply (1). Let $s$ disks finish on $P$, let $h=N-k-s$ be the number of smaller disks ending outside $P$, and let $m_i$ be the whole-path move counts of these $h$ outsiders. Projecting the pile on $P$ gives a full tower transfer. All three sets of moves are disjoint, so the parent length $L$ satisfies

$$
 L+2D_{u,q}(j)\ \ge\ H_p(s)+d_u(k+j)+\sum_{i=1}^h m_i .       \tag{2}
$$

Take $j=h$. At a least failing tower size $N+1$ across all peg counts, the tower sizes $s$ and $k+h+1$ are both smaller. They add to $N+1$ and thus give an admissible FS split. Since the parent beats FS by at least one evacuation move, (2) implies

$$
                         \sum_{i=1}^h m_i < 2D_{u,q}(h).          \tag{3}
$$

Each outsider moves before $b$ first leaves $A$ and again afterwards: its final bottom is at least $b$ and still sits on $A$ at the cut. Thus $\sum m_i\ge 2h$. If $h\le q$, each of the $h$ fictitious disks parks on a separate peg in one move, contradicting (3). Consequently **fewer than $h$ pegs outside $A,V$ can be absent from the history of any allowed final peg $V$** in a first failure with $h>0$. For $q<h\le q(2u-q-1)/2$ the exact preparation cost is $2h-q$. In this range (3) requires $\sum m_i\le 4h-2q-1$. These conclusions apply regardless of how many times the actual outsiders visit $P$. [Final-bottom property and cut](general-peg-waiting-disks.md) · [Exact preparation costs](general-peg-evacuation.md#exact-distance-to-a-set-of-destinations)

The same test allows **any occupied final pile** $P$ and **any subset** of outsiders that avoids $P$ throughout. Charge the remaining outsiders at their actual move counts. Deleting a disk removes all its events from the backwards scan, including dependencies transmitted by those events. If the reduced history now misses $q$ pegs, apply (1) to the reduced path, increasing $h$ by the number deleted. Inequality (3) must still hold with this enlarged set of exceptions. The two-moves-per-outsider conclusion requires the original rank argument; an additionally deleted disk contributes its own actual count. Lean verifies (2) on the original parent move list, and verifies (3) from the strictly smaller FS hypotheses. The Lean statement allows any witnessed preparation price $G$ on the absent pegs. [Parent split and first-failure theorems](../../lean/HanoiParkingSplit.lean) · [Exact accounting after deleting chosen ranks](../../lean/HanoiPegOrder.lean)

**A case at six pegs and 41 disks.** The FS construction takes 305 moves, or 152 for the evacuation of 40 disks. Suppose $k=19$, $s=17$, so $h=4$. If any allowed $V$ misses two other non-source pegs in its history, use $j=6$ in (1). On five pegs put four disks on the first parking peg in seven moves and the remaining two on the second in three moves. The five-peg lower bound $d_5(25)=103$ then forces $M\ge103-20=83$. The other disks cost at least $H_6(17)+2h=65+8$. Thus $L\ge156$, excluding this case. To remain a candidate, **every** allowed $V$ must have used at least two of the three pegs other than $A,V$ in its history. The general question at 41 disks remains open here. Lean verifies the 83-move implication with the five-peg lower bound as an explicit hypothesis. [Finite five-peg input](finite-search.md#from-a-transfer-to-an-evacuation) · [Six-peg base values](general-peg-evacuation.md) · [Lean numerical implication](../../lean/HanoiPegOrder.lean)

In the same 41-disk case, the restriction survives deleting **any one** of the 19 larger disks. If two pegs were now absent, put seven fictitious disks there at cost twelve: four on one peg in seven moves, then three on the other in five. The 18 remaining large disks plus seven fictitious disks again give 25 disks. Thus the remaining large moves cost at least $103-24=79$. Adding the deleted disk's own moves, the 65 moves of the final pile and the eight moves of the four original outsiders gives at least 153. This rules out a short parent even when the deleted disk moved only once.

## Replaying actual outsiders with one move each

There is a separate test even when all pegs occur in the history. Fix the chronological order of the projected large moves and number them $1,\ldots,M$. At the first departure of $b$, choose outsiders $i$ that are on $U_i\ne A,P$ and finish on $V_i\ne U_i$. Every $V_i$ finishes with a large disk, since $b$ was the smallest final bottom. Put $a(Q)$ equal to the first large move touching $Q$ (or $M+1$ if absent), and $z(Q)$ equal to the last such move (or zero). Seek exactly one move $U_i\to V_i$ per chosen disk. A move in gap $t_i$, after $t_i$ large moves, needs

$$
                        z(V_i)\le t_i < a(U_i).
$$

Order disks on a common source smallest first and disks on a common destination largest first. Add the corresponding directed edges between their moves. There is a legal interleaving **if and only if** this graph has no directed cycle and, for every disk $d$,

$$
                     \max_{i\preceq d} z(V_i) < a(U_d),
$$

where $i\preceq d$ includes $d$ itself and every predecessor. Necessity follows from legality on each peg. For sufficiency assign the displayed maximum as the gap of $d$ and use a topological order within each gap. On a peg used as both source and destination all departures precede all arrivals: that peg receives a large disk from the initial tower, so its first large use is no later than its last. The large moves are unblocked by the gap inequalities, and the two rank orders make all small moves legal. In particular, with distinct source pegs, it suffices to verify the inequalities for each disk on its own: move at $z(V_i)$, breaking ties on a common destination largest first. Individual feasibility can fail to imply joint feasibility when sources coincide. [Lean realization of a compatible order](../../lean/HanoiDirectSchedule.lean) · [Independent comparison with legal interleavings](../../checks/verify-direct-schedule.cjs)

If $j$ outsiders pass the test, preparing their cut positions on $u$ pegs for $G$ moves gives $d_u(k+j)\le M+G+j$. With distinct sources $G=j$. With $j\le p-2$, compressing their actual prefix gives $G$ no larger than their prefix move count. Thus a disk with $w_i$ actual suffix moves can contribute $w_i-1$ saved moves, even if its original route never took the two-move form $U_i\to P\to V_i$. The remaining obstacle is to control paths in which the needed pegs are all present in the dependency histories and the rank orders or time windows prevent enough direct replacements. [Prefix compression and saved moves](../../lean/HanoiGuardedVisitors.lean)
