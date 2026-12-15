# Cutting a six-peg path and moving a preparation between arms

[日本語](../replay-switch.md) · [Proof map](six-replay-five.md) · [Lean conclusion](../../lean/HanoiFreeConclusion.lean) · [Worked test](../../checks/CheckReplaySwitch.lean)

Lean proves the path decomposition, the transfer of a preparation, the asymmetric four-peg estimate and all positive-index six-peg prices. [Results and checks](#results-and-checks) explains the separate verification of the starting line.

## How copying doubles a lower bound

For a [replay](../../lean/HanoiReplay.lean), record just the unordered pair of pegs used by each move. Select a subsequence in its original order. The orientations and disk ranks can change, provided the new moves form a legal path moving every one of the new disks at least once.

Take two legal paths $L,R$ from the same board, omitting distinct pegs $P,Q$ respectively and together moving every one of $m$ disks. [`PairPrice`](../../lean/HanoiReplaySupport.lean) asks for replays $X,Y$ of the respective arms on $i,j$ disks such that their lengths satisfy

$$
 2\mu m+|X|+|Y|\le |L|+|R|+\mu(i+j)+D .
$$

Given $\Gamma_6(s)\ge\mu s-K$ at every size, we have $|X|+|Y|\ge\mu(i+j)-2K$. The replay counts cancel and $2\mu m\le |L|+|R|+2K+D$.

[The initial decomposition](../../lean/HanoiReplayCut.lean) starts with an arbitrary essential path. Its arms may share the central move. They need a common starting board only on the larger disks. The smaller disks all move on both arms, so they can be reinserted into the replays obtained after projection to the larger disks. The arms charge at most one extra move, giving $\Gamma_6(n)\ge2\mu n-(2K+D+1)$ by `Support.double`.

For example, $\mu=4,\ K=85,\ D=194$ gives $2K+D+1=365$, so 71 disks require at least $8\cdot71-365=203$ moves. The cuts and copying below establish the replay inequality **after** the two arms have been obtained.

## Choosing the cuts

The two arms start from the same board. Let $P$ be the peg omitted on the left and $Q$ the one omitted on the right. For a failing pair the virtual-tower argument `exclusive_peg` supplies an exclusive resident on a common peg. The theorem `orient` chooses the smallest such disk $f$ and, if necessary, swaps the arms so $f$ moves only on the left.

[`locate`](../../lean/HanoiReplaySwitch.lean) works on the right arm. A time means the board immediately before the indexed move. A disk is live if it moves at or after that index.

1. Call the right-active disks below $f$ starting on $P$ ordinary. Let $b$ be the first ordinary disk whose initial departure finds a smaller right-active disk already finished. Call the departure time $\tau$. Use $b=f$ if there is none.
2. Take $t$ just before the first departure of the largest ordinary disk below $b$, or zero if there is none. Set $\tau=t$ for $b=f$.
3. If some right-active disk below $b$ has finished at $t$, cut in size at the smallest such disk, use its peg as $B$ and put $v=t$. Otherwise cut at $b$. In this latter case, if $b\ne f$, stop on the earliest last move of a low disk. Its time $v$ satisfies $t\le v<\tau$ and its destination is $B$. If $b=f$ and all are live, use $v=t$ and the peg of $f$.

For the resulting rank boundary $r$, the group $G$ consists of **right-active disks below $r$ in the original indexing**. Left-only ranks may be interspersed. All of $G$ are live at $v$. Upper moves avoid $P$ before $v$ and avoid $B$ from $v$ onwards. If there is an ordinary disk in $G$, all of $G$ are off $P$ immediately after the move at $t$.

## Preparing the other arm

Write $k$ and $g$ for the ordinary and shared counts in $G$. Choose $j$ shares $J$ that stay off $P$ through a board $\beta\le v$.

- [`Cut.copy`](../../lean/HanoiReplayCopy.lean) copies the actual moves of $J$ and all upper disks through $\beta$. From $\beta$ up to $v$, `weave` inserts any schedule for $J$ that clears the endpoints of each upper move in order, uses only common pegs and ends on $B$. With $W$ the combined cost of the initial copy of $J$ and its new schedule, and $H$ the upper prefix length, the preparation has exactly $H+W$ moves.
- [`Cut.shift`](../../lean/HanoiReplayShift.lean) reverses this preparation and prepends it to the left. After projection the prepared left arm and the upper right suffix start from a single board. Only retained letters of the original left path are available for replay on the left.
- `restore_low` inserts the actual low moves into any replay of the upper right suffix. In `Cut.pay` the $H$ unused right letters cancel the $H$ copied letters charged on the left.

Let $L$ count low moves before $v$ and $E$ count original left moves of erased disks. Write $t'=l-4$ for the price index, distinct from the cut time $t$. With $\mu=2^{t'+1}$ and $C_q=K_q(\mu)+q-1$, the sufficient inequality `Budget` is

$$
  2\mu(k+g-j)+W+C_4 \le \mu(k+g)+L+E+C_5 .
$$

`six_erased_credit` bounds $E$ from below by projecting the erased shares to a five-peg play. At level 5, `level_five_constants` checks the original charge 194, the staged charge 169 before the preparation length, and $C_5-C_4=25$.

## Bounds on actual intervals

[`read_actual`](../../lean/HanoiReplaySwitchIntervals.lean) proves that the projected low trajectory satisfies the requests emitted by the upper moves in their original order. When an interval requests all four common pegs, `Cut.six_interval` supplies a rank $s$ within $G$. Let $d$ count ranks at or above $s$ in $G$ starting the interval off $P$. For all $a,b\ge0$,

$$
 2^{a+1}s+2^{b+1}d \le
 \text{moves of }G\text{ in the interval}+K_5(2^{a+1})+K_4(2^{b+1}).
$$

The slopes can be chosen independently after the split. Adjacent intervals can share an upper move without charging any low move twice, by `overlap_cost`.

## Constructing and pricing schedules

[The first-cut bound](../../lean/HanoiReplaySwitchBounds.lean) separates the ordinary moves before $t$ from every move of a share. Write $s$ for the share moves before $t$ and $m$ for all low moves from $t$ through the last move before $v$. Projection of the ordinary tower gives $2(L-s-m)+1\ge H_5(k)$. The supporting line then gives $L-s-m+C_5-C_4\ge\mu k$. If the empty choice fails, $s+m<\mu g$, so at least one share is present.

Suppose all low disks gather on $P$ at an observation. Include the move at $v$ to ensure that every original resident of $P$ in the group moves. If a disk has yet to move at the observation, every smaller disk must move afterwards to clear it. No larger disk could have reached the same peg by moving before the observation. Thus either all disks have moved before the observation or all must move afterwards. The tower bound in that direction pays for the empty choice. Consequently, in a remaining case at least one low disk is outside $P$ at every board through the one immediately after the switch move.

[The scan](../../lean/HanoiReplaySwitchScan.lean) stops at the first request completing the four common pegs, then starts again on that same request. Each completion forces all disks initially outside $P$ in the low group to move within the interval. Their projection is a five-peg essential play. The last request overlaps, while the low costs add. The [test](../../checks/CheckReplaySwitchScan.lean) gives a legal path with requests $12,34,12$, two completions and two low moves.

[The route construction](../../lean/HanoiReplaySwitchRoute.lean) keeps a representative on a missed common peg until each completion. For $q$ completions it uses at most $q+1$ changes, including the final move to $B$. Gathering $j$ shares and following the route as a tower costs at most $(q+3)F_4(j)$.

[Entry costs](../../lean/HanoiReplaySwitchEntries.lean) pay separately for each of the $e$ shares that touched $P$ before $t$. All have left it by $t$. These $2e$ moves are disjoint from the copies of untouched shares. Let $u,v'$ count completions in separate scans before $t$ and from $t$ up to $v$. Each of the following tests suffices.

* From the initial board, choose any $j$ shares with $\mu g+(u+v'+4)F_4(j)\le2\mu j+E+s+m$.
* Copy any $j$ untouched shares through $t$ if $\mu g+(v'+3)F_4(j)\le2\mu j+E+2e+m$.

With one share, a failure requires it to have touched $P$ before $t$ and requires $u+3>\mu+s$. In particular $u\ge\mu$ since $s\ge2$. The two scans may have different lengths. No bound on the number of moves in the original arms is assumed.

## The four-peg estimate after the transfer

The prepared left arm has five usable pegs and the right arm four. Their common set $S$ has three pegs. The left replay may only use letters after the preparation. Order the residents of $S$ that move on exactly one arm by increasing size.

- [`earlier_left`](../../lean/HanoiReplayAsymmetric.lean) handles a first left owner. Merge the two pegs omitted by the right arm and use the five-peg argument. Only the initial positions and active set of the left arm enter this estimate. Its extra preparation avoids the merged peg and lifts to the actual board.
- [`short_of_corner`](../../lean/HanoiReplayCornerReduction.lean) also handles at most one shared disk, two initial right owners, and any shared disk larger than the first right owner. In the remaining case the first owner is on the right, on peg $A$. After dropping that peg the next owner is on the left. Every shared disk is smaller than both owners. Their ranks need not be consecutive.

Let $C$ be the board of the $z$ shared disks. Gather them on $X\ne A$ within $S$ in $H_X$ moves. Write $\lambda=2\mu$. [The virtual tower on the left](../../lean/HanoiReplayMount.lean) has the $z$ real disks on top of $t'+3-z$ new disks. Stopping at the first move of its bottom costs exactly

$$
  \lambda-2^z+H_X+1.
$$

Write $v$ for the number of disks active on the right, $R$ for its word and $B_\mu(R)$ for its length plus the best replay gain $\mu j-|V|$. By [`Corner.pay`](../../lean/HanoiReplayCornerPacket.lean) it suffices to find one such $X$ and gathering with

$$
  B_\mu(R)+\mu\binom{t'+4}{2}+2^z \ge \lambda v+\lambda+H_X.
$$

If a gathering on $A$ takes $H_A$ moves with $H_A+H_X\le 2^z-1$, gather on $A$ and activate the left owner once on the right. This is `Packet.direct`. The [corrected line](replay-corner.md) addresses more expensive gatherings.

[The reduction in ranks and frequencies](../../lean/HanoiReplayCornerCore.lean) proves by induction that outside the direct case some $X$ satisfies $H_X+3\le 2^z$. Only one inactive rank needs to remain, the second exclusive owner. Deleting a non-packet disk with at least $\lambda$ moves pays for the lost activation. Both deletions preserve the order and initial board of the packet.

At the first level $l=5$, a failure would imply one satisfying all the following bounds (`level_five_witness`).

| Quantity | Necessary range |
|---|---|
| Packet size $z$ | 2–3 |
| Right-active disks $v$ | 14–24 |
| Reduced board size $v+1$ | 15–25 |
| Right-arm length | $\lvert R\rvert+63<8(v+1)$, hence at most 136 |
| Moves per disk | At most 12 in the packet and 7 elsewhere |

These bounds concern the right arm after the transfer. There is no restriction on the size of the original tower. The bounded cases have not been exhaustively checked.

## Sizing the low group at the switch

Let $l=t'+4$, $T_l=\binom{l}{3}$ and $C=C_5-C_4$. Keep all disks active on the left. On the right retain the low disks from $v$ and price the **right-exclusive** disks above the cut. A smaller right exclusive below $f$ must have started on $P$. If it lies above the cut, it cannot have moved before $v$ since those upper moves avoid $P$. At and above $f$ the fixed disk $f$ blocks its peg $I$.

[The upper estimate](../../lean/HanoiReplaySwitchUpper.lean) uses the following alternatives.

* If $B=I$, the projected word avoids both $Q$ and $I$. The prefix also avoids $P$. Apply the four-peg price with replay restricted to the suffix.
* If $B\ne I$, the prefix avoids $P,Q,I$. Charge its active disks on three pegs at slope $2\mu$. In the suffix the disks below $f$ still start on $P$, the higher moves avoid $I$, and all moves avoid $Q,B$. This is exactly the mixed four-peg estimate with an empty extra set. A disk active in both pieces is counted at least once.

All low disks are live at $v$, so we can restore their actual suffix moves. Every one of the $L$ low moves before $v$ remains available as credit. Set $D=L+C-\mu k$. The ordinary tower line gives $D\ge0$. Failure of the empty schedule and failure of the right-arm price give, respectively,

$$
 D<\mu g,\qquad D+\mu g+2<2\mu l .
$$

Adding gives $D+1<\mu l$. [The adjacent slopes](../../lean/HanoiReplaySwitchRange.lean) give $D\ge(\mu/2)(T_l-k)$ for $l\ge6$ and $D\ge\mu(k-T_{l+1})$ for $l\ge5$. At $l=5$, $C=25$ directly gives $k\ge2$. Thus

$$
 T_l-2l<k<T_{l+1}+l,\qquad 1\le g<2l,\qquad k+g<T_{l+1}+2l.
$$

At level 5 the remaining cases have $2\le k\le24$, $1\le g\le9$, $k+g\le29$, $L\le88$ and $L+4g\le4k+12$. At level 6, $9\le k\le40$, $1\le g\le11$ and $k+g\le46$. The bounds constrain the low group at the switch. The original tower size is unrestricted.

### One common peg is always missed after launch

[The proof of `Located.few_after`](../../lean/HanoiReplaySwitchMissed.lean) works at every $l\ge5$. Suppose the upper requests between $t$ and $v$ cover all four common pegs. Every low disk outside $P$ must move. The ordinary bottom moves at $t$ itself, and all low disks are off $P$ just after that move. If there is no ordinary bottom, they start off $P$. Thus the interval moves the entire low group. Put $j=t'-1$ and $\nu=2^{j+1}=\mu/2$. Write $C_q(j)=K_q(\nu)+q-1$. The moves before $t$ cost at least $\nu k-C_5(j)+C_4(j)$, and those from $t$ to $v$ at least $\nu(k+g)-K_5(\nu)$. The intercept at the next slope is $C=2K_5(\nu)+5$. Adding gives

$$
 D\ge \nu g+C_4(j)+1\ge\nu(g+l).
$$

Indeed $C_4(j)+1=\nu(\binom{j+3}{2}+1)+2\ge\nu(j+5)$. This contradicts $D+1<\mu l$ together with $D<\mu g$. Hence the second scan has zero completions. One can choose a single missed peg for the whole interval.

### Counting completions before launch

[The discarded moves](../../lean/HanoiReplaySwitchDiscard.lean) give a further saving. Let $H$ count all right moves above the cut by disks active on the left. Projecting to upper exclusives leaves these letters unused, so the second strict inequality strengthens to $D+\mu g+H+2<2\mu l$. Every complete interval before $t$ contains a request on $I$. It must come from one of these shared disks. The last request may also begin the next interval, so $u\le2H$. Using $D\ge s+m$ gives

$$
 u+2(s+m+\mu g+3)\le4\mu l.
$$

At level 5, $g\ge8$ forces $u=0$ since the first completion would require $s\ge g$. For $g=9$ we have $s+m\le1$. A share entering $P$ before $t$ must also leave, while a later entry would come after the ordinary bottom's departure. Both require at least two moves. All nine shares can therefore be copied through $v$.

## Gathering at the switch and parking at launch

Let $q$ count the shares that have visited $P$ by the board just before $t$, and $e$ those that have visited it by $v$. The number $w$ counts ordinary moves from $t$ up to but excluding $v$. The number $x$ counts $w$ and all moves before $v$ of the $e$ visitors. Each visitor counted in $q$ must also have exited by $t$. Hence $x\ge e+q+w$ and $m\ge e-q+w$. If $e>q$, the new entry takes place after the ordinary bottom has left, so $w\ge1$ when $k>0$.

[The corner table](../../lean/HanoiGatherCheck.lean) gives upper bounds $A(0),\ldots,A(6)=0,1,3,5,9,13,17$ for gathering on any specified peg of a four-peg board. [The generator](../../checks/gather-book.py) supplies hints. Lean checks a legal move of strictly decreasing price at each nonterminal board and [constructs an actual path](../../lean/HanoiGatherReach.lean). The tests use `decide +kernel`. They require no optimality assumption about the prices.

* [At $v$](../../lean/HanoiReplaySwitchFinal.lean), copy $j\le g-e$ untouched shares through the last request and gather on $B$. The test `FinalFits` is $\mu g+A(j)\le 2\mu j+(g-j)+x$. Erasing each of the $g-j$ shares saves at least one left letter. The right letters counted in $x$ are disjoint from the copies.
* [At $t$](../../lean/HanoiReplaySwitchLaunch.lean), take $j\le g-q$. Gather on a missed peg, wait there and transfer to $B$. In `LaunchFits` replace $A(j)$ by $2A(j)$ and $x$ by $2q+m$.
* [With two missed pegs](../../lean/HanoiReplaySwitchPair.lean), keep the $a$ smallest untouched shares. Of the other $g-q-a$ shares, at least half avoid one of the missed pegs. Keep $b$ of those. Gather the small ones onto that peg, use three pegs for the larger ones and hold both stacks through all requests. Restore the larger stack first. For $j=a+b\le6$, `PairFits` allows $\max(A(j),2(A(a)+2^b-1))$ moves. The first term covers direct gathering if the chosen peg is $B$.

### Level 5

For [nine shares](../../lean/HanoiReplaySwitchNine.lean) keep six. If at least two shares each have at least two letters in the left arm and the right prefix combined, erase them and a third share. This pays 17. Otherwise eight or nine shares have exactly one left move and no right move before $v$. At most four of these start on any peg, since the destinations must be distinct. [The selection proof](../../lean/HanoiGatherSelect.lean) finds six ranks costing at most 16 among eight, or 15 among nine. It tests consecutive blocks of six and, for nine only, also the ranks $1,2,3,4,6,7$ in increasing size order. For eight shares $x\le5$ and $e>0$ implies $x>e$. `FinalFits` uses six, five or four shares.

For seven shares, $e\le4$ gives direct gathering. Otherwise $s+m\le9$ and $e\ge5$ force $w\le4$. If only one common peg is missed, every ordinary disk stationary throughout the second interval has reached that same peg. Let $d\le w$ count ordinary disks moving in that interval. Transferring the stationary group costs at least $4(k-d)-9$ before launch. At least $d-1$ of the others also moved before launch. [This gives](../../lean/HanoiReplaySwitchPark.lean) $L\ge4k-10-2w+e$, contradicting $L+4g\le4k+12$. Thus two pegs are available. If $q\le2$ keep four for 12 moves. If $q=3$ keep three for eight moves. Larger $q$ is impossible. The same argument handles the six-share case with $q\le1,e\ge4,w\le2$.

[The resulting restriction](../../lean/HanoiReplaySwitchLaunch.lean) is $1\le g\le6$ and one of

$$
 q=g,\qquad (g,q,m)=(5,4,0),\qquad (g,q)=(6,5)\ \text{with }m\le2.
$$

## The last entry and two observations

The remaining cases give another place to stop copying. Pick the board **just before** a specified share first enters $P$. Since this is a low move, the request word is unchanged if we start the scan **just after** the entry. For any copying horizon before $t$, [both the entry and exit](../../lean/HanoiReplaySwitchBefore.lean) of each of the $q$ shares are available after copying. Indeed, each of these two moves lies outside the copied prefix or belongs to a disk that was ineligible for copying. If the new scan has $N$ completions, gathering, following its changes and finishing cost at most $(N+2)A(j)$.

### A lower bound from one complete interval

Fix an observation before $t$ with $a>0$ shares having visited $P$. Let $s_0$ be the total share work before the observation and $U$ the $g-a$ shares still untouched. Suppose the remaining requests before $v$ cover all four common pegs and $k+a\ge4$. Write $w_U$ for the moves of $U$ after the observation and before $v$. Then [`Located.gate_cost`](../../lean/HanoiReplaySwitchGate.lean) gives

$$
 D\ge(\mu/2)a+s_0+\max(g-a,w_U).
$$

Project to the $k$ ordinary disks and the $a$ visitors and remove the unused peg. Every selected disk has been on $P$. A selected disk already started is smaller than every unstarted one. If it is on $P$ it moves by the ordinary bottom departure, and otherwise the complete interval makes it move. The [trace](../../lean/HanoiReplaySwitchTrace.lean) recovers the original prefix and its exact projected length at any first departure in this projection. Thus [the gate proof](../../lean/HanoiReplaySwitchObserve.lean) can use the half-slope line either at the observation itself or just before a later first departure. The remaining $g-a$ disks all start the interval off $P$, so each moves. Their cost is disjoint from the projection.

* **Six shares.** Cut at the fourth first entry. A completion would give $D\ge8+4+2=14$, whereas the right-arm bound gives $D\le13$. Keep three disks. With no completion they cost at most ten moves. The allowance is $4(6-6)+3+2q\ge11$.
* **Five shares.** [Cut at the last first entry](../../lean/HanoiReplaySwitchFive.lean). If $N=0$, keep one disk when $q=5$ and two when $q=4$. Otherwise keep one, needing a credit of $10+N$ beyond its copies. When $q=5$, the gate supplies at least 15 units after copies. Also $D+H\le17$ and $N\le2H$, so $N\le4$. When $q=4$, there are no low moves from $t$ to $v$, hence $t=v$. The untouched fifth disk moves at least once per completion. The gate then supplies $12+N$ after copies.

### When every share has entered

For $g\le4$ take the final first entry and keep one disk. If $N=0$, the credit $2g$ suffices. For $1\le N\le g$ we need $N+3g-5$ after copies and the gate supplies at least $3g$.

If $N>g$, [split off the last complete interval](../../lean/HanoiReplaySwitchLast.lean). There are at least $g$ low moves from the entry to the start of that interval, since each earlier completion costs a low move. This second observation is before launch because no interval entirely after launch can complete. At the first observation, if $d$ ordinary disks have started, their moves cost at least $2d-5$. The $g$ entries and the next $g$ low moves give a total of at least $2(d+g)-5$ by the second observation.

[`gate_two_now` and `gate_two_rank`](../../lean/HanoiReplaySwitchTwice.lean) extend this slope-two estimate to the actual started count at the second observation and to every later first departure. If a new disk started between observations, apply the gate at slope two to the largest such rank, counting the remaining moves through the second observation. The first complete interval guarantees the required activity. If none started, the preceding bound already suffices. The second complete interval now gives the slope-four bound $L\ge4(k+g)-25$. This contradicts the strict test for the empty choice.

This proves [`level_five_price`](../../lean/HanoiReplaySwitchLast.lean), the unrestricted pair price $Q_6(5)$ with weight 4 and charge 194. It uses only the standard Lean axioms. Doubling the slope-four line from the five-peg capacity certificate gives $\Gamma_6(n)\ge8n-365$ for all $n$. For $0\le i\le56$, [`six_fifth_cell`](../../lean/HanoiFreeConclusion.lean) yields

$$
 \Gamma_6(70+i)=195+8i,\qquad H_6(70+i)=769+32i.
$$

Thus `six_through_126` proves tower optimality through 126 disks. The capacity computation enters these numerical conclusions.

## Level 6

### Repeated observations

Let $Y$ be the first board, no later than launch, at which the requests still to come before $v$ miss a common peg. Such a board exists by the missed-peg argument. Let $a$ of the $g$ shares have visited $P$ by $Y$, and let $u=g-a$. Form the core from these $a$ visitors and the $k$ ordinary disks. Each of the other $u$ shares moves in **every** complete interval. Indeed, the interval must start before $Y$, so the disk is still off $P$ there. The interval can end later. See [`Horizon.untouched_rate`](../../lean/HanoiReplaySwitchHorizon.lean).

If the core pays its full tower line $\mu(k+a)-C$, we may spend $\mu a$ after copying through $Y$. Otherwise, the core is never entirely on $P$, by the same argument in either time direction as for the full group. Every completion therefore includes a core move.

Suppose $a>0$. Start a new scan just after the last of the $a$ first entries. It has $N\ge1$ completions, since the entry itself is a low move and the suffix just before it was complete. Write $\nu=\mu/2$. [`Reserve`](../../lean/HanoiReplaySwitchChain.lean) maintains a price for the started ranks and for any future first departure, at every slope $w=1,2,4,\ldots$. After $i$ nonfinal completions the possible shortfall from the core line at slope $w$ is at most

$$
 \max(0,wa-a-i).
$$

Initially the ordinary estimate and the $a$ entries suffice. If no new disk starts during a block, the core spends at least one move. If a new disk starts, apply the gate to the largest new rank, using the preceding price at slope $w/2$. The same gate works for a future departure. The shortfall at half slope is small enough since $(w/2)a\ge1$ for $w\ge2$. At slope one just count the starts. [`Located.iterate`](../../lean/HanoiReplaySwitchIterate.lean) repeats this step for an arbitrary number of blocks and allows the last one to straddle launch.

At the last gate take $w=\nu$ in the preceding observation. The case of a zero shortfall was already covered by the full line. Otherwise the two available credits are

$$
 V=(\nu+1)a+N-1,\qquad W=V+Nu.
$$

* Copy through $Y$ and keep $j\le u$. It suffices that $2A(j)\le\mu(2j-g)+(g-j)+V$.
* Stop copying **just before** the last first entry and keep $j\le u+1$. It suffices that $(N+2)A(j)\le\mu(2j-g)+(g-j)+W$.

The second plan uses the additional moves of the $u$ untouched disks. In the core prefix only one entry per visitor was charged, so even the last entrant can be copied through the preceding board. The two plans are alternatives. [`Horizon.failure`](../../lean/HanoiReplaySwitchTwin.lean) proves that a failed schedule must fail both tests, with $W<\mu g$ and $2(W+\mu g+3)+N\le4\mu l$. At $a=0$ the first test with zero credit can be used directly.

### The counts at weight eight

For $g\le9$ the [scalar comparison](../../lean/HanoiReplaySwitchSixSmall.lean) leaves the following special cases.

* At $a=g=7$ the core credit is at least 35. Hence $H\le2$ and the scan from the initial board has at most four completions. Keep three from the start. The cost is at most $6\cdot5=30$, covered by $8(6-7)+4+35=31$.
* At $g=9,a\le3$ keep six through $Y$ if $2q+m\ge7$. Through $v$ direct gathering works for $e\le4$. Otherwise $q=0$ and $w=1$ ordinary move occurs after launch. Two parking pegs are available, so keep three small disks and three larger ones for 24 moves.

For [ten shares](../../lean/HanoiReplaySwitchTen.lean) the total share work before launch plus all low work afterwards is at most 13. If $q\ge5$ and this sum is at least 12, a completion would cost at least $10+q$. Apply the nine-disk selection from the initial board to a missed peg. The tenth erased disk pays one more move and the final transfer costs at most 17. The other cases use direct gathering or two parking pegs. To guarantee two pegs, a stationary group of size $s$ on just one would have paid $8s-49$ before launch, while the other $d$ ordinary disks paid at least $2d-5$.

For [eleven shares](../../lean/HanoiReplaySwitchEleven.lean) the corresponding cap is five, so at most four visitors must be erased. Mark a disk if its left moves and right moves before $v$ total at least two. At least one is marked since the eleven left disks require at least twelve moves. With four or more marks, erase four including the visitors, and one more disk. With $b=1,2,3$ marks, keep six of the $11-b$ unmarked disks for cost at most $13+b$. The new [ten-disk selection](../../lean/HanoiGatherTen.lean) uses the consecutive windows and the two additional one-based choices $1,2,3,4,6,7$ and $1,2,3,6,7,8$. Lean checks these finite inequalities with `decide +kernel`.

This proves `level_six_price`, the unrestricted $Q_6(6)$ with weight 8 and charge 642, using only standard axioms. With the previous supporting line, [`six_sixteen` and `six_sixth_cell`](../../lean/HanoiFreeConclusion.lean) give $\Gamma_6(n)\ge16n-1373$ for all $n$ and, for $0\le i\le84$,

$$
 \Gamma_6(126+i)=643+16i,\qquad H_6(126+i)=2561+64i.
$$

Thus `six_through_210` proves tower optimality through 210 disks. These numerical results use the five-peg capacity certificate.

## Level 7

A failed schedule has a sequence of earlier observations. Begin at the first board $Y$ whose remaining requests miss a common peg. If $a>0$ shares have entered $P$, move back to just before the last of these first entries. This reduces $a$ by exactly one. [The walk](../../lean/HanoiReplaySwitchWalk.lean) records the number $K$ of remaining completions at the current board and $N=k+1$ at the preceding one. The two copying tests now use $K+2$ and $N+2$ transfers, respectively. No bound on the number of observations is needed in the path argument.

Here is why repeated observations improve the estimate. Choose the ordinary disks and the $a$ visitors as the core. At an observation let $x$ of them be off $P$. All $x$ move in the next complete interval. The remaining disks form a tower on $P$, so their moves still to come pay the tower line. If $p$ is the charged core prefix and $D>0$ the shortfall of the complete core path from that line, then

$$
 p+D\le(\mu-1)x .
$$

Thus the next interval adds at least $\lceil(p+D)/(\mu-1)\rceil$ moves. [The induction](../../lean/HanoiReplaySwitchStanding.lean) starts at $q=a+D$ and repeats $q\mapsto q+\lceil q/(\mu-1)\rceil$ through the first $k$ intervals. The last gate requires the result to be at most $\nu a$. For $\mu=16$ the inverse test uses $\lfloor15q/16\rfloor$. [The integer check](../../lean/HanoiReplaySwitchWalkSeven.lean) rules out every walk for $g\le10$.

For $g=11,12,13$, at least $9,10,11$ shares respectively are still eligible at $Y$. Keep the first $s=g-7$ eligible ranks and select three larger ones. Among five larger candidates at least three avoid one of two distinct temporary pegs. Gather the $s$ small disks on it and use the other three pegs to gather the larger ones. Put the small tower on top. The cost of gathering and a final transfer is at most $2(2A(s)+7)$, respectively $50,66,82$. [The construction](../../lean/HanoiReplaySwitchSeven.lean) needs only one common peg unused throughout the suffix.

This gives `level_seven_price`, the line $\Gamma_6(n)\ge32n-4733$ and, for $0\le i\le120$,

$$
 \Gamma_6(210+i)=1987+32i,\qquad H_6(210+i)=7937+128i .
$$

## Level 8

[Keep a separate shortfall $b_h$](../../lean/HanoiReplaySwitchLines.lean) for each slope $2^h$. Write $C_h$ for the corresponding five-peg evacuation intercept. Initially $b_h=(2^h-1)a$. Suppose $d$ core disks have started. The two lines for the prefix $p$ give

$$
 2^h d-C_h\le p+b_h,\qquad
 2^{h+1}d-C_{h+1}\le p+b_{h+1}.
$$

The next interval costs $w$ with $p+1\le(\mu-1)w$ while a positive shortfall remains. When no new disk starts, the old line loses at least $w$ units of shortfall. For small $w$ the first inequality, doubled, is stronger. Combining the bounds gives

$$
 J=C_{h+1}-2C_h+b_{h+1}-2b_h+1,\quad
 b'_{h+1}=\max\!\left(b_h,\ b_{h+1}-\max(1,\lceil J/(\mu-1)\rceil)\right).
$$

The term $b_h$ covers a new departure via the preceding gate. At slope one use $b'_0=0$. After $k$ updates the last gate gives $D\le b_{4}$ at $\mu=32$. [The row test](../../lean/HanoiReplaySwitchRows.lean) for $g\le11$ checks the upper bounds $11,9,1$ on $K$ for $1,2,3$ eligible shares, and zero otherwise. Each row ends in a monotone bound for all later counts. The 22 steps in the checker impose no length limit on a legal path. For $12\le g\le15$, [the incomplete suffix](../../lean/HanoiReplaySwitchEight.lean) suffices with $s=4,5,5,6$ and three larger ranks.

The new price gives $\Gamma_6(n)\ge64n-15293$ and, for $0\le i\le165$,

$$
 \Gamma_6(330+i)=5827+64i,\qquad H_6(330+i)=23297+256i .
$$

The two new prices use only standard Lean axioms. The numerical conclusions also use the original five-peg capacity certificate.

## Levels 9 through 14

For the rest of this page write $t$ for the **price index** (previously $t'$), $l=t+4$, $\nu=2^t$ and $\mu=2\nu$. The letters $v,D$ below denote amounts of work. A level specifies a slope, and each price applies to paths of arbitrary size.

At the current observation $a$ of the $g$ shared disks have already visited $P$. We can copy all $u=g-a$ others up to this point. Gathering them on one common peg costs at most $2F_4(u)$. The scan gives a route costing at most $K+1$ more transfers. Erasing the other $a$ disks saves at least $a$ moves on the left. Write $v$ for the surplus over the ordinary tower line when we charge the core (ordinary disks and visitors). Up to the last first entry we charge only one move per visitor and all ordinary moves. After it we charge every core move through the end of the middle part. Thus [`Landing.wide`](../../lean/HanoiReplaySwitchWalk.lean) succeeds if

$$
 \mu g+(K+3)F_4(u)\le 2\mu u+a+v. \tag{1}
$$

[The row test](../../lean/HanoiReplaySwitchRows.lean) combines (1), the earlier small groups and the right-arm bound. For each $g<2l$ it bounds the next scan count $k+1$ as a function of $u+1$. The level 8 shortfalls decrease with the number of intervals (`loans_mono`). This allows a row to stop as soon as one test settles all larger counts. The respective limits on row updates are [32 and 66](../../lean/HanoiReplaySwitchTable.lean), [145 and 211](../../lean/HanoiReplaySwitchTwelve.lean), [380 and 822](../../lean/HanoiReplaySwitchFourteen.lean). Lean checks every row with `decide +kernel`. Paths may be arbitrarily long.

## All remaining levels

The key is to bound the cost of the **next** copying choice before moving the observation. Choose a budget $A(u)$ and maintain

$$
 (K+3)F_4(u)\le A(u)\le\mu u.
$$

Initially $K=0$. When $a=0$, this implies (1). Otherwise move back to just before the last first entry. The new parameters will be $u+1,a-1,k+1$. If (1) fails, $\mu u+a-A(u)<\mu a-v$. The right-arm bound gives $2(v+\mu g+3)+(k+1)\le4\mu l$ even after dropping other nonnegative costs. Combining these with the rising bound from level 7 gives

$$
 D=\max\{0,\mu u+a-A(u),\mu(2a+u)+2-2\mu l\}
 <\mu a-v\le(\nu-1)a. \tag{2}
$$

We need an upper bound on $k$. In each complete interval let $x$ be the number of core disks outside $P$ at the start and $w$ the work of the core in that interval. All $x$ move, and the right arm avoids $Q$. Projection to those disks gives $w\ge x$ and every five-peg essential supporting line for $x$. While the shortfall is positive, the charged prefix $p$ satisfies $p+1\le(\mu-1)x$, so $w>0$.

Put $V_h=(2^h-1)a$, $T_j=j(j+1)/2$ and $J_h=C_{h+1}-2C_h=2^{h+1}(T_{h+1}+1)-1$. [`LineRate`](../../lean/HanoiReplaySwitchRate.lean) asks for an integer $R\ge1$ such that, at every $0\le h<t$ and for every such $x,w$, at least one inequality holds.

$$
 V_{h+1}\le D+Rw
 \qquad\text{or}\qquad
 (\mu-1)x+2V_h\le J_h+D+w+1. \tag{3}
$$

To see why this works, after $i$ intervals bound the shortfall at slope $2^h$ by

$$
 b_h(i)=\min\left\{V_h,\ D+\left\lfloor
 \frac{(V_h-D)_+\,(R-(i-h)_+)_+}{R}\right\rfloor\right\},
 \qquad z_+=\max(z,0).
$$

The first alternative in (3) says that the decrease of this allowance at $h+1$ costs at most $w$. In the second alternative, doubling the line at $h$ and using $p+1\le(\mu-1)x$ already pays the line at $h+1$ up to $D$. A first departure can pass the allowance from $h$ to $h+1$ because $b_h(i)\le b_{h+1}(i+1)$. After $k\ge R+t$ intervals the last allowance is at most $D$. The final gate (`Located.deadline`) then gives $\mu a\le v+D$, contradicting (2).

Thus $k+1\le R+t$. It suffices to prove $(R+t+3)F_4(u+1)\le A(u+1)$. This restores the budget and reduces $a$ by one. [`Walk.controlled`](../../lean/HanoiReplaySwitchControl.lean) concludes by induction on $a$.

* **$11\le t\le13$.** Use $A(u)=\nu u$ except that $A(1)=\mu-\lfloor\mu/3\rfloor$. [`first_tests`](../../lean/HanoiReplaySwitchLevelTest.lean) checks all relevant pairs $a,u$. It uses the maximum of $1,x$ and the six five-peg lines of slopes $2,4,\ldots,64$ as a lower bound on $w$.
* **$14\le t<80$.** Set $A(u)=\nu u$. Now (2) implies $u<a$, $3a+2u<4l$ and $D\ge\nu u$. At fixed $u$ the hardest test uses $a=\lfloor(4l-2u-1)/3\rfloor$ and $D=\nu u$. [`middle_control`](../../lean/HanoiReplaySwitchMiddle.lean) checks these scalar inequalities by kernel reduction.
* **$t\ge80$.** Keep $A(u)=\nu u$. Choose $T_m\le u<T_{m+1}$ and $R=2^{t-m-1}$. The [growth estimates](../../lean/HanoiReplaySwitchGrowth.lean) give $F_4(u+1)\le2^m(u+1)$ and $R\ge t+3$, so the next budget fits. Suppose the first alternative of (3) fails even with $D=\nu u$. Write $B=2^{h+1}a>\nu u+Rw$. Then $2B>\nu$ (for $u=0$ use $m=0$ and $w\ge1$). With $2a\le3t$ this forces $8(h+1)\ge7t$, hence $tB\le4(J_h+1)$. The five-peg bound at exponent $m$ gives $2^m x\le w+2^m C$, where $C=0$ for $m=0$ and $C=\binom{m+3}{3}+m+1$ otherwise. Since $8C+20u\le tu$, multiplying the bound on $x$ by $4R$ gives $4((\mu-1)x+B)\le tB$. This proves the second alternative since $2V_h\le B$. [`high_control`](../../lean/HanoiReplaySwitchHigh.lean) handles this entire infinite range.

## Results and checks

[`six_positive_prices`](../../lean/HanoiReplaySwitchComplete.lean) proves `Price 3 t` for every $t\ge1$. The initial supporting line $\Gamma_6(n)\ge4n-85$ comes from the capacity bound below. This route needs no price at index zero. The implication [`six_from_checked_data`](../../lean/HanoiFreeConclusion.lean) takes any string accepted by `validFive` to the following two statements. Supplying the stored certificate removes the input hypothesis.

* `six_fs` gives an optimal Frame–Stewart plan and a lower bound for every legal tower transfer between distinct pegs, hence $H_6(n)=F_6(n)$ for every $n\ge0$.
* `six_grosu_all` gives a lower bound for every legal path moving each disk and a legal path meeting it, with both endpoints free. The minimum is $n$ for $n<5$ and $(F_6(n)+11)/4$ for $n\ge5$.

[The direct formulation](../../lean/HanoiSixExact.lean) proves the recurrence $F_6(0)=0$, $F_6(n)=\min_{0<k\le n}(2F_6(n-k)+F_5(k))$ for $n>0$, and uniqueness. [The statement audit](../../checks/CheckSixPeg.lean) prints the move rules and checks an attaining path and a universal lower bound for each distinct pair of pegs, for any function satisfying that recurrence.

[Kernel replay](../../checks/ReplaySixKernel.lean) checks the two declarations `six_positive_prices` and `six_from_checked_data` and their dependencies over a fresh `Init` and `Std` environment. The [statement test](../../checks/CheckReplaySwitchComplete.lean) reports only `propext`, `Classical.choice` and `Quot.sound` for these. The two final theorems also use `Lean.ofReduceBool` for `checked_five`. The statement and the identification of its definitions with the puzzle are open to independent review.

The [five-peg exclusion on 21 disks](free-slots.md) supplies `FiveCap` using a certificate and `native_decide`. The size and work bounds at the switch are independent of this computation.

[Induction on the corrected line](replay-corner.md#lean-verification) gives the asymmetric four-peg estimate `short_all` for every $t'\ge0$. This avoids any separate exhaustive search within the size and frequency bounds above. The generic theorem `price` on $h+6$ pegs still uses `ShortStage h t'`, `Schedules h t'` and the replay prices on $h+5$ and $h+4$ pegs. The new proof of `ShortStage` is specific to $h=0$.

~~~sh
lake build HanoiSixExact
lake env lean checks/CheckSixPeg.lean
lake env lean checks/CheckReplaySwitchComplete.lean
lake env lean --run checks/ReplaySixKernel.lean
lake env lean checks/CheckFreeSlots.lean
lake env lean checks/CheckReplaySwitchRange.lean
lake env lean checks/CheckReplaySwitchFinal.lean
lake env lean checks/CheckReplaySwitchLast.lean
lake env lean checks/CheckReplaySwitchTen.lean
lake env lean checks/CheckReplaySwitchSeven.lean
lake env lean checks/CheckReplaySwitchEight.lean
lake env lean checks/CheckReplaySwitch.lean
lake env lean checks/CheckReplaySwitchScan.lean
lake env lean checks/CheckReplayCornerPacket.lean
lake env lean checks/CheckReplayCornerMetric.lean
lake env lean checks/CheckReplayCornerComplete.lean
~~~

The four-disk example `SwitchTest.transfer` changes one low move from $2\to3$ to $2\to4$ during preparation, preserves both upper moves and gives a four-move preparation. It includes a left-only rank between right-active ranks and leaves three disks on the common board.
