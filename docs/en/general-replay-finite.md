# Replay on arbitrary peg counts and finite tests at each slope

[日本語](../general-replay-finite.md) · [Five-peg proof](five-exact.md) · [Slope induction](../../lean/HanoiReplayGeneral.lean) · [Finite reduction](../../lean/HanoiReplayFinite.lean) · [Further constraints on shared disks](replay-residue.md)

[Two cuts for six pegs](replay-packets.md) use the [four-peg correction term](replay-corner.md) to rule out fixed overlaps at sufficiently high levels in the manuscript.

**Status.** Lean connects the proved results for three through five pegs to a sufficient condition for all higher peg counts. For each fixed peg count and slope only finitely many pairs of paths remain. There are infinitely many slopes in the general reduction. For six pegs a [later manuscript](six-replay-five.md) gives a proof candidate at every level $l\ge5$. The [first six-peg price](six-price-zero.md) has a computer-assisted manuscript argument. Sections 1–3 describe formalized implications. Section 4 gives a manuscript criterion and sample checks for a class of pairs.

A [separate computer-assisted argument](free-slots.md) gives both exact costs through 70 disks on six pegs. The [extension through 72 disks](six-through-72.md) concerns tower transfers. An earlier reduction of the next six-peg price showed that [possible failures](replay-triple.md#7-a-stronger-restriction-at-the-second-price) require at least four shared disks below the smallest exclusive disk on the common pegs, according to the manuscript.

[Prescribed clearances](prescribed-clearance.md) give a direct bound on small-disk costs for the step from slope four to eight on six pegs. The gain is exact for words on at most three pegs and beats replay by three moves in a five-peg example. The bound needed for all pairs remains open.

## 1. Induction on the slope

Let $\Gamma_p(n)$ be the shortest length of a legal path that moves every disk, with both endpoints free. Let $H_p(n)$ denote tower distance and $F_p(n)$ the cheapest Frame–Stewart split plan.

At index $t$ write $L=t+4,\ \mu=2^{t+1},\ \lambda=2\mu$. A word $W$ records the unordered pair of pegs involved in each move. Choose a subsequence $X$ that can be played legally on $j$ disks, moving every disk at least once. One may reassign the initial board, the ranks, and the directions of moves. Define

$$
 B_\mu(W)=|W|+\max_{j,X}(\mu j-|X|).
$$

Allow the empty replay. The original number of active disks places no restriction on $j$, though $j\le |W|$.

Consider two paths from a common board on $m$ disks. The left word $U$ avoids peg $P$ and the right word $V$ avoids a different peg $Q$. Every disk moves on at least one arm. The desired inequality is

$$
 B_\mu(U)+B_\mu(V)+D_p(t)\ \ge\ \lambda m. \tag{1}
$$

Write $K_p(t)$ for the amount subtracted in the supporting line $\Gamma_p(n)\ge\mu n-K_p(t)$. Here the argument of $K$ is a slope index. The [older manuscript](general-peg-replay.md) uses the slope itself.

$$
 K_p(0)=\binom p2,\quad D_3(t)=\lambda,\quad
 D_p(t)=K_{p-1}(t+1)+p-2\quad(p\ge4),
$$
$$
 K_p(t+1)=2K_p(t)+D_p(t)+1.
$$

For slope two, each unordered peg pair can carry at most one disk moving exactly once. For the step, cut an essential path of length $w$ on $n$ disks, keep its actual lower moves and use (1) on the upper projections. The cut may count one central move on both sides. The resulting two essential paths have sizes $n_i$ and lengths $w_i$ satisfying

$$
 \lambda n+w_1+w_2\le w+1+\mu(n_1+n_2)+D_p(t).
$$

The preceding supporting line holds at **every size**. Substituting $\mu n_i\le w_i+K_p(t)$ gives the next line, even for large replays.

`General.line` and `exact_constant` align these bounds with the FS cells. Put $T_{p,l}=\binom{l+p-3}{p-2}$. Assuming (1) at indices $0,\ldots,t-1$ gives both results below.

* `essential` gives $4\Gamma_p(n)=F_p(n)+2p-1$ on $T_{p,t+3}\le n\le T_{p,t+4}$.
* `tower_cell` gives $H_p(n)=F_p(n)$ on $T_{p,t+2}\le n\le T_{p,t+3}$, using [propagation from the next essential cell](general-peg-propagation.md).

The theorems `three`, `four` and `five` supply all prices on their respective peg counts.

## 2. Bounding the surviving inputs

Assume (1) at all indices on $q=p-1$ pegs. Let $a,b$ be the active counts on the two arms, $z$ their overlap and $u,v$ the two lengths. Thus $a+b=m+z$.

Delete any disk moving at least $\lambda$ times in total. Replays on the smaller board still work on the original words. Restoring the deleted letters raises their combined score by at least the increase $\lambda$ in the target. Hence any failing pair yields one with at most $\lambda-1$ moves per disk across both arms. This is `price_of_light`.

Set $A=K_q(t)+D_q(t)+1=\mu T_{q,L}$, $H=K_q(t+2)$ and $D=D_p(t)$. Keeping every active disk, applying the free replay estimate on $q$ pegs, or using the empty replay gives

$$
 B_\mu(U)\ge C(a,u):=\max\{\mu a,\lambda a-A,u\}.
$$

The line of slope $2\lambda$ gives $2\lambda a\le u+H$. The same argument applies on the right. We need only consider pairs satisfying

$$
 C(a,u)+C(b,v)+D<\lambda m,\quad
 2\lambda a\le u+H,\quad 2\lambda b\le v+H. \tag{2}
$$

By `Window.bounds` and `Window.shared`,

$$
 D+\mu z<\mu m,\qquad
 \lambda z<K_{p-2}(t+1),\qquad
 \lambda(m+2z)+D<2H,\qquad u+v+D<\lambda m.
$$

This bounds $m$ and the path lengths, so the boards, paths and possible replays form finite sets. In Lean `Cases i t` restricts (1) on $p=i+4$ pegs to the move cap and (2). Under `∀ i t, Cases (i+2) t`, the theorem `exact_of_cases` produces an optimal split plan and a legal transfer of the same length, and bounds every legal transfer below by that length.

### Only finitely many indices for a fixed tower cell

The assumption on all lower-peg slopes can be relaxed. To prove (1) at index $j$, even the line of slope $2\lambda$ on one fewer peg needs prices only through index $j+1$.

For $p=r+5$ pegs and $T_{p,k+2}\le n\le T_{p,k+3}$, it suffices to prove `Cases (h+2) j` on $h+6$ pegs for the indices

$$
 0\le h<r,\qquad j\ge0,\qquad h+j+1<r+k.
$$

For example, on seven pegs with 56–126 disks it suffices to prove indices 0 and 1 on seven pegs and 0, 1 and 2 on six pegs. See `finite_tower`, `finite_essential` and `finite_obstruction` for the reduction and its contrapositive. The finite sets of paths may be very large.

### Using the same indices at every peg count

[`HanoiReplayBand`](../../lean/HanoiReplayBand.lean) trades larger finite sets for fewer indices. Keep the first inequality in (2) and use $\lambda a\le u+K_q(t+1)$ and the analogous bound on $b$. The per-disk limit gives $u\le(\lambda-1)a$, so $a,b\le K_q(t+1)$. The overlap still satisfies $\lambda z<K_{p-2}(t+1)$. Require the [residual conditions](replay-residue.md) and at least two shared disks. This defines `BandCases`. The lower-peg prices through **the same index** now suffice.

Using [same-size clipping](free-slots.md) with `essential` also proves tower optimality on that same cell. For $p=r+5$ and $T_{p,k+3}\le n\le T_{p,k+4}$, `band_tower` needs only `BandCases h j` with $0\le h<r$ and $0\le j<k$. Its contrapositive is `band_failure`. For seven pegs and 56–126 disks, the [Lean example](../../checks/CheckReplayBand.lean) needs just index zero on six and seven pegs. The seven-peg test is still open.

## 3. The first two six-peg tests

| Requirement | `SixCore` | `SixSecond` |
|---|---:|---:|
| $t$ | 0 | 1 |
| $\mu,\lambda,D,A,H$ | 2, 4, 54, 40, 190 | 4, 8, 194, 140, 638 |
| Total moves per disk | 1–3 | 1–7 |
| Overlap $z$ | $0\le z\le6$ | $0\le z\le10$ |
| Union $m$ | $28+z\le m\le\min(61,62-z)$ | $49+z\le m\le135-2z$ |
| Individual sizes $a,b$ | $8+2z\le a,b\le31$ | $14+2z\le a,b\le72-z$ |
| Combined length | $u+v+54<4m$ | $u+v+194<8m$ |

Both tests also require (2). The first uses the [evacuation capacity](../../lean/HanoiMoveCapacity.lean) with at most three moves per disk. At a largest-disk move on $k+2$ pegs the other disks occupy at most $k$ piles. Follow each pile in the direction in which its bottom moves. The disks above it must clear two pegs, giving pile height at most $\binom{k+2}2$. One arm uses five pegs, hence $1+3\cdot10=31$. Reversing the left path and appending the right gives six pegs, hence $1+4\cdot15=61$.

**The bound 61 concerns the auxiliary pair.** If `SixCore` holds, then $\Gamma_6(35+e)=55+4e$ for $0\le e\le35$. If `SixSecond` also holds, $H_6(35+e)=209+16e$ over the same range. Both statements retain hypotheses. By `six_obstruction` a failure of the six-peg tower equality forces a failure of a six-peg `Cases` test at an earlier index. No converse is claimed.

The newer `six_second_only` uses `FiveCap` to give $\Gamma_6(n)\ge4n-85$ directly. The second price then implies $\Gamma_6(n)\ge8n-365$. At $n=70+e$, $0\le e\le56$, this gives the sharp $195+8e$ and hence $H_6(n)=769+32e$. The implication is formalized. `SixSecond` remains a hypothesis.

## 4. Reordering the retained disks

Here is a sufficient condition for applying `prepared_pair`. By `fork_after` and `Support.suffix`, if a prefix avoids a peg then all replay letters may be selected after that prefix. On either arm we may erase letters and prepend a preparation using only the $d=p-2$ common pegs. If the two augmented paths move $a',b'$ disks, with $M$ total letters erased and combined preparation length $C$, it suffices that

$$
 \lambda(a'+b'-m)+M-C\ge K_d(t+1). \tag{3}
$$

This follows from $2A=D+K_d(t+1)$.

Order the common pegs $1,\ldots,d$ arbitrarily. Retain each disk on at least one arm on which it moves. Assign each $i<d$ a virtual tower $V_i$ on either arm. Make a separate directed graph on each arm, with arrows meaning “must be smaller than”.

1. For every retained move draw arrows from its disk to all other retained disks present on either endpoint immediately before the move.
2. For every retained move touching peg $i$ draw an arrow from its disk to $V_i$ if this tower is on the arm.
3. Draw arrows from $V_i$ to all retained disks originally on pegs $i,\ldots,d$, and to each later $V_j$ on that arm.

If both graphs are acyclic then (1) holds. Indeed, take a topological ordering and expand each tower into consecutive ranks. Rules 1 and 2 make all retained moves legal. By rule 3, when constructing a preparation backwards in decreasing $i$, no smaller disk obstructs the tower on pegs $i,\ldots,d$. On $h=d-i+1$ pegs move the tower of height $T_{h,L-1}$ through the first move of its bottom, using a Frame–Stewart transfer. For $h=2$ use one disk and one move. The [tower gains](general-peg-replay.md#4-virtual-towers-on-a-common-set-of-pegs) telescope to $K_d(t+1)$, proving (3). The virtual towers belong only to the preparations.

In the [alternating two-shared-disk case](two-shared.md), $f_1<a<b<f_2$, disk $a$ starts on peg 2 and $b$ on peg 3 or 4. Assign $b,V_2$ to the left and $a,V_1,V_3$ to the right. It suffices that on the left no rule-1 path from $b$ reaches a disk touching peg 2. Include paths of length zero. Indeed, all other retained left disks starting on pegs 2–4 exceed $f_2$, which is stationary on peg 2 on the left. Rule-1 arrows follow increasing original rank, and every disk touching peg 2 is smaller than $f_2$. On the right insert $V_1,V_3$ immediately below $f_1,f_3$ in rank. Thus the indicated reachability is necessary for a failure in this configuration.

In the [test example](../../checks/verify-replay-order.py), a disk larger than $b$ touches peg 2 on the left but cannot be reached from $b$. Reordering makes the placement possible where preserving the original ranks fails. A rejected certificate need not indicate a failure of (1).

## Reproduction

Run from the repository root. The `general` argument rechecks the selected theorems and their transitive dependencies over Init and Std. The Python test checks every move and (3) in the sampled tower constructions.

~~~sh
lake build
lake env lean checks/CheckGeneralReplay.lean
lake env lean checks/CheckReplayBand.lean
lake env lean --run checks/ReplayFiveKernel.lean general
python checks/verify-replay-order.py
~~~
