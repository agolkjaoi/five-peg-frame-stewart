# A four-move lower bound for evacuation from a tower

Start with $N$ disks on peg $A$ of a $p$-peg board. Consider any legal path of length $L$ ending with $A$ empty. Let $q$ be the number of occupied pegs at the end. Then

$$
                 L\ \ge\ 4N-q(2p-q).                             \tag{1}
$$

This estimate applies to every path, including paths that revisit the source. For a usual evacuation $q\le p-2$, so $L\ge4N-p^2+4$. Cutting a full transfer of $n$ disks at the first and last moves of its largest disk gives two such evacuations of $n-1$ disks, the second read backwards. Therefore

$$
                 H_p(n)\ \ge\ 8n-2p^2+1\qquad(n\ge1).           \tag{2}
$$

The FS split cost is exactly the right side for $\binom p2\le n\le\binom{p+1}3$. Together with the preceding levels, this gives tower optimality through **$\binom{p+1}3$ disks for every $p\ge3$**. Menon's preprint states the same tower range. Lean verifies (1), (2) and the tower result without any four-peg distance hypothesis. The proof below gives the endpoint-sensitive estimate (1) by counting moves of individual disks. [Lean theorems](../../lean/HanoiEvacuationCredits.lean) · [Menon, Section 3](https://arxiv.org/pdf/2505.12941) · [FS level formulas and preceding range](general-peg-propagation.md)

## The cuts and the two available counts

For each occupied final peg $C$, let $b_C$ be its final bottom disk and let $t_C$ be the step that **last** moves $b_C$ onto $C$. The disk then stays there. Cuts refer to the board immediately before the indicated step. Order the occupied pegs by increasing $t_C$, followed by all unoccupied pegs other than $A$ in any order. All counts below concern pegs other than $A$.

For an occupied $C$ and a later peg $U$, allow two credits, each worth one move:

- The **prefix** credit belongs to a disk on $U$ at $t_C$ that has made exactly one move before the cut. There is at most one such disk on $U$: two disks that have come straight from $A$ and are still there would have had to arrive smaller first, making the larger arrival illegal.
- The **suffix** credit belongs to a disk on $U$ at $t_C$ that makes exactly one move after the cut and ends on $C$. There is at most one: two disks waiting together on $U$ would have to leave smaller first, blocking the larger disk's final arrival on $C$.

Moves in the suffix include the step defining the cut. That step moves the bottom, so including it has no effect on the move count of any other disk under discussion. There are $q(p-1-q)+\binom q2$ eligible pairs $(C,U)$. We also allow three credits per final bottom.

## Assigning the credits

If a disk makes $c$ moves, its contribution to $4N-L$ is $4-c$. It suffices to pay the positive contributions. Every disk moves at least once because $A$ ends empty. A bottom consumes at most three of its own credits. A bottom that uses at least two moves leaves at least one credit free.

Fix a nonbottom disk $d$ ending on $C$. It is smaller than $b_C$, so it leaves $A$ before $b_C$ first departs. At $t_C$ it has moved at least once and must still move at least once: the step of $b_C$ clears $C$ of smaller disks. Write $U$ for the peg of $d$ at this cut. If $d$ moves fewer than four times, its prefix and suffix counts are $(1,1)$, $(1,2)$ or $(2,1)$.

**A later peg.** If $U$ is later than $C$, use the prefix credit when the prefix count is one, and the suffix credit when the suffix count is one. This pays exactly $4-c$.

**An earlier peg.** Suppose $U$ is occupied in the final board and $t_U<t_C$. Disk $d$ leaves $U$ after $t_C$ while $b_U$ is fixed there, so $d$ is smaller than $b_U$. Its first departure from $A$ preceded the first departure of $b_U$, hence preceded $t_U$. It could not have stayed on $U$ through $t_U$, because $b_U$ had to land there. Thus it made at least two prefix moves and has counts $(2,1)$. Its itinerary is $A\to V\to U\to C$. At the cut $t_U$ it was still on $V$ after exactly one move. Indeed the arrival on $U$ was after $t_U$ and the first move was before $t_U$.

The peg $V$ is later than $U$. It differs from $A$ and $U$. If $V$ had an earlier final bottom, $d$ would leave $V$ with that bottom fixed, so $d$ would be smaller than it. The move $A\to V$ would then have preceded that bottom's departure from $A$. Staying on $V$ until $t_U$ would block its landing. This contradiction proves the order assertion. Assign the single **prefix** credit at $(U,V)$ to $d$. The global uniqueness of a once-moved disk on $V$ at that cut prevents collision with any other assignment, including an assignment for a disk ending on $U$.

**Back on the source.** If $U=A$, the prefix contains at least two moves, so the counts again are $(2,1)$. At most one disk at $A$ at this cut can go directly to its final position on $C$, by the suffix argument. The bottom $b_C$ cannot be moving from $A$ at $t_C$ while this smaller disk sits there. It therefore has at least two moves. Pay the one credit for $d$ with the free credit of $b_C$.

These cases exhaust the possible pegs: $d$ cannot be on $C$ at $t_C$. Each of its credits now has a distinct place. The total allowance is

$$
  3q+2\left(q(p-1-q)+\binom q2\right)=q(2p-q).
$$

This proves (1). The function $q(2p-q)$ increases for $0\le q\le p$, giving the stated evacuation and tower bounds. The empty tower satisfies (1) directly.

## Why the tower line meets FS

At $E=\binom p2$ the previous level gives $F_p(E)=4E-2p+1$. From there each additional disk costs eight moves through $J=\binom{p+1}{3}$. Hence $F_p(n)=4E-2p+1+8(n-E)=8n-2p^2+1$ on that interval. The construction gives $H_p(n)\le F_p(n)$, and (2) gives the reverse inequality. Examples are 35 disks on six pegs, 56 on seven pegs and 84 on eight pegs.

Lean's proof of (1) first minimizes length over paths to the prescribed set of destinations. On a shortest such path, no disk larger than a final bottom ever visits its peg. This supplies the size comparison in the earlier-peg case. The lower bound for this minimum applies to the original path even if it is longer or visits fewer of the prescribed pegs. [Final-bottom invariant](../../lean/HanoiEvacuation.lean) · [Credit assignment and count](../../lean/HanoiEvacuationCredits.lean)

## Exact distance to a set of destinations

Fix $1\le q\le p-2$ destination pegs excluding $A$. Write $D_{p,q}(N)$ for the minimum evacuation length into their union. Put

$$
 B=\sum_{j=0}^{q-1}(p-j-1),\qquad
 E=\sum_{j=0}^{q-1}\binom{p-j}{2}
   =\binom{p+1}{3}-\binom{p-q+1}{3}.
$$

For $0\le N\le E$ the exact answer is

$$
 D_{p,q}(N)=\max\{N,\;2N-q,\;4N-q(2p-q)\}.
$$

Every disk moves. At most one once-moved disk can end on each destination, giving the second lower bound. Equation (1) gives the third. For $N\le q$, move the disks to separate destinations. For $q\le N\le B$, divide the tower into $q$ consecutive groups from smallest to largest. Move group $j$ onto a fresh destination with $p-j$ pegs available, leaving each completed group fixed. Choose its size $s_j$ in $[1,p-j-1]$. Every integer total between the sums of the endpoints is attainable, and the tower transfers cost $\sum_j(2s_j-1)=2N-q$.

For $B\le N\le E$ use $p-j-1\le s_j\le\binom{p-j}{2}$ instead. The transfer with $p-j$ pegs costs $4s_j-2(p-j)+1$, giving $4N-q(2p-q)$ in total. This construction and the exact-distance corollary are given here in the manuscript. The pathwise lower bound and the full tower consequence have Lean proofs.

## Removing a final pile from a putative counterexample

Consider an evacuation of $n-1$ disks with source $A$, second empty final peg $X$, and final board $b$. Fix an occupied destination $C$. Let $S$ consist of **all disks ending on $C$**, and let $R$ be the other disks. Put $s=|S|$ and $r=|R|$. These sets may contain interleaved ranks. Suppose that at every board some peg other than $A$ is empty of $R$. The choice of empty peg may change at every step. For $p\ge4$, the evacuation length $L$ then satisfies

$$
                   2L+1\ \ge\ 2H_p(s)+H_{p-1}(r+1).            \tag{3}
$$

The moves of $S$ project to a tower transfer from $A$ to $C$. For $R$, keep a distinct label on each of the $p-1$ pegs other than a chosen empty peg, keeping the label of $A$ fixed. When a move lands on the omitted peg, choose a non-source peg $U$ that is empty **after** the move. Assign the old label of $U$ to the destination and omit $U$ instead. If $U$ was already empty, the disk makes one ordinary move on the smaller board. If $U$ became empty during this move, the disk keeps its label and the replay uses zero moves. In both cases every other disk keeps its label. This constructs the projected path on $p-1$ pegs with at most the original number of $R$ moves.

At the end $R$ avoids $A,C,X$. At most one of $C,X$ is omitted, so the replay leaves both the pinned source and another peg empty. If its length is $l$, moving one new largest disk and reversing the evacuation with these two pegs exchanged proves $H_{p-1}(r+1)\le2l+1$. Adding the disjoint costs proves (3). For example, two retained disks may visit all three non-source pegs of a four-peg board over time. They never occupy all three at the same instant, so the replay still works. [Lean compression and split inequality](../../lean/HanoiPegCompression.lean)

Choose a least failing disk count across peg counts. Both component sizes $s$ and $r+1$ are smaller than $n$ because $1\le s\le n-1$. Their true distances therefore equal their FS costs. As $s+(r+1)=n$, the right side of (3) is the cost of an admissible FS split and is at least $F_p(n)$. Thus any evacuation with $2L+1<F_p(n)$ must have the following property:

> For **each** occupied final peg $C$, at **some** board, disks ending outside $C$ occupy **every** peg other than $A$ simultaneously.

The board may depend on $C$. Lean proves the statement with optimality hypotheses only for smaller towers on $p$ and $p-1$ pegs. A proof that these witnesses force enough additional moves to meet the FS bound would advance the unrestricted conjecture. [Lean theorem `congestion_of_short_evacuation`](../../lean/HanoiPegCompression.lean)

One can also charge for the disks whose deletion makes a peg available. Keep the $s$ disks ending on $C$ and remove the $y$ other disks that visit $C$ at any time. Write $m$ for their combined number of moves. All remaining disks avoid $C$, so their projected path has a spare peg throughout. The disjoint costs give

$$
 2L+1\ \ge\ 2H_p(s)+H_{p-1}(n-s-y)+2m.
$$

Every removed disk travels from $A$ through $C$ to a different final peg. At most one such disk on each of the other $q-1$ destinations can make exactly two moves. If two take the same route $A\to C\to D$, the smaller must leave $A$ first. It must then leave $C$ before the larger enters, so it permanently blocks the larger's final arrival on $D$. Consequently $m\ge\max(2y,3y-q+1)$. There is also the independent charge $L\ge H_p(s)+D_{p,q-1}(n-1-s)$ from projecting onto the entire complement of the pile. [Lean weighted deletion inequality](../../lean/HanoiPegCompression.lean)

For example, in a five-peg evacuation of 26 disks in at most 110 moves, a final pile of 18 disks is impossible. The pile transfers in at least $H_5(18)=95$ moves. Its eight outsiders finish on at most two pegs, costing at least $4\cdot8-2(10-2)=16$ more by (1). The total is at least 111. This excludes a pile size while leaving other final configurations open. [General lower bound from waiting disks](general-peg-waiting-disks.md)
