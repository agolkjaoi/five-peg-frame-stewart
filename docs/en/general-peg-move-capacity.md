# How many disks can move at most four times?

Start with a tower on peg $A$ of a $p$-peg board. At the end every disk must be on one of $q$ prescribed pegs outside $A$. For $1\le q\le p-2$, let $U_{p,q}(c)$ be the largest number of disks that can be evacuated when **each disk moves at most $c$ times**. The two exact capacities are

$$
 U_{p,q}(3)=\frac{q(2p-q-1)}2,\qquad
 U_{p,q}(4)=\binom{p+1}{3}-\binom{p-q+1}{3}.
$$

Lean verifies both upper bounds for arbitrary legal evacuations. The constructions below attain them. In the usual evacuation $q=p-2$, these capacities are $\binom p2-1$ and $\binom{p+1}3-1$. Projecting onto just the disks with at most $c$ moves gives the same bound on their number in a path of unrestricted length. [Lean upper bounds](../../lean/HanoiMoveCapacity.lean)

## Counting disks that move at most three times

For each occupied final peg $C$, write $b_C$ for its bottom. Let $t_C$ be the instant just **before** its last arrival there. List the final pegs in order of these times, and put the remaining non-source pegs last. Use one place per final peg and one place per unordered pair of non-source pegs containing a final peg. There are

$$
 q+\binom q2+q(p-1-q)=\frac{q(2p-q-1)}2
$$

places when all destinations are occupied. The number only decreases if some are unused.

Consider any disk $d$ ending on $C$, including $b_C$ itself. At $t_C$ it is outside $C$. If a nonbottom disk is on $A$ at this cut, it must already have left and returned. It has just one move left and goes directly to $C$. At most one disk can do that from the same stack. Also $b_C$ cannot be moving from $A$ with a smaller disk still on $A$. Thus all disks on $A$ at their own cut can use the single place for their final peg.

Suppose instead that $d$ is on a non-source peg $U$ at $t_C$. Both its prefix and suffix contain a move. If $U$ comes later in the order, assign $d$ to $\{C,U\}$. Record either of the following facts, using the prefix option when it has made only one move.

1. At $t_C$ it has moved once, is on $U$, and will visit $C$.
2. At $t_C$ it is on $U$ and has only one move left, straight to its final peg $C$.

If $U$ comes earlier than $C$, disk $d$ must leave $U$ with $b_U$ fixed there. It is smaller than $b_U$, so it first left $A$ before $b_U$ did. It had to be off $U$ when $b_U$ landed. Its only possible itinerary is therefore $A\to V\to U\to C$. At $t_U$ it is on $V$ after one move. If $V$ had a still earlier final bottom, leaving $V$ with that bottom fixed would make $d$ smaller than it. Its first move onto $V$ would then precede that bottom's first departure from $A$, blocking the bottom's landing. Hence $V$ is later than $U$. Assign $d$ to $\{U,V\}$ using option 1 at $t_U$.

It remains to check collisions. Fix a pair with earlier peg $C$ and later peg $U$. Two disks using option 1 would both have come directly from $A$ and still be on $U$. The larger cannot arrive on top of the smaller. Two disks using option 2 would both have to go straight from $U$ to $C$ and stay, which is impossible for the same reason in reverse.

The two options also exclude one another for different disks. A disk that came straight from $A$ and is still on $U$ is underneath every other disk there. A larger disk could only have left the tower after it, and could never have landed under it. If another, smaller disk on $U$ has just one move left to $C$, it blocks the larger disk on $U$ until it moves, then blocks $C$ permanently. The larger disk can never make the visit to $C$ required by option 1. This proves the injection and the first bound.

To attain it, transfer $q$ consecutive groups of sizes $p-1,p-2,\ldots,p-q$ to distinct destinations, leaving completed groups fixed. On $a$ available pegs, a tower of $a-1$ disks moves with every disk moving at most twice.

## Four moves per disk

Among the legal subsequences of the given move list that still evacuate into the permitted destinations, choose a shortest one. Every disk still satisfies its original cap. Whenever the largest visitor reaches a permitted peg, it can be fixed there and its later moves erased. Descending through the disk sizes shows that no disk larger than the final bottom visits that peg. [Lean subsequence argument](../../lean/HanoiEvacuation.lean)

Choose the smallest final bottom $b$, on peg $C$. Let $s$ count the disks strictly smaller than $b$. At its first departure every one of these $s$ disks has cleared two pegs. Every one must move again. Indeed, all final bottoms were still on $A$ before this departure. A smaller disk that never moved again would already be on its own final peg, preventing that peg's bottom from subsequently landing underneath it. If its final bottom is $b$ itself, it must also be off the destination when $b$ lands. Thus the $s$ disks had at most three moves each before the departure. The first bound gives $s+1\le\binom p2$.

Every larger disk avoids $C$ and projects to a $(p-1)$-peg evacuation into $q-1$ destinations, still with at most four moves per disk. Iterating gives

$$
 N\le \binom p2+\binom{p-1}2+\cdots+\binom{p-q+1}2.
$$

The same consecutive-group construction attains this sum. On $a$ available pegs a tower of $\binom a2$ disks can move with a cap of four. Transfer its smallest $a-1$ twice with cap two per transfer. Between them, transfer the remaining $\binom{a-1}2$ disks on $a-1$ pegs by induction. The three-peg base is the three-disk tower. [Lean four-move bound](../../lean/HanoiMoveCapacity.lean)

## Consequences for the true tower distance

Write $H_p(n)$ for the actual tower distance, $F_p(n)$ for the split cost and $J=\binom{p+1}3$. For $n\ge J$, every evacuation of $n$ disks has a disk moving at least five times. Deleting it from a shortest evacuation gives a legal evacuation of $n-1$ disks. Since $H_p(n+1)$ is one plus twice the shortest evacuation length on $n$ disks, this proves

$$
 H_p(n+1)-H_p(n)\ge10\quad(n\ge J),\qquad
 H_p(J+e)\ge F_p(J)+10e\quad(e\ge0).
$$

Here the starting equality at $J$ uses the cubic optimality theorem. The FS increment immediately above $J$ is 16. A four-peg example at seven disks illustrates why demanding eight moves from one disk can fail. Two twelve-move evacuations of the six smaller disks reach the same board. Their count vectors, from smallest to largest, are $(2,4,2,1,2,1)$ and $(4,2,2,1,2,1)$. Reversing the second evacuation after swapping the source and target gives a 25-move transfer with counts $(6,6,4,2,4,2,1)$. The existing five-peg constructions extend this limitation to deletion of any fixed number of disks. [Cubic optimality](general-peg-evacuation.md) · [Five-peg constructions and replays](../README.md#bounded-deletion)

This obstruction also occurs on every $p\ge4$ at the first disk after the cubic boundary. Start with the cap-four evacuation of $J-1$ consisting of full transfers of $\binom a2$ disks on $a=p,p-1,\ldots,3$ pegs. Replace the six-disk transfer on four pegs (17 moves) by the seven-disk transfer above (25 moves). This evacuates $J$ disks at the FS construction cost, with every disk moving at most six times. Deleting one disk from this path recovers at most six of the eight extra evacuation moves. A direct count across several disks gives the stronger affine bound of twelve per extra tower disk. [Waiting-disk argument](general-peg-waiting-disks.md)

There is a separate bound for **every** FS level. Put $k=p-2$, $B_0=\binom p2-1$, and define

$$
 B_{h+1}=k(2B_h+1).
$$

Then every evacuation in which each disk moves fewer than $4\cdot2^h$ times has at most $B_h$ disks. To see the induction step, first take a full tower transfer in which every disk moves at most $2c+1$ times. Cut before the first and after the last move of the largest disk. The prefix and reversed suffix clear two pegs from a tower in each direction. Every smaller disk makes at most $c$ moves on at least one of these disjoint segments. If evacuations with cap $c$ hold at most $K$ disks, projection bounds the union of the two sets by $2K$. The original tower has at most $2K+1$ disks. In an evacuation, the disks ending on each of the at most $k$ final pegs separately perform a full tower transfer. This gives the next bound $k(2K+1)$. [Lean induction](../../lean/HanoiMoveCapacity.lean)

Consequently $H_p(n+1)-H_p(n)\ge 8\cdot2^h$ whenever $n>B_h$. On the FS level with slope $8\cdot2^h$, **one exact distance above $B_h$ implies exact distances through the right endpoint of that level**. The FS construction gives the upper bound at each step. For fixed level $l=h+3$, $B_h=O_l(p^{l-1})$ while the right endpoint is $\binom{p+l-2}{l}=\Theta_l(p^l)$. For example, on 50 pegs the slope-16 level runs from 20,825 to 270,725 disks. An exact value at 117,553 disks would settle the rest of that level, because $B_1=117,552$. Establishing that value or excluding all earlier first failures remains a separate lower-bound problem. [Lean theorem `exact_cell_tail`](../../lean/HanoiMoveCapacity.lean)
