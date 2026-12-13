# Five pegs, 39 disks and a lower bound from selected board positions

[日本語](../five-peg-snapshots.md) · [Integer checker](../../checks/verify-five-peg-snapshots.py) · [Earlier count profiles](five-peg-39.md)

The results of this manuscript are

$$
\boxed{H_5(n)\ge24n-457\quad(n\ge39)},\qquad
\boxed{H_5(39)=479}.
$$

Write $H_p(n)$ for the minimum cost of transferring a tower, $F_p(n)$ for the Frame–Stewart construction cost and $e_p(q)$ for the minimum cost of evacuating a tower of $q$ disks so that the source and one more prescribed peg end empty. Since $H_p(q+1)=2e_p(q)+1$, the task at 39 disks is to exclude evacuations of 38 disks in at most 238 moves.

The more it costs to insert a virtual smallest disk among the large moves, the more often the small disks must move. We select board positions using the large moves, then count one small disk at a time. For example, in a case where only 86 moves are available for 24 small disks, eight such positions force at least 87 moves.

We use the [certificate and argument through 35](through-35.md), Bousch's four-peg theorem, the [all-size recursion](five-peg-slope24.md) and the [evacuation capacities](general-peg-move-capacity.md). The earlier enumeration of 27 profiles is unnecessary here. The checker covers the numerical parts. Independent review and formal verification of the full proof, including the path reductions, remain open.

## 1. The initial cut

Suppose $n\ge39$ and $E=e_5(n-1)\le12n-230$. Let $A$ be the source and $C$ the other peg to clear. Number the disks from one in increasing order. Let $r$ be the smallest final bottom and $P$ its peg. In a shortest evacuation the largest visitor to each destination stays there from its first arrival, since any later moves of this disk could be deleted. Thus the $k=n-1-r$ larger disks avoid $P$.

[Section 1 of the previous note](five-peg-39.md) uses this same budget. The recursion excludes $k\ge18$ by $E\ge12n-229$. For the rest, charging the preparation moves using $\Gamma_5(n)\ge4n-50$ gives $11\le k\le17$, with both later rank groups nonempty. Disk $r$ moves directly from $A$ to $P$ before any larger disk moves. Cut just after that step.

* The $N=r-1=n-2-k$ small disks start on the three pegs other than $A,P$. Write $c_d$ for the remaining moves of small disk $d$ and $T$ for their sum.
* Write $M$ for the large moves. We have $M\ge e_4(k)$. The two remaining destinations are $B,D$, with the largest evacuated disk ending on $D$.
* The prefix before disk $r$ moves costs at least $e_5(r-1)\ge8r-105$. Thus

$$
d=4N-21-T,\qquad M\le C_k+d,\qquad C_k=12k-89.
$$

The [extraction from three large disks](five-peg-slope24.md) gives $d\le16$. In that argument $S=1+T$ and $4r-24-S=d$.

On the four pegs other than $P$, let $m$ be the minimum cost of a virtual smallest disk starting on $A$, ending on $B$ or $D$ and replaying the prescribed large moves in order. Replacing it with a tower of $j$ disks gives

$$
 M\ge G_k(m)=\max_{0\le j\le10}\{e_4(k+j)-mF_4(j)\}.
$$

For every $k=11,\ldots,17$ we have $G_k(3)>C_k+16$, hence $m\ge4$.

## 2. Selecting the boards

**Lemma.** For $2\le b\le m$ one can select $b$ successive snapshots, starting at the initial cut $R_0$ and ending at the final board $R_{b-1}$, such that a small disk off $P$ at either end of any interval between consecutive snapshots must move in that interval.

**Proof.** At a large step, the marker can occupy either of the two pegs untouched by that step on the reduced board. For each possible position record the least marker cost of reaching it at this step. At the first large step both positions cost one since the step touches $A$. Impose the further pair of choices $B,D$ at the end.

The minimum never decreases and rises by at most one per step, since any position can be reached in one move from a previously cheapest one. Whenever it rises, **both available positions have the new minimum cost**.

Take intermediate snapshots when the minimum first reaches $2,3,\ldots,b-1$. These are large moves, so the small disks do not change positions during the steps. If a small disk remained motionless outside $P$ over an interval, a marker could wait there. For the first interval it costs one to put it there. For every subsequent interval the peg is reachable at the preceding snapshot's minimum. At the final board an outsider is necessarily on $B$ or $D$. Waiting would contradict the required rise. Entering or leaving $P$ already entails a move, proving the lemma.

### A general bound and the Lean proof

[HanoiSnapshots.lean](../../lean/HanoiSnapshots.lean) proves the interval property by a second construction. End each interval as soon as every small disk that started it outside has moved. The last one to move for the first time protected its initial peg up to its departure. Since that step itself moves a small disk, a virtual tower parked there is compatible with the large moves of the entire interval. An interval may be empty when all selected disks start it inside. If an initial outsider stays still for the entire remaining path, park on its peg for the rest of the path. That peg is already an allowed destination.

For $p$ pegs let $K_i$ bound the number of disks in an evacuation with at most $i$ moves per disk, with $K_0=0$. Suppose the small disks initially clear $P$ and a second peg, and the large disks avoid $P$. If no schedule of at most $l$ placements can finish on an allowed peg, we obtain $l$ intervals and
$$
 T+\sum_{i=0}^{l-1}K_i\ge lN.
$$

Lean sums $\min(i,a_i)$ at each snapshot. Whenever a disk starts the gap outside or has already spent more than $i$ moves, this value goes up by one at the next snapshot. Those for which it does not increase are among the $K_i$ disks at this cut. The theorem `parking_or_cost` includes applying the capacity by reversal. The five-peg instance with $l=5$ is `five_peg_dichotomy`. Given transfer costs for a $j$-disk tower, `price_of_parking` bounds the corresponding evacuation by $M+lF_{p-1}(j)$ in the schedule case. The weighted inequalities in Section 3 and the last counting argument in Section 7 are outside the scope of these Lean proofs.

## 3. Adding the charges for individual disks

For a particular small disk let $a_i$ be the number of its moves by $R_i$, counted from $R_0$. Count each of the following terms only when the disk is on $P$ at $R_i$, setting both to zero otherwise.

$$
 D_i(s)=(s-a_i)_+,\qquad Q_i(s)={\bf1}_{a_i\le s}.
$$

At any one snapshot, sums over disks have the following upper bounds.

| $s$ | 1 | 2 | 3 | 4 | 8 |
| --- | ---: | ---: | ---: | ---: | ---: |
| $\sum D_i(s)$ | | 3 | | 21 | 97 |
| $\sum Q_i(s)$ | 3 | 9 | 9 | 19 | |

Indeed, any $q$ disks on $P$ give an evacuation by reversal to $R_0$. Take those with $a_i<s$ and use $e_5(q)\ge2q-3,4q-21,8q-97$ for the first row. For the second row use at most one direct arrival per destination and the evacuation capacities at three and four moves. At most six disks can have exactly two moves, since the unordered pair of intermediate and final peg in the reversal cannot repeat. [Pair argument](five-peg-38.md)

The table gives these lower bounds for $T$.

| Snapshots $b$ | Lower bound | Single-disk cases checked |
| ---: | ---: | ---: |
| 6 | $5N-40$ | 32 |
| 7 | $6N-60$ | 80 |
| 8 | $(44N-451)/7$ | 192 |
| 11 | $(356N-4069)/49$ | 779 |
| 15 | $(497N-5926)/64$ | 1,761 |

**Six snapshots by hand.** The quantity $i-a_i$ starts at zero. Each first attainment of a positive integer requires an interval with no move, so the disk was on $P$ at both ends. At the starting index $i$ of this interval we have $a_i\le i$. Index zero is unavailable since all disks start outside. The final value is $5-c_d$, so
$$
 5-c_d\le\sum_{i=1}^4 Q_i(i).
$$
The right side summed over disks is at most $3+9+9+19=40$. The same argument works for arbitrary numbers of pegs and snapshots.

**Eight snapshots.** For each disk we have
$$
7c_d+D_2(2)+D_2(4)+D_3(4)+D_4(8)+D_5(8)+2D_6(8)+2Q_3(3)\ge44.
$$
The added terms over all disks cost at most $3+21+21+97+97+194+18=451$.

**How to check each row.** Let $x_i$ be one outside and zero inside, with $x_0=1$. Section 2 gives
$$
 u_i=\sum_{j=i}^{b-2}\max(x_j,x_{j+1}),\qquad c_d\ge u_0,\qquad a_i\le c_d-u_i.
$$
Using the upper bound in place of $a_i$ can only decrease the left side. With eight snapshots we need only test $u_0\le c_d\le6$, since $7c_d$ alone suffices for larger counts. The other rows use the same test. All integer weights appear in `RULES` in the [checker](../../checks/verify-five-peg-snapshots.py). A triple $(i,s,w)$ means $wD_i(s)$ and $(i,-s,w)$ means $wQ_i(s)$ for $s>0$. Verifying the bounds needs no optimization software.

## 4. Comparing the two costs

Group the marker costs as 6, 7, 8–10, 11–14 and at least 15. Use the successive rows of Section 3 and charge the large disks $G_k(6),G_k(7),G_k(10),G_k(14),e_4(k)$ respectively. At $N=37-k$, round the lower bound up and subtract the allowance $4N-21+C_k-M$, using the indicated lower bound on $M$. The resulting margins are

| $k$ | 6 | 7 | 8–10 | 11–14 | 15 or more |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 11 | 6 | 11 | 13 | 20 | 24 |
| 12 | 1 | 5 | 7 | 13 | 16 |
| 13 | 4 | 3 | 1 | 6 | 8 |
| 14 | 7 | 5 | 1 | 1 | 1 |
| 15 | 10 | 7 | 2 | 1 | 1 |
| 16 | 21 | 9 | 4 | 2 | 1 |
| 17 | 40 | 23 | 6 | 3 | 1 |

All margins are positive. As $N$ increases the lower bounds grow faster than the allowance. Only marker costs four and five remain.

## 5. Equality with four and five snapshots

For four snapshots let $u$ count the small disks that avoid $P$ and move three times. Each disk satisfies
$$
 4-c_d\le Q_1(1)+Q_2(2)+Q_3(3)+{\bf1}_{\text{one of the }u\text{ disks}}.
$$
Indeed, a disk with at most three moves outside at every snapshot has only one move in each interval, so it never visits $P$. The remaining possibilities are covered by the small single-disk test below. Summing just for $c_d\le3$ with the allowance $3+9+9=21$ gives
$$
 d+U\le u,\qquad U=\sum_d(c_d-4)_+ .
$$

For five snapshots and any $1\le i<j<l\le4$ we have
$$
 4-c_d\le Q_i(1)+Q_j(2)+Q_l(3).
$$
Hence $d+U\le0$. For $d=0$ all disks have cap four and each attains equality for every choice of the triple. **Every disk ending outside must then make exactly one horizontal move in each interval.**

For these tests enumerate the inside/outside sequences starting with $x_0=1$ and the move counts in all gaps, with total at most four. If either end is outside the gap costs at least one. With both ends inside the cost is zero or at least two. Use the actual prefix sums for the $Q$ terms. For the five-snapshot equality statement retain just sequences attaining equality for all four triples.

If $m=5$ then $G_k(5)\ge C_k$ forces $d=0$ and $k=11,12$. At most 19 disks end inside. At least $N-19\ge6$ end outside, all avoiding $P$. Keep four in the large projection. Preparing their positions costs at most nine and their remaining moves cost sixteen, giving $e_4(k+4)\le C_k+25$, impossible. [Preparing arbitrary configurations](general-peg-fifth-disk.md)

If $m=4$ then $G_k(4)>C_k$ and $1\le d\le u$. For $k\ge12$ we have $G_k(4)>C_k+3$ so $u\ge4$. Keeping four gives $e_4(k+4)\le C_k+16+9+12$, impossible.

For $k=11$ we have $C_k=43$. The four-peg certificate gives $d\le u\le10$. If $d\ge4$, then $e_4(15)\le43+10+21<80$. If $d\le3$ and $u\ge2$, then $e_4(13)\le43+3+3+6<56$. Using $G_{11}(4)=44$ leaves only
$$
 k=11,\quad M=44,\quad d=u=1,\quad U=0,\quad T=4N-22 .
$$
Call the three-move avoider $V$.

## 6. Two mandatory moves among eleven large disks

Place $V$ in one move and replay it with the large disks. This costs $44+4=e_4(12)$. Replacing each of its moves by a transfer of three virtual disks gives $44+4\cdot5=e_4(14)$.

Apply the [final-landing cut](five-peg-36-37.md) to these two optimal four-peg evacuations. For $q=12,14$ disks, [Grosu's bound](../../lean/HanoiGrosuFour.lean) gives $\Gamma_4(q+1)\ge26,34$ respectively, allowing deletion of at most 23 and 31 moves. The only splits whose preparation charge $\lfloor F_4(q-h)/2\rfloor+\lfloor F_3(h)/2\rfloor$ fits are $(9,3),(8,4)$ at 12 and $(10,4)$ at 14. Each uses the entire allowance. Thus the two bottoms settle in order, each moving once.

Both destinations already have large bottoms. The real large disks therefore have split $(7,4)$. Suppose there are $b'$ large moves and $v$ marker transfers including initialization before the seventh large disk lands on $B$ from $A$. Equality in the two preparation charges gives
$$
 b'+v=e_4(7)=16,\qquad b'+5v=e_4(9)=24.
$$
Hence $b'=14,\ v=2$.

Back on five pegs, deleting each group's moves before its bottom settles removes 14 and 7 moves from the two large groups. Append a new largest disk and move it once. The resulting twelve large disks move $44-14-7+1=24$ times in total. These twelve and $V$ all avoid $P$, so at most nine of the twelve can move at most three times. At most six can move once, one per unordered pair. Since $24=6+2\cdot3+4\cdot3$, the counts must be six ones, three twos and three fours.

In particular every pair is used by a one-move disk. The last four disks and the appended disk avoid $B$. The seventh large disk goes $A\to B$, with the other six on $C,D$ at that instant. Consequently **one of the six must have just the move $C\to B$ remaining, and another just the move $D\to B$.**

## 7. At least seven outsiders, at most six

Choose four snapshots satisfying Section 2 as follows. Keep the initial cut $R_0$ and the final board $R_3$.

* Take $R_1$ at the move $A\to B$ of the seventh large disk. If any small disk has stayed still so far, put a marker on its peg for one move and replay the first 14 large moves. This evacuates seven disks to $C,D$ for $15<e_4(7)=16$. Thus all small disks have moved.
* Take $R_2$ at the first large step by which both $C$ and $D$ have been touched by large moves since $R_1$. Every outsider at $R_1$ was on $C$ or $D$ and has therefore moved.
* This happens no later than the landing of the largest evacuated disk on $D$. At that landing the other three of the last four form a tower on $C$. Transferring it to $D$ afterwards uses all three pegs $A,C,D$. Only $B$ could allow a stationary outsider through the last interval. But from the later of $C,D$ to be touched, Section 6 forces a move to $B$ at or after $R_2$. If that step itself is $R_2$, no small disk is on $B$ there. Thus the final interval also has the desired property.

At $R_2$ at most 19 small disks can be on $P$, since all have cap four. With $N\ge26$, **at least seven are outside**. They occupy a subset of the pair $L$ of pegs untouched by the defining large move on the reduced board.

Since $d=u=1$ the four-snapshot inequality uses all its allowances. At $R_2$ exactly nine small disks are inside with at most two moves. At most six have exactly two, so at least three have moved once. Each already moved by $R_1$, exhausting the three one-move positions there. Thus **every one-move insider at $R_1$ is still inside at $R_2$**.

* Every outsider at $R_2$ has spent at least two moves. One with exactly two has spent one in each interval and was outside at $R_1$. Its second move goes from $C$ or $D$ to a peg in $L$. No two such disks use the same ordered pair. The smaller would arrive first and block the larger. Excluding moves to the same peg leaves at most $4-|\{C,D\}\cap L|$ possibilities. Disk $V$ is among them since it moves once in each of the three intervals.
* An outsider that has spent at least three moves has just one left. Among **all** outsiders with one move left, at most two go to $P$, one per source. One going to $D$ must wait until the final three-disk transfer finishes, so its source must be $B$. Moreover a move $B\to D$ excludes a permanent arrival on $B$ from another such outsider. Arriving first would block the departure, and arriving later would require waiting on $A,C$ or $D$ throughout that transfer. Thus the number going to $B$ or $D$ is at most one if $B\in L$, at most two otherwise.

Disk $V$ also belongs in the second count, so subtract it from the first. If $B\notin L$, the pair $L$ shares at least one peg with $C,D$. Therefore
$$
 \#\text{outsiders}\le
 \begin{cases}
 (4-1)+(2+1)=6 & (B\in L),\\
 (3-1)+(2+2)=6 & (B\notin L).
 \end{cases}
$$
This contradicts the lower bound of seven and excludes the last case.

Consequently $E\ge12n-229$ and $H_5(n)\ge24n-457$. At 39 disks transfer 20 on five pegs in 111 moves and evacuate the other 18 on four pegs in 128 moves. Thus $H_5(39)=2(111+128)+1=479$.

## Reproduction

After the [checks through 35](through-35.md), run

~~~sh
lake build HanoiSnapshots
python checks/verify-five-peg-36-37.py
python checks/verify-five-peg-slope24.py
python checks/verify-five-peg-snapshots.py
~~~

The last program checks the preparation charges, single-disk sequences, weights, integer margins, four-peg equalities and the last peg-pair bounds. It needs no enumeration of actual Hanoi paths.
