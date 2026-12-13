# A recursive lower bound on five pegs

[日本語](../five-peg-slope24.md) · [Three-disk check](../../checks/verify-five-peg-slope24.py) · [Marker checks](../../checks/verify-five-peg-36-37.py)

For every tower size the manuscript gives

$$
H_5(n)\ge\max(24n-489,\ 32n-889).
$$

The first line is exact at 35. The [38-disk proof](five-peg-38.md) improves it to $24n-465$ for $n\ge38$. A [further refinement](five-peg-snapshots.md) gives $24n-457$ for $n\ge39$. The second reaches 903 at 56, where the FS construction costs 1,023. The argument uses [the four-peg certificate and the same-size transfer](through-35.md), Bousch's four-peg tower theorem, [the cap-three evacuation bound](general-peg-move-capacity.md) and [the five-move marker bound](five-peg-36-37.md). Two finite checks are independent of the tower size. The path arguments have not been formalized in Lean.

## Splitting the cost

Take a shortest evacuation of $N=n-1\ge1$ disks from $A$ to the three pegs other than $A,X$. Its length $E$ gives $H_5(n)=2E+1$. Number disks from one in increasing size. Let $r$ be the smallest final bottom and $P$ its final peg. The largest visitor to a destination stays on its first arrival, since otherwise its later moves could be deleted. Thus the $k=N-r$ larger disks avoid $P$ throughout.

Cut just before $r$ first moves. The prefix costs at least $(H_5(r)-1)/2\ge8r-105$. Write $S$ for the subsequent moves of ranks through $r$. Each must move, as all final bottoms are still on $A$ at the cut. Hence $S\ge\Gamma_5(r)\ge4r-50$. Put $d=4r-24-S\le26$. Write $M$ for the large moves. They give a four-peg evacuation, so $M\ge e_4(k)\ge12k-104$ where $e_4(k)=(H_4(k+1)-1)/2$. The latter line touches at 14 disks.

We prove $M\ge12k-104+d$. This already holds if $d\le0$, if $k\le2$, or if the large disks finish on a single peg since $H_4(k)\ge12k-71$. It also holds if a disk smaller than $r$ makes just one suffix move $U\to V$ disjoint from $P$. The large disks cannot use $U$ before this move. Those on $V$ at the move stay there permanently. After splitting the large disks by final peg, identify $U,V$ in each projection. The group ending on $V$ finishes before the switch and the other group has both pegs empty at the switch. Each group makes a three-peg transfer. [Peg identification argument](general-peg-waiting-disks.md) Since $2^j-1\ge12j-33$, we get $M\ge12k-66$.

## A bounded extraction from arbitrarily long paths

In the remaining case select three of the large disks so both final pegs are represented. Project to these three disks. Record each move as an unordered pair of pegs, with $A,X$ numbered 0,1.

**Extraction lemma.** Every four-peg path of three disks from a tower on 0 to a configuration using exactly pegs 2 and 3 contains a subsequence of at most five pairs with the following property. Three disks with free initial positions can use those pairs, moving every disk at least once and ending off 0 and 1. The directions and disk assignments may change.

Enumerate all paths of the auxiliary three disks from all 64 configurations, stopping at the first success or five moves. This gives 3,856 words. Keeping only subsequence-minimal words leaves 120. Search the original paths with states consisting of the board and the set of unmatched word suffixes. On each edge consume a matching leading letter whenever possible. Greedy matching leaves the largest possible remainder of the input for the next match. Prune a branch when any word is matched, and process each identical state only once. Exactly 2,248 states are reachable before a match, none with the required split endpoint. This covers paths of arbitrary length, including loops.

Insert these auxiliary moves among the $S$ moves at the recorded times. Both endpoints of each move were clear of all small disks. Add a fourth auxiliary disk as the new largest, initially underneath $A$, and move it from $A$ to $X$ at the end. Hence

$$
S+6\ge\Gamma_5(r+4)\ge4(r+4)-50,\qquad d\le16 .
$$

## Charging the cost of tracking

Let $m$ be the minimum number of moves of a virtual smallest disk starting on $A$ and ending on an allowed destination while replaying the large moves in order on the four pegs excluding $P$. Replacing it by a tower of $j$ disks gives $M+mF_4(j)\ge e_4(k+j)$. If $m\le4$, take $j=3$ and gain $36-4\cdot5=16$, enough to cover $d$.

Suppose $m\ge5$. In the suffix let $r$ move $1+a$ times and the smaller disks move $c_i$ times each. Let $Y$ count the disks with $c_i\le3$, let $w,z$ count those with one and three moves respectively, and write $t=Y-9$, $U=\sum_i(c_i-4)_+$. All one-move pairs touch $P$, none touches $A$, and a pair cannot be repeated by two one-move disks. Thus $w\le3$ and

$$
S=1+a+4(r-1)-2Y-w+z+U,\qquad d=2t-(3-w)-z-a-U\le2t-a .
$$

In particular $t\ge1$. Immediately before the landing of $r$ on $P$, the smaller disks clear two pegs including $P$. At any board on either side of this instant, at most nine of the $Y$ disks can be on $P$. Project those on $P$ and run toward the clearance in the appropriate time direction. This gives a cap-three evacuation. Thus at least $t$ are always outside. Track $r$ until its final move and use that step for the first placement in the cap-three tracking lemma, giving $m\le a+5$.

There is also a bound allowing initial occupants of $P$. Make $t$ independent marker replays, following distinct outside representatives at each time. Switch only when a tracked disk enters $P$, choosing an untracked outsider. A disk outside throughout would give $m\le4$. The maximal outside intervals used by the replays therefore include $t$ initial intervals, $t$ terminal intervals and some number $I$ of internal intervals. A chosen interval is followed until expiry, so none is counted twice. Setup and switches use at most $2t+I$ moves. The boundary crossings of the chosen intervals cost at least $2t+2I$ actual moves, even if an interval was chosen partway through. Subtract these from the total $2Y-w+z$ to bound the horizontal moves followed. Consequently

$$
mt\le 2Y-w+z,\qquad
d\le\min(2t,15-(m-4)t)-(m-5).
$$

For $m\ge9$ use the first term if $t\le2$ and the second if $t\ge3$ to get $d\le0$. The other integer bounds give the following choices.

| $m$ | Maximum $d$ | $j$ | $12j-mF_4(j)$ |
| ---: | ---: | ---: | ---: |
| 5 | 10 | 3 | 11 |
| 6 | 6 | 3 | 6 |
| 7 | 4 | 1 | 5 |
| 8 | 1 | 1 | 4 |

Thus $M\ge12k-104+d$, proving $E\ge12N-233$ and $H_5(n)\ge24n-489$.

## Reusing the result

Let $W(k)=12k-104$ below 14 and $W(k)=e_4(k)$ from 14 onwards. In fact $S+M\ge4r-24+W(k)$. For $k\ge14$ use $e_4(k+j)\ge e_4(k)+12j$. The full four-peg transfer and the minimum sum of two three-peg transfers at 14 cost 113 and 254, both at least $e_4(14)+26$. The differences are nondecreasing. Four-peg tower increments never more than double at the next disk. The sum for three pegs is minimized by a balanced split, with increments $2^{\lfloor k/2\rfloor}$, at least the four-peg evacuation increments here.

Consequently for $n\ge2$,

$$
H_5(n)\ge1+2\min_{1\le r<n}
\left\{\frac{H_5(r)-1}{2}+4r-24+W(n-1-r)\right\}.
$$

Use $W(k)\ge16k-160$ and the new bound at $r$ to obtain $32n-889$. To close the next FS interval, it would suffice to show $S+M\ge (8r-104)+(16k-160)$ and use the earlier prefix bound $8r-105$. This remains open. At $r=35,k=20$ the current charge for the small suffix is 116 and the desired charge is 176. The gap doubles to 120 in a tower transfer.

~~~sh
python checks/verify-five-peg-36-37.py
python checks/verify-five-peg-slope24.py
~~~
