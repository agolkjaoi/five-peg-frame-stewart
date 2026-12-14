# Five pegs at 36 and 37 disks

[日本語の36枚の証明](../five-peg-36.md) · [37枚の証明](../five-peg-37.md) · [Integer and marker checks](../../checks/verify-five-peg-36-37.py)

The manuscript gives **$H_5(36)=383$ and $H_5(37)=415$**. It uses [optimality through 35](through-35.md), Bousch's four-peg tower theorem, and the [three- and four-move capacities](general-peg-move-capacity.md). The path reductions are proofs on paper. The program checks the integer cases and several finite statements about tracking one disk. It does not certify the path reductions in Lean. The separate research bundle's reference to 37 disks is not a premise.

## Deleting more preparation moves

Let $H_p(n)$ be the tower distance, $F_p(n)$ the FS construction cost, $e_p(k)=(H_p(k+1)-1)/2$ the cost of clearing the source and another peg from a tower of $k$ disks, and $\Gamma_p(n)$ the distance to move every disk with free endpoints. Suppose $n$ is a first failure on $p$ pegs, with optimality known on fewer pegs. Put $E_*= (F_p(n)-1)/2$, $E=e_p(n-1)$ and $C_p(n)=(F_p(n)+2p-1)/4$.

In a shortest evacuation the largest disk ever visiting a destination stays from its first arrival. Otherwise pin it there and delete its subsequent moves. Number disks from one in increasing size. Write the final bottoms as $b_1<\cdots<b_g$, starting with $b_0=0$. Group $i$ comprises the $n_i=b_i-b_{i-1}$ ranks through $b_i$ and avoids the first $i-1$ destinations throughout. Put $q_i=p-i+1$.

In the [same-size transfer proof](README.md#essential-paths-at-the-same-disk-count), delete each group's moves before its bottom first moves. Write $D$ for the number deleted, $D_0=(\sum_i F_{q_i}(n_i)-g)/2$ for the minimum preparation charge, and $L=E-D+1$ for the essential length after appending a new largest disk. Then

$$
C_p(n)-L=E_*-E+(D-D_0)+\tfrac12(\Delta+p-2-g),
\qquad \Delta=\sum_i F_{q_i}(n_i)-E_*\ge0 .
$$

In particular $F_p(n)-H_p(n)\le2(C_p(n)-\Gamma_p(n))$ at a first failure. The identity $L+(D-D_0)=E-D_0+1$ explains why one needs information about the actual path.

Let $\ell_i$ be the time of the last move of $b_i$. Instead delete every group-$i$ move strictly before $t_i=\min_{j\ge i}\ell_j$, starting the group in its configuration just before this step. The cuts are nondecreasing. At a retained move, all smaller disks have already reached their cuts and occupy their original positions at that time. Each final bottom's last move survives. A disk above a bottom $b_j$ at the end moves after that bottom lands, and belongs to a group $i\le j$. Thus every disk still moves. Also $t_i$ is at least the first move time of $b_i$ because no larger disk originally left the tower sooner.

## The first bottom moves directly to its destination

Let $n=36$ or $37$ and suppose $E\le F_5(n)/2-1/2-1$, i.e. at most 190 or 206. Pad missing groups with zeros on the right. For the three group sizes $r,s,h$, put

$$
B(r,s,h)=\lfloor F_5(r)/2\rfloor+\lfloor F_4(s)/2\rfloor+\lfloor F_3(h)/2\rfloor .
$$

After deleting $D'$ moves at the new cuts and appending the $n$th disk, the essential length is $E-D'+1$. The [omitted-peg count](through-35.md) gives $4n-50$ plus at least the sum of the positive excesses over four moves per disk. After the final landing of the largest evacuated disk the other $h-1$ disks of its group must transfer on three pegs. Each needs at least its usual power-of-two count, by induction before and after the largest move. All these moves survive. Hence

$$
B(r,s,h)\le D'\le K=\lfloor F_5(n)/2\rfloor-(4n-50)-\sum_{i=0}^{h-2}(2^i-4)_+.
$$

There are two splits at 36, $(20,11,4)$ and $(21,10,4)$. At 37 the eleven splits are as follows.

| $r$ | $(s,h)$ |
| ---: | --- |
| 19 | (13,4) |
| 20 | (11,5), (12,4), (13,3) |
| 21 | (10,5), (11,4), (12,3) |
| 22 | (10,4), (11,3) |
| 23 | (9,4), (10,3) |

In all cases $B(r+s,0,h)>K$ and $B(r,s+h,0)>K$. An inversion of adjacent final landing times would merge their cuts. All preparation up to the first move of the larger bottom would then be deleted for the combined group, giving one of these impossible charges. Thus $t_i=\ell_i$ in order.

If disk $r+1$ first moves before $\ell_1$, all preparation for that move, the move itself, and the preparations for the two remaining groups with $r+1$ removed are deleted. Write $A$ for the source, $P$ for the final peg of $r$ and $Q$ for its current peg at that move. These are distinct from each other and the destination of $r+1$. The $d$ smaller disks on $P,Q$ must move before $\ell_1$, using further deleted moves. Hence $d\le K-B(r+1,s-1,h)-1\le6$. The remaining peg already holds a tower of $r-1-d$ disks. The other $d+1$ disks on $P,Q$ cost at least $2d$ because at most one per peg can arrive in one move. Projecting these disjoint sets gives

$$
F_5(r-1-d)+2d\le K-1-B(0,s-1,h)-d.
$$

No candidate $d$ survives. Therefore $r$ settles before any larger disk moves. Any return to $A$ permits erasing its moves up to that return. If the final move comes from a different peg, exchange that peg and $P$ in the entire prefix and omit the landing. Both pegs were clear of smaller disks at the landing and all larger ones were on $A$. Shortest paths therefore move $r$ directly from $A$ to $P$.

## Tracking on four pegs

After this step all $r-1$ smaller disks are off $A,P$ and each must still move. The $k=n-1-r$ larger disks start on $A$ and always avoid $P$. Let $c_i$ be the remaining count of small disk $i$, and $M$ the total number of large moves. Some small disk is always off $P$ because gathering them all would cost $F_5(r)$, and the large disks independently cost $e_4(k)$.

On the four pegs excluding $P$, follow an actual outside small disk with a virtual smallest disk. A switch can be made at a small move. The initial placement from $A$ costs at most one. At every large move the marker is where an actual small disk stood, and it finishes at an allowed destination. Replacing each marker move by a transfer of a tower of $j$ disks gives

$$
e_4(k+j)\le M+mF_4(j)
$$

for a marker cost $m$. A one-move small disk staying off $P$ would give $m\le2$, contradicting this inequality with $j=4$ at 36 or $j=6$ at 37, using $M\le E-\lfloor F_5(r)/2\rfloor-r$. Thus every one-move disk goes to $P$, at most one from each of three pegs.

Put $t=\#\{i:c_i\le3\}-9$, $z=\#\{i:c_i=3\}$, $U=\sum_i(c_i-4)_+$. With $w\le3$ singletons the small cost is $4(r-1)-2(t+9)-w+z+U$. Consequently $e_4(k)\le M\le C+2t-z-U$.

| $n$ | $r$ in order | $C$ in order |
| ---: | --- | --- |
| 36 | 20, 21 | 79, 67 |
| 37 | 19, 20, 21, 22, 23 | 103, 95, 83, 71, 59 |

### A general bound on the cost of tracking

Choose an inclusion-minimal set $S$ of small disks with at least one outside at every board. For each $d\in S$ there is a time $T_d$ when it alone is outside among $S$. Let $x$ be the smallest in $S$, $s=|S|$. While a disk is on $P$, the membership of larger disks on $P$ is fixed.

Disk $x$ needs distinct visits at all $T_j$ for $j\ne x$. Each other disk $d$ with $q_d$ larger members needs distinct visits at $T_x$ and every $T_j$ with $j>d$. It must spend at least $2q_d+1$ moves entering and leaving $P$. Thus when $s\ge2$ the two smallest each need at least $2s-3$ moves. Track $x$ and during each of its visits switch to a disk outside for that whole visit. Switches are paid by $x$'s own moves. Only horizontal moves of the substitutes cost extra. For any positive integer $B$ this gives

$$
m\le1+c_x+\sum_{d\in S\setminus\{x\}}(c_d-2q_d-1)_+
\le 1+B+\lfloor B^2/4\rfloor+\sum_i(c_i-B)_+ .
$$

At $B=4$ we can save one more, giving $m\le8+U$. One member suffices trivially. Otherwise the largest member spends at least one move entering $P$. If it spends two or more moves on entries and exits we save one in the sum. If it enters only once, track it from the start to that entry, then switch to $x$. At the largest member's witness time $x$ was on $P$, and at the entry it must be outside. Thus $x$ has spent at least two moves. The costs, apart from $U$, are one initial placement, three horizontal moves at most, one switch, at most two remaining moves of $x$, and at most one extra horizontal move from the remaining substitutes.

### Finite marker bounds

With all counts at most four, or just one allowed five, $s\le3$ by the two-smallest bound. Check all such sizes on the abstraction keeping only membership on $P$. A horizontal move is allowed for any outsider. An entry or exit requires no smaller disk on $P$. Forbid the all-inside state. Keep the minimum marker cost per outside representative, initially one. On a step, take the smaller of the old cost to follow that representative (add one for its own horizontal move) and the previous minimum plus one for switching. Inside costs are infinite. Unselected disks and large moves need no transition. This relaxation includes every physical path and each computed choice of a representative works on the physical path.

The maximum over terminal states is at most five with cap three, and seven with cap four. It is also at most seven with one special cap-five disk when its first move is horizontal and it alone finishes outside. The checker covers all ranks of this disk.

### Applying the bounds

For $t>0$, among the disks with at most three moves at least $t$ are always outside. Reversing the subset on $P$ gives a capped evacuation of at most nine disks. The [interval average](general-peg-outside-intervals.md) gives $m\le3+\lfloor z/t\rfloor$. At 36 use $j=1$ for $t\le4$ and $j=3$ otherwise. At 37 also use the five-move bound. Choose $j=3$ for $t\le8$, $j=4$ for $9\le t\le12$, and $j=5$ for $t=13$. In every case $M+mF_4(j)<e_4(k+j)$.

For $t\le0$ and $r\le22$, $m\le8+U$ and $j=1$ already suffice. The [Japanese 36-disk proof](../five-peg-36.md) includes an alternative tracking argument for this step.

At $n=37,r=23,t\le0$, $M\ge56$ forces $U\le3$. A marker costing seven is enough since $59+7F_4(3)=94<96=e_4(16)$. Among the 22 small disks at least 19 move at most four times. If they never gather on $P$, use the cap-four marker. If they gather, at most 19 do by the reverse four-move capacity. Thus exactly three disks move five times and the bounds force $M=56$, $t=z=0$, $w=3$. The 19 use $3+12+40=55$ moves. Reversal at their gathering costs at least $e_5(19)=55$, so all stay there. Add any one of the three special disks. These 20 can never gather since $55+5<e_5(20)=63$. Only the special disk ends outside among these 20.

If its first move is horizontal, the special marker check applies. Otherwise it goes straight to $P$. Each initial peg has a one-move disk waiting to go to $P$. The special disk must be above its waiter, since a smaller waiter would block its arrival permanently. That waiter cannot move until the special disk leaves $P$. In the marker model replace this initial visit by one horizontal move at the first exit. Until then use the waiter's peg, then move to the actual exit peg. Removing the visit only relaxes the constraints on other entries and exits. Keeping all subsequent visits gives cap four, hence $m\le7$. This excludes the last case.

The matching constructions transfer the first 20 disks in 111 moves and evacuate the remaining 15 or 16 disks on four pegs in 80 or 96 moves. Doubling and adding one gives 383 and 415.

### Lower bound for 38 disks

At 38 disks test $E\le218$, replacing the constant in $K$ by 117. Fourteen splits survive, with $19\le r\le24$. All pass the direct-landing deduction. For $k=37-r$ the successive constants $C$ are 115, 107, 95, 83, 71 and 59. Extend the $j=5$ case to $t=14$. For $t\le0$ use $m\le8+U$ when $k\ge14$. When $k=13$, at least 20 of the 23 small disks move at most four times since $U\le3$, giving $m\le7$. Hence **$439\le H_5(38)\le447$**. The [next argument](five-peg-38.md) excludes evacuation costs 219 through 222. The [all-size recursion](five-peg-slope24.md) uses the tracking argument without assuming that the tower is a first failure.

~~~sh
python checks/verify-five-peg-36-37.py
~~~
