# Tower transfers on six pegs through 72 disks

[日本語](../six-through-72.md) · [Integer and marker checks](../../checks/verify-six-through-72.py) · [Parking lemma in Lean](../../lean/HanoiParkingExtension.lean)

We obtain **$H_6(71)=801$ and $H_6(72)=833$**. The proof uses the [computer-assisted result through 70](free-slots.md), including the five-peg certificate checked by Lean, and the [all-size five-peg theorem](five-exact.md). The additional path argument is a manuscript proof. Lean verifies the parking lemma and Python checks the finite inequalities and marker estimates. The [later Lean proof](replay-switch.md) gives both tower values and $\Gamma_6(71)=203$.

## 1. Parking a tower on a prescribed set of pegs

Let $L$ moves take a tower of $m$ disks from peg $A$ to any arrangement on $q$ prescribed pegs excluding $A$, with $1\le q\le p-3$. Put $w$ larger disks underneath it. Run the same moves, transfer the larger tower from $A$ to a different free peg $X$ using the $p-q$ free pegs, then reverse the first stage with $A,X$ exchanged. The intermediate small board is unchanged by the exchange. Hence

$$
 H_p(m+w)\le 2L + F_{p-q}(w).
$$

This uses only the construction on the free pegs. A useful consequence for any peg count is the following. Write $T_{u,l}=\binom{l+u-3}{u-2}$, with $T_{u,0}=0$. Choose $l$ so that
$$
 \sum_{u=p-q+1}^{p} T_{u,l}\ \le m\le\
 \sum_{u=p-q+1}^{p} T_{u,l+1},\qquad w=T_{p-q,l+1}.
$$
If $H_p(m+w)=F_p(m+w)$ at **that one size**, the optimal parking cost is
$$
 \min_{\sum a_u=m}\ \sum_{u=p-q+1}^p F_u(a_u).
$$
Indeed allocate $T_{u,l}\le a_u\le T_{u,l+1}$. Each extra disk in these intervals costs $2^l$. The Pascal recursions for the starting sizes and costs give
$$
 T_{p,l+1}=w+\sum_u T_{u,l},\qquad
 F_p(T_{p,l+1})=F_{p-q}(w)+2\sum_u F_u(T_{u,l}).
$$
The added disks at level $l+1$ cost $2^{l+1}$ each, so $F_p(m+w)=F_{p-q}(w)+2\sum_u F_u(a_u)$. Conversely each partition gives a construction. Transfer successive blocks from smallest to largest, setting aside one destination after each block. In particular the five-peg two-destination formula $\min_{a+b=m}(F_5(a)+F_4(b))$ holds for every $m$. See `extend`, `aligned` and `five_parking_exact` in Lean.

For six pegs the [cap argument](free-slots.md) gives $\Gamma_6(n)\ge4n-85$ at every size. The same-size inequality gives $H_6(n)\ge16n-351$. Use $w=10$, $F_4(10)=49$ to obtain
$$
 2L+49\ge16(m+10)-351,\qquad L\ge8m-120.
$$
This is sharp for $25\le m\le55$. Use $a_6=\min(35,m-10)$ and $a_5=m-a_6$. The Lean statement `six_two` takes `FiveCap`, now supplied by [`FreeSlots.five`](../../lean/HanoiFreeConclusion.lean).

## 2. Ordering the first landing

Assume the least failure is $n=71$ or $72$. Put $W_p(j)=\lfloor F_p(j)/2\rfloor$. The optimal evacuation of $j-1$ disks from a tower, clearing its source $A$ and a second peg $X$, costs $W_p(j)$ whenever FS holds at $j$. This follows by cutting at the first and last move of the largest disk and by reflection. Take a shortest evacuation of $n-1$ disks of length $E\le E_*-1$, where $E_*=W_6(n)$.

On each permitted peg the largest visitor stays from its first arrival, since pinning it and erasing its later moves would otherwise save moves. If a destination is unused it was never visited, and a five-peg evacuation costs $W_5(n)>E_*$. Number disks from 1 in increasing size. Write $b_1<\dots<b_4=n-1$ for the final bottoms. The consecutive groups through these bottoms have sizes $(r,s,u,h)$ and use at most $6,5,4,3$ pegs respectively, since larger disks avoid the earlier destinations.

Let $\ell_i$ be the landing step of $b_i$. Delete the moves of group $i$ strictly before $\min_{j\ge i}\ell_j$, starting each group just before its own cut. The cuts are nondecreasing. At a retained move all smaller disks are in their original positions at that time. Every bottom moves, and every other disk must move after its final bottom lands. If its group is $i$ and that bottom is $b_j$, then $i\le j$, so this move survives. Append one new largest disk move $A\to X$. The remaining length is at least $4n-85$.

Each cut is at or after its bottom's first departure, so the number $D$ deleted satisfies
$$
 B(r,s,u,h):=W_6(r)+W_5(s)+W_4(u)+W_3(h)\le D\le K:=E_*-4n+85.
$$
The lower bound projects onto each group before its own bottom first moves. If another bottom lands before $b_1$, the first two cuts coincide and $B(r+s,0,u,h)$ is also a lower bound. Here are the minima over positive splits of $n-1$.

| $n$ | $E_*$ | $K$ | Merged minimum | Minimum with $s=1$ | Splits with $B\le K$ |
|---:|---:|---:|---:|---:|---:|
|71|400|201|303|295|4|
|72|416|213|311|303|40|

Thus $b_1=r$ lands first and $s\ge2$. Put $P$ for its destination and $k=n-1-r$.

## 3. The first bottom moves directly

Suppose $r+1$ first moves before $r$ settles. Immediately before that step $r$ is on a peg $Q$ distinct from $A,P$. The destination of $r+1$ is also distinct from $A,P,Q$. Let $d$ of the $r-1$ smaller disks be on $P,Q$. All $d$ must move before the landing of $r$ to clear $Q$ for departure or $P$ for arrival. If the prefix up to but excluding the step of $r+1$ has length $J$, then
$$
 J\ge W_6(r+1),\qquad J\ge 8(r-1-d)-120+2d.
$$
Indeed the other $r-1-d$ disks occupy just two pegs. Of the $d+1$ disks on $P,Q$, at most one per peg arrived in one move.

The prefix, the next step and the extra $d$ moves are deleted. The remaining preparation of groups 2 to 4 can still be charged after projecting out disk $r+1$. Consequently
$$
 J+d\le R:=K-1-\min_{s+u+h=k} B(0,s-1,u,h),\qquad d\le d_*:=R-W_6(r+1).
$$
All three sizes in the minimum are positive. Each row has $d_*<0$ or a lower bound for $J+d$ exceeding $R$.

| $n$ | $r$ | $k$ | $R$ | $d_*$ | $8(r-1)-120-5d_*$ | $B'$ | $C$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
|71|35|35|114|2|142|103|−1|
|71|36|34|118|−2|—|111|3|
|72|34|37|110|6|114|91|−9|
|72|35|36|118|6|122|103|−1|
|72|36|35|126|6|130|111|3|
|72|37|34|130|2|158|119|7|
|72|38|33|134|−2|—|119|3|

Thus all larger disks are still on $A$ when $r$ settles. A return of $r$ to $A$ would allow erasing its moves up to that return. If the landing came from another peg, swap that peg with $P$ throughout the prefix and omit the landing. Both were clear of smaller disks at that step. Shortest paths therefore send $r$ directly from $A$ to $P$.

## 4. Tracking after the landing

Each smaller disk must still move. Let $c_i$ count those moves, $S=\sum c_i$, and let $M$ count the large moves. The $k$ large disks avoid $P$. Put $e(k)=W_5(k+1)$ and $\beta=M-e(k)\ge0$. We have
$$
 S+\beta\le B'=E_*-2-W_6(r)-e(k).
$$
If all small disks gather on $P$ at any board, projection gives $E\ge F_6(r)+e(k)\ge E_*$. Otherwise track an actual small disk outside $P$ with a virtual smallest disk on the remaining five pegs. Pay at most one for initial placement from $A$, one per switch and one per horizontal move followed. At each large move the marker occupies a peg of an actual smaller disk and it finishes at an allowed destination. Replacing it by $j$ disks gives, for marker cost $m$,
$$
 \beta\ge e(k+j)-e(k)-mF_5(j).
$$
A one-move small disk ending outside would give $m\le2$. Taking $j=20$ contradicts $\beta\le B'-(r-1)$ in every row. All one-move disks therefore go to $P$, at most one per initial peg.

Write $w\le4$ for their number, $14+t$ for the number with $c_i\le3$, $z$ for the number with $c_i=3$ and $U=\sum(c_i-4)_+$. Counting exactly gives
$$
 S=4(r-1)-2(14+t)-w+z+U,\qquad
 \beta\le C+2t-z-U-(4-w),\qquad C=B'-4(r-1)+32.
$$

We use the [marker bounds and their finite checks](five-peg-36-37.md) with the same single distinguished peg. They depend only on membership on $P$. A continuously available set of outsiders gives $m\le8+U$, or $m\le5,7$ with all counts at most three, four respectively. In the latter case one disk may have five moves if its first move is horizontal and it is the only final outsider. Restriction to an inclusion-minimal tracking set leaves at most three members in the capped cases, since the two smallest among $s\ge2$ members each need at least $2s-3$ moves. The checker replays the finite marker tests.

If $t>0$, at least $t$ disks with $c_i\le3$ are outside at every board. Reversing the gathered subset gives a capped evacuation, hence at most [14 gathered disks](general-peg-move-capacity.md). The [interval bound](general-peg-outside-intervals.md) gives $m\le3+\lfloor z/t\rfloor$. The following choices make the lower bound for $\beta$ strictly exceed its upper bound in all seven rows.

| Condition | $m$ at most | $j$ | $\beta$ at most |
|---|---:|---:|---:|
|$z<t$|3|10|$C+2(r-15)$|
|$t\le z<2t$|4|10|$C+r-15$|
|$2t\le z$|5|4|$C$|

If $t\le0$ and $k\ge34$, take $j=1$. Then $\beta\ge16-(8+U)>C-U$. Only the last row remains.

## 5. The last row

Here $U\le3$ and $m\le7$ suffices since $j=4$ gives $\beta\ge7>3$. If the disks moving at most four times never gather, use their seven-move bound. Otherwise at most 34 gather by the reverse four-move capacity. Of the 37 small disks exactly three move five times. Equality forces $U=3,\ t=z=0,\ w=4,\ \beta=0$. The 34 use $4+20+80=104=W_6(35)$ moves. Reversal up to gathering already uses them all, so they stay there.

Include any one five-move disk. These 35 never gather, since $104+5<112=W_6(36)$. Only the added disk ends outside. If its first move is horizontal, use the special marker check. Otherwise it enters $P$. Its starting peg has a one-move disk waiting to enter $P$. The waiter must be larger, since a smaller waiter would permanently block the entry. It must stay until the added disk first exits.

In the marker model replace the entry and first exit by one horizontal move at exit time. During this interval the representative of the added disk can use the waiter's peg. Removing the temporary presence on $P$ only relaxes entry and exit constraints. At the exit one move reaches the true peg. The resulting model has cap four and retains all later visits, so $m\le7$ also here. This excludes the last row and completes the induction.

~~~sh
python checks/verify-six-through-72.py
lake build
lake env lean checks/CheckParkingExtension.lean
lake env lean --run checks/ReplayFiveKernel.lean general
~~~
