# A 1,771-disk bound for Grosu's five-peg conjecture

**Update.** The [short-gap argument](grosu-gaps.md) reduces the bound to **1,140 disks** using this result for levels 21 and above.

[日本語](../grosu-levels.md) · [Common-cut proof](grosu-switch.md) · [Integer checker](../../checks/verify-grosu-levels.py)

**Theorem (computer-assisted manuscript).** Let $\Gamma_5(n)$ be the shortest path moving every disk at least once on five pegs, with free endpoints. Put $G_5(n)=n$ for $n\le3$ and $G_5(n)=(F_5(n)+9)/4$ for $n\ge4$, where $F_p$ is the Frame–Stewart transfer count. If [Grosu's Conjecture 6](https://arxiv.org/pdf/1508.04272) fails for five pegs, its first failure satisfies

$$
 n_0\le T_{21}=\binom{23}3=1771.
$$

The cutoff leaves equality through 1,771 to be proved. The checker verifies inequalities for intervals of parameters. It does not search paths on 1,771 disks. The path arguments are manuscript proofs. The [Lean file](../../lean/HanoiGrosuCut.lean) covers only the earlier cut and reinsertion lemmas.

The earlier bound was $T_{2^{1024}}$. We keep Sections 1–3 and 8 of the common-cut proof, and the mark construction of Section 4. We replace the estimates for the number and cost of placements. The main change is to bound the **total cost of gaps up to each number of outside disks**. A gap at a low count is then accounted for at every higher threshold. The same argument permits tracking real disks for just one central interval of the schedule.

## 1. Reduction to a placement problem

Assume a first failure at $T_L<n\le T_{L+1}$ with $L\ge21$, where $T_L=\binom{L+2}3$, $U_L=\binom{L+1}2$, $\lambda=2^{L-2}$. The [same-size argument](README.md#essential-paths-at-the-same-disk-count) gives exact five-peg tower distances below $n$. Use $e_5(v)=(F_5(v+1)-1)/2$ and $\Theta_5(v)=(F_5(v)+1)/2$ as in the earlier proof.

Take the two arms of Sections 1–2. Recall that $r$ small disks all move in each arm, $R=r+\epsilon$ with $\epsilon\in\{0,1\}$, and $m=n-R=x+y+z$ large disks move in one or both arms. Write $S_i,M_i$ for small and large move counts in arm $i$. The total is $\epsilon+S_1+S_2+M_1+M_2$. The cut gives $x+y\ge2U_{L-1}+1$. The only preliminary size conditions are $r>0$ and $x,y\ge3$. In fact, with $v=\lceil\log_2(L+1)\rceil\le L/4$,
$$
 G_4(U_{L+v})=2+\lambda(L+v-1)2^v>G_5(T_{L+1}).
$$
If $r=0$, use [the two-cut bound](grosu-cut.md) and $T_L/2>U_{L+v}$. Otherwise $x+z,y+z<U_{L+v}$, and $2U_{L-1}+1-U_{L+v}\ge3$.

**Four-peg price at several slopes.** For any $b\ge0$, Sections 3 and 8 give
$$
 M_1+M_2\ge P_{L+b}(m),\qquad
 P_j(m)=3+2^{j-2}(m-j^2+2j-3).
$$
Indeed this is $\mathcal P(u)+\mathcal Q(m-u)$ at level $j$. To use Section 8 alone, suppose the displayed bound fails. Subtract the first-arm bound of Section 3 to get (6) of the earlier note directly, without any assumption on the small disks. All steps of Section 8 apply at $j\ge21$. In the case with one high disk and an earlier move of the low bottom, $G_4(s-1)>2^{j-2}$ follows already from $s\ge U_{j-1}-1$.

Let $T=T_{L-2}$, $B=1+\binom{L-2}{2}$ and
$$
 A_0=\lambda(B+R-T)/2-\epsilon.
$$
Then $2A_0+\epsilon+P_L(m)=G_5(n)+1-\epsilon$. Consider one arm with $S$ small moves. If $d=A_0-S\le0$, add nothing. Otherwise put $\delta=d/\lambda$. On this arm the large disks avoid one peg $P$. We will insert $j$ virtual disks smaller than all the large disks, on the four available pegs, starting as a tower on the peg blocked on the other arm. Every inserted disk must move. For their total move count $C$ it suffices that for some integer $b\ge0$
$$
 \delta+C/\lambda \le
 J_b(j)=2^b\big(j+(1-2b)L-2-b^2+2b\big)-(L-2). \tag{1}
$$
In particular $J_0(j)=j$. To see why the gains for the two arms can be added, put $P_*(m)=\max_{b\ge0}P_{L+b}(m)$. The gain $(P_*(m+j)-P_L(m))/\lambda$ is at least $J_b(j)$ because $m\ge L^2-L+1$. For two positive choices use the **larger** of their two slopes for the second increment. More explicitly, if $b_1\le b_2$, use slope $b_2$ first, gaining at least $J_{b_2}(j_2)$, then the same slope gains $2^{b_2}j_1\ge J_{b_1}(j_1)$ since $J_b(0)\le0$. The price applies to both augmented arms because each new tower can stay stationary on the other side. Subtracting the insertion costs contradicts the strict shortfall.

For the size bounds write $p=A_0/\lambda$, $s=S/\lambda=p-\delta$. We have
$$
 p\le(L^2+4)/2,\qquad 0<\delta\le(L^2+4)/4,\qquad
 p\ge(B-1)/6+4\delta/3. \tag{2}
$$
The first uses $R\le T_{L+1}-L^2+L-1$. For the second use $S\ge G_5(r)$ and $F_5(r)+1\ge\lambda(B+r-T)$. When $r>T_{L-1}$ the next slope gives at least one further $\lambda$, covering $\epsilon=1$. When $r\le T_{L-1}$ use $B+R-T+\epsilon\le B+U_{L-1}+2$. For the last inequality use the support of slope $\lambda/2$ through $T$. These supports for $G_5$ remain valid at sizes below four since the right sides there are negative.

## 2. Gathering prices

Use $F=F_5$. For a board on at most three pegs let $B_5(q)$ bound the cost of gathering $q$ disks on a specified peg with five pegs available. Set $B_5(0)=0$ and use
$$
 B_5(q)=\min_{u+k=q,\ k\ge1}\big\{B_5(u)+F(u)+2F_4(k)\big\}. \tag{3}
$$
Gather the smallest $u$ on a vacant peg distinct from the target. Gather the $k$ others with four pegs and transfer the small tower.

Here is the four-peg factor two. Split that problem optimally as $F_4(k)=2F_4(a)+F_3(c)$. If a spare peg distinct from the target is empty, gather $a$ there recursively, gather $c$ on three pegs, and transfer $a$. This costs at most $3F_4(a)+F_3(c)\le3F_4(k)/2$. Otherwise the target is empty. Gather $a$ there, gather $c$ on one of the other three pegs, transfer $a$ to a peg just freed, transfer $c$ onto the target with three pegs and finally transfer $a$ to the target. The total is at most $4F_4(a)+2F_3(c)$. The three-peg gathering bound follows by recursion on the largest disk. This proves (3), and $B_5\le2F$ follows from an optimal FS split.

We use a cheaper last split when possible. Suppose at most $u$ of the disks above rank $t$ are off $P$, our intended target. Compute
$$
 B^+(q)=\min_{a+k=q,\ k\ge0}\{B_5(a)+F(a)+3F_4(k)/2\},
$$
and let $k(q)$ be the minimizing size from the merge described below. If $q>t+u$ and $k(q)>u$, one of the largest $k(q)$ is on $P$. Indeed at least $\min(q-t,k(q))$ of them have rank above $t$. So the four-peg board has an empty spare distinct from $P$. Here $B^+(q)$ is valid. Else use (3).

The checker constructs these tables by merging nondecreasing marginal costs. For (3) take the first increment from $2F_4$ before merging with $B_5+F$. This enforces $k\ge1$ and makes the next recursive increment available. A split with $a$ and $k$ disks takes prefixes of the two streams. Taking the cheapest available increments minimizes their sum. The checker verifies monotonicity of $B_5$'s increments and $k(q)$, and that $B_5-F$ and $B^+-F$ are nondecreasing in the finite tables. For (3) this is also an induction on the prefixes, starting with the forced first increment of cost two. For unrestricted large sizes we will use an analytic bound.

## 3. Counting gaps by the number of disks outside

Fix an interval $D\le\delta\le D'$ and a positive parameter $\beta$. Choose $t$ maximal with $B_5(t)\le\beta\lambda$ in a finite table, or maximal with $2F(t)\le\beta\lambda$ in uniform estimates. Write $g_*=G_5(t)$. For the latter choice $g_*\ge\beta\lambda/12$, since $t\ge10$ and $F(t+1)\le3F(t)/2$. The parameters below have $\beta\le4$ for small deficits and $\beta\le D/4$ for larger ones.

Mark the first large move. At each mark choose an occupied small-disk peg outside $P$ whose next large use is latest. If never used again, stop. Otherwise mark that next use and repeat. Such a peg exists at every large move. If all small disks were on $P$, follow the path towards a move of their bottom for $\epsilon=0$, or towards the central cut clearing two pegs for $\epsilon=1$. Either costs at least $A_0$. The virtual tower can wait on the chosen peg until the next mark.

The **index** of a mark is the number $i$ of small disks above rank $t$ outside $P$ there. Every small disk outside $P$ must move by the next mark. Thus the gap after this mark costs at least
$$
 g_i=\min\{g_*,\max(1,G_4(i))\}
$$
small moves. If a counted disk uses $P$, all $t$ smaller disks have moved. Otherwise all $i$ move on four pegs. Even at index zero some small disk outside moves.

Let $a$ be the smaller of the two small-move clock distances from this mark to the ends of the arm, divided by $\lambda$. Delete the $i$ disks and gather the first $t$ on $P$ for $\beta\lambda$. The tower bound in the costlier direction, as in Section 4 of the earlier note, yields
$$
 a\le i/2-\delta+\beta. \tag{4}
$$
In detail, undo the preparation and follow the retained bottom to a move, or for $\epsilon=1$ go to the central cut. The cost is at least $\Theta_5(R-i)-\epsilon\ge A_0-i\lambda/2$. If only $t$ disks remain, the preparation budget already covers the needed lower bound, since $B_5(t)\ge F(t)$ for the finite tables (a tower is an allowed board) and $2F(t)$ suffices otherwise.

Choose a threshold
$$
 K\le B/2+D-2\beta-1. \tag{5}
$$
Then $r>t+2K$ and $\Theta_5(r-2K)>S/2+\beta\lambda+2$. Indeed the support of slope $\lambda/2$ gives
$$
 (F(r-2K)+1)/\lambda\ge B/2+p-K-1/2\ge s+2\beta+1/2.
$$
Also $F(t)\le\beta\lambda$. These inequalities hold with $K=0$ for all the parameters used.

All marks of index at most $K$ lie near the same end, meaning on the same half of the small-move clock. For $\epsilon=1$ the preparation already rules out a mark on the half near the central cut. For $\epsilon=0$ suppose there were one on each half. Delete the union of the two sets of outsiders above rank $t$. At both marks, gathering $t$ completes a tower of at least $r-2K$ disks. Its bottom cannot move towards either nearer end, so must move between the marks. Following it from both marks costs at least $2\Theta_5(r-2K)-2\beta\lambda-1>S$.

For any $i$ count gaps by their starting mark. With at most two exceptional gaps crossing the ends of the permitted time windows, (4) bounds the sum of the lengths of the gaps starting at indices $\le i$, in units of $\lambda$, by
$$
 U_i^{\rm clock}=\max(0,i/2-D+\beta)
 \begin{cases}1&i\le K,\\2&i>K.\end{cases} \tag{6}
$$
Below we also use a bound with two windows at every index. In all cases a gap is an interval on the small-move clock. The possible exception at a window boundary is counted separately.

## 4. Stronger cumulative bounds

For a threshold $i\le K$ with at least one mark of index $\le i$, let $I_i$ run from the first to the last such mark. It has length at most $(i/2-\delta+\beta)\lambda$. Let $q$ be the largest small rank using $P$ during $I_i$, or $t$ if no rank above $t$ does so. Equivalently take the maximum with $t$. The set of ranks above $q$ outside $P$ is fixed as a set throughout $I_i$. Call its size $y_i$. The sets decrease by inclusion as $i$ increases. In particular $y_i$ never exceeds the smallest mark index $i_0$ in the arm. If $y_i>0$, these disks can be followed on the four available pegs.

No rank at least $r-K$ touches $P$ inside $I_i$. Otherwise, at one of the bounding marks gather $t$ and keep the smaller disks initially on $P$ above $t$. Their clearance at the move in question costs at least $\Theta_5(r-2K)-1-\beta\lambda>S/2$. At the mark closer to the long part of the arm, even after deleting at most $K$ outsiders above $t$, a retained bottom above $q$ on $P$ cannot move toward the short end. For this last assertion one may first delete all outsiders above $t$ and use the cheap preparation of $t$. Hence when proceeding toward the long part one can charge the larger tower prepared below. There is a disk on $P$ above $q$ since $q<r-K$.

Here are the three uses of the same bound. Move along the small clock from the common short end, reversing the arm for this argument if necessary. Gap indices for counting always refer to the original marking direction.

* For ordinary gaps of index $\le i$, take $a=i_0$, or $a=y_k$ for some $i_0\le k\le i$. Keep the lengths of these gaps, omitting the gap crossing out of $I_i$ and the one bracketing the move of $q$ specified below. Denote their sum by $N$.
* For tracking on $I_i$, take $a=y_i$ and let $N$ count just the moves of these $a$ disks in $I_i$.
* For tracking on $I_k$ with $k<i$, take $a=y_k$. Count in $N$ their moves inside $I_k$ and also the lengths of gaps of indices $k+1,\ldots,i$ **outside** $I_k$, with the same exceptions as in the first case. In particular no gap inside the tracking interval is charged in full.

In the first two cases put $u=i-a$. In the third put $u=i$. In all cases $y_i\le a\le i_0$. Delete all $y_i$ persistent disks and another $a-y_i$ of the first $q$ above rank $t$. For ordinary counting choose the latter among those outside $P$ at the mark closer to the long part, where there are at least $i_0-y_i$ such disks. For the third case delete precisely the set tracked on $I_k$. Its members which are not persistent on $I_i$ have rank at most $q$. Put $w=q-(a-y_i)$. Among the retained $w$ disks at most $u$ above $t$ are off $P$ at the mark closer to the long part.

If $q>t$, bracket a move of $q$ at $P$ by consecutive marks of index at most $i$. At each mark gather $t$ on $P$ and project the remaining smaller disks on $P$, omitting deleted ones. At least $(w-u-1)_+$ smaller disks can be used on each side. Indeed, there are $q-1$ smaller disks, at most $i-y_i$ missing above $t$ at either mark. In the first case the disks deleted from the first $q$ **need not be omitted from this bracketing estimate**. Their moves in the bracket are disjoint from the counted gaps. For tracking omit up to $a-y_i$ more in the third case. The move of $q$ itself is not charged. The two clearances cost at least
$$
 B'=F((w-u)_+)-1-2\beta\lambda.
$$
This also holds trivially if $q=t$. There is at most one gap of counted index whose interior overlaps the bracket: no such mark lies strictly inside it. The two projected clearances need not involve the same subset.

At the mark closer to the long part, prepare the $w$ disks on $P$ at cost $B_{\rm end}(w)$ by Section 2. This completes the retained tower. Following the remaining long part gives at least $A_0-a\lambda/2-B_{\rm end}(w)$ moves, using the bottom for $\epsilon=0$ or the central cut for $\epsilon=1$. Thus
$$
 N+B'\le(i/2-\delta+\beta)\lambda,\qquad
 N/\lambda+\delta\le a/2+(B_{\rm end}(w)-B')/\lambda. \tag{7}
$$

Let $E(u,v)$ bound
$$
 \frac{B_{\rm end}(w)-F((w-u)_+)+1}{\lambda}
 \quad\text{for all } w\text{ with }\quad
 F((w-u)_+)\le (v/2+3\beta)\lambda+1.
$$
If $N/\lambda+\delta\ge a/2$, the first inequality in (7) permits $v=i-a$. Otherwise the following estimate is automatic. In all three cases
$$
 N/\lambda+\delta\le U_i(a,u)
 :=a/2+\min\{(i-a)/2+\beta,\ 2\beta+E(u,i-a)\}. \tag{8}
$$
This use of the first inequality in (7) matters: a large counted cost leaves less time for the bracket.

**Computing $E$.** At a fixed level let $v_0$ be the largest integer with $F(v_0)\le(v/2+3\beta)\lambda+1$. The unrestricted maximum occurs at $w=v_0+u$ by monotonicity of $B_5-F$ and convexity of $F$. When using $B^+$, also test the last size for which the cheaper formula is not available, using (3) there. The checker uses the larger of these two bounds, with twice the costs kept for half-integers.

For the uniform test $L\ge28$ we only need $u=v\le145$. Check $28\le L<128$ directly. For $L\ge128$ the maximum size $w=v_0+u$ has level $j\ge100$, since already $3\beta\,2^{126}\ge F(T_{100}+1)$. Using an optimal FS split with $k=U_j+\min(w-T_j,j+1)$ in (3), the smaller group has size at most $T_j$. Iteration gives
$$
 B_5(w)-F(w)\le\sum_{b=0}^j F_4(U_{b+1})\le4j\,2^j\qquad (j\ge100).
$$
Moreover $F(w)-F(v_0)\le u2^j$ and $F(w)+1\ge(1+\binom j2)2^j$. Consequently use
$$
 E(u,u)\le
 \frac{u+400}{1+\binom{100}2-u}
 \left(u/2+3\beta+2/2^{126}\right)+1/2^{126}
$$
on this tail, since the prefactor $(u+4j)/(1+\binom j2-u)$ decreases for $j\ge100$.

## 5. Turning cumulative bounds into insertions

Let $c_i=1/g_i-1/g_{i+1}$, with $g_i$ as in Section 3. A gap of index $i$ and length $l$ contributes one to the count. Charge $l/g_*$ and $l c_v$ for each $v\ge i$. This suffices because $l/g_i\ge1$. To handle the exceptional gaps for each threshold independently, use **only $g_i$ units of the length of each gap** in this argument. Each exception at threshold $v$ then costs at most $g_v c_v$. Their sum for at most two per threshold is at most $2\log(g_*/g_h)$ if all indices are at least $h$, using $1-x\le-\log x$. Here the logarithm is natural. This avoids paying a whole placement for every crossed threshold.

In the checker every count is divided by $\lambda$. The base term is at most
$$
 \big((L^2+4)/2-D\big)/g_*.
$$
Add the exception allowance and endpoint costs divided by $\lambda$. For small deficits we allow $(2L+20)/\lambda$ in the finite tests, since $g_*\le 2^L$. This includes the last mark, the initial placement, an extra transfer to ensure all virtual disks move and two joins of at most $2F_4(j)$ each. At the joins the tracked board is on at most two pegs since a large move is occurring. Section 2 justifies the factor two. If the tracking interval is used, the ordinary tower is needed only outside it. At its first mark switch to the tracked board. After the last marked event rejoin the ordinary tower at the selected peg for that event. The boundary transfers fit the same allowance.

For thresholds above $K$, use (6). For $i\le K$ use the following rules.

1. If no mark has index $\le K$, no further terms are needed. Otherwise let $i_0\le K$ be the smallest index. The ordinary schedule adds
$$
 \sum_{i=i_0}^{K} c_i\big(U_i(i_0,i-i_0)-D\big)_+.
$$
Choosing $i_0$ here uses the first case of (8). One can also use (6) alone. For any $k\ge i_0$ and $y=y_k$, an alternative ordinary bound replaces $i_0$ by $y$ in the summand for $i\ge k$. If $U_k(y,k-y)<D$, this possibility is excluded even with $N=0$.

2. With $y>0$ choose $j\le y$ of the persistent disks with the fewest moves in $I_k$. Copy their actual four-peg moves there. Their order is preserved, and they are smaller than every active large disk. If the full set moves $N$ times, the copies cost at most $jN/y$. For ordinary placements outside $I_k$ start the sum at $k+1$ and use $U_i(y,i-y)$. If the resulting normalized count including the base and overhead is $M$, we need only check
$$
 D'+F_4(j)M+\frac jy\big(y/2+2\beta+E(k-y,k-y)-D'\big)\le j.
$$
This uses (8) for $N$ inside $I_k$. Substitution of $D'$ is valid because $1-j/y\ge0$.

3. For the joint charge use $U_i(y,i)$ for $i>k$ through $K$. The third case of (8) includes $N$ as well as exterior gaps, so subtract $N/\lambda$ times $1/g_{k+1}-1/g_{K+1}$ from the normalized count. With this new sum before subtraction denoted by $M'$, the test is
$$
 D'+F_4(j)M'+
 \max\left(0,\frac jy-F_4(j)(1/g_{k+1}-1/g_{K+1})\right)
 \max(0,y/2+2\beta+E(k-y,k-y)-D')\le j.
$$
Indeed the coefficient of $N/\lambda$ after truncation lies in $[0,1]$. Only gaps whose starting index is above $k$ can remain outside the tracked interval, apart from the boundary placements already allowed. In (8), if the right side is below $\delta$, that case is impossible.

The ordinary test is $D'+F_4(j)M\le j$. The checker must find a schedule for every possible minimum $i_0$. If it chooses a threshold $k$, it must cover **every** $0\le y\le i_0$ for that same $k$. It may use a different schedule for each $y$.

## 6. Finite tests and analytic tails

**For $0<\delta\le40$.** At levels 21 through 27 use (5) rounded down, with the exact capped $g_i$. At all $L\ge28$ use $K=145$. The uniform version uses $G_4(i)$ in the differences $c_i$ without capping, with $G_4(0)$ replaced by one. This can only increase the differences. For $i>K$ the contribution of (6) is then bounded by
$$
 (K+1-2D+2\beta)/G_4(K+1)+\sum_{i\ge K+2}1/G_4(i).
$$
The uniform base and overhead are bounded by
$$
 \frac{12((L^2+4)/2-D)}{\beta\lambda}+\frac{4L+25}{\lambda}.
$$
Both decrease from level 28. The uniform test uses the first two schedules of Section 5 only. The finite checks subdivide the deficit range into closed intervals, with the step sizes and the candidate $\beta$ listed in the script. Trying alternative values is valid because $t$ and the marks used for the estimates can be chosen anew for each interval.

**For $40\le\delta<2500$.** Use half-unit intervals $[D,D+1/2]$ with $D$ a multiple of $1/2$. Equation (4) forces every index to be at least $h=\lceil2(D-\beta)\rceil$. Only the ordinary schedule is needed.

At levels 21 through 43, compute (6) with (5) and the exact capped differences. Include the base term and allow $5+2\lceil\log_2\max(1,g_*/G_4(h))\rceil$ extra placements, divided by $\lambda$. Another bound for the same normalized count is $3/\lambda+((L^2+4)/2-D)/g_h$. Use the smaller one. Try the slopes $0\le b\le5$ in (1). Only intervals intersecting (2) are required.

At levels at least 44 use both ends in (6) at every index. The normalized count is at most
$$
 \sum_{i\ge h}1/G_4(i)+
 \frac{12((L^2+4)/2-D)}{\beta\lambda}+\frac{4L+25}{\lambda}.
$$
Indeed $2(i/2-D+\beta)\le i-h+1$ for $i\ge h$. Also $g_*\le\beta\lambda$ and $\beta\le D/4\le(L^2+4)/16$, so the overhead covers the logarithmic term. Use just $b=0$. By (2) one may evaluate this upper bound at $l=\max(44,\lfloor\sqrt{4D-4}\rfloor)$, because $((l^2+4)/2-D)>l+1$ and both terms involving $l$ decrease thereafter.

**For $\delta\ge2500$.** In the last bound use $D=\delta$, $\beta=\delta/16$ and $j=\lceil9\delta/8\rceil$. If $U_a\le w<U_{a+1}$ with $a\ge3$, the sum starting at $w$ is at most $16\cdot2^{-a}\le64\cdot2^{-\sqrt{2w}}$ by triangular levels. The two terms involving $L$ sum to at most $L^2/\lambda$ since $L\ge100$. With $x=\sqrt\delta\ge50$, $L\ge1.99x$ and $F_4(j)\le4j2^{\sqrt{2j}}\le5\delta 2^{1.51x}$, we obtain
$$
 C/(\delta\lambda)\le320\cdot2^{-0.42x}+20L^2 2^{1.51x-L}<1/8.
$$
For the last inequality substitute $L=1.99x$ in the decreasing factor $L^2 2^{-L}$ and then $x=50$. This proves (1) with $b=0$.

**Reproduction.** Run `python checks/verify-grosu-levels.py` from the repository root with assertions enabled. It uses integer upper rounding in units of $2^{-160}$. The reciprocal tail starting at $U_{220}$ is bounded by $16/2^{220}$. For all lower indices the checker adds the rounded-up terms. The trial value of $j$ in a tower schedule only has to pass the inequality, so optimality of its selection is unnecessary.

The run checks 2,588 small-deficit intervals and 15,414 large-deficit intervals, counting levels and the uniform cases separately. Together with the analytic tail this excludes a first failure at every $L\ge21$. Since $T_L<n\le T_{L+1}$, this leaves $n\le1771$.
