# A numerical upper bound on the first six-peg failure

[日本語の概要](../six-peg-cutoff.md) · [Integer checker](../../checks/verify-six-peg-cutoff.py) · [Fixed-peg argument](general-peg-essential.md)

**Historical note.** This was an earlier conditional reduction. The [Lean proof for all sizes](replay-switch.md) supersedes the cutoff.

**Manuscript claim.** If the six-peg Frame–Stewart conjecture fails, its least counterexample has at most **186,229,582 disks**. Together with the [computer-assisted proof through 72 disks](six-through-72.md), this leaves the interval $73\le n\le186\,229\,582$. This reduction does not settle that interval. The argument below does not use this lower endpoint.

The input from five pegs is unconditional within the project. [Five-peg Lean theorems](../../lean/HanoiReplayFiveExact.lean) give the tower distance $H_5=F_5$ and the minimum cost $\Gamma_5$ of moving every disk with free endpoints. We use
$$
 \Gamma_5(y)=(F_5(y)+9)/4\quad(y\ge4),\qquad
 \Gamma_4(y)=(F_4(y)+7)/4\quad(y\ge3).
$$
Below these ranges the cost is $y$. See also the [four-peg proof](../../lean/HanoiReplayFourExact.lean). All projections preserve the relative size order. The numerical reduction combines a path argument, finite scalar inequalities and estimates for an infinite tail. The full reduction has not been verified in Lean. [HanoiSixCutoff](../../lean/HanoiSixCutoff.lean) proves the seed in §3, the two-extra-disk lemma in §4 and the numerical implication in §1. In particular, **disk_cap** takes the bound $r\le S_{256}$ and the strict price comparison against all split plans as hypotheses. The proof of that size bound in §§2–8 remains a manuscript argument.

Run from the repository root using Python 3.10 or later with assertions enabled.

~~~sh
python checks/verify-six-peg-cutoff.py
lake build HanoiSixCutoff
lake env lean checks/CheckSixCutoff.lean
~~~

The checker uses integers and rational numbers for the inequalities, with upward rounding for reciprocal sums. It does not search the Hanoi graph. Sections 1–5 give the implications tested by the program. Sections 6–8 specify the numerical choices and prove the estimates used beyond the finite tables.

## 1. From a first failure to the level of one bottom

Put
$$
 U_v=\binom{v+1}2,\qquad T_v=\binom{v+2}3,\qquad S_v=\binom{v+3}4 .
$$
The FS costs $F_4,F_5,F_6$ have increments $2^v$ on the cells starting at $U_v,T_v,S_v$, respectively, up to the next knot. Write
$$
 D_v=F_4(U_v)=2^v(v-1)+1,\quad
 C_v=F_5(T_v)=2^v(1+\tbinom v2)-1,\quad
 B_v=F_6(S_v)=2^v((v^3+5v)/6-1)+1 .
$$
These follow by summing the increments. For the minimum of $2F_p(u)+F_{p-1}(k)$ over $u+k=n$, merge the two sorted lists of marginal costs. The first increment comes from the second list, ensuring $k>0$ for $n>0$. Pascal's identity gives the stated multiplicities, starting with $F_3(n)=2^n-1$.

An evacuation of $m$ disks starts with one tower and ends with its source and a prescribed second peg empty. Its minimum $e_p(m)$ satisfies $2e_p(m)+1=H_p(m+1)$. Use the moves before the first and after the last move of the largest disk for one direction, and reverse the evacuation with the two pegs exchanged for the other. Thus the FS evacuation target is
$$
 E=(F_6(n)-1)/2=\min_{u+v=n-1}(F_6(u)+e_5(v)).
$$

Fix a least failure $n$ and a shortest evacuation of $n-1$ disks, of length less than $E$. A largest visitor to any allowed destination stays there after first arriving. Otherwise delete its subsequent moves, since smaller disks can use that peg over it and larger disks never visit. Thus all four destinations are used, as omitting an unused destination gives a five-peg evacuation costing at least $E$. See [evacuation lemmas](../../lean/HanoiEvacuation.lean).

Let $b$ be the smallest of the four final bottoms, $P$ its final peg, $r$ the number of disks through $b$ inclusive and $k=n-1-r>0$. Write $\ell,N$ for the small and large move counts. The $k$ larger disks avoid $P$, so $N\ge e_5(k)$. With $R=F_6(r)$ we get
$$
 d=R-\ell>0,\qquad
 \ell\ge (R+1)/2+\Gamma_6(r-1),\qquad
 R+F_5(n-r)<F_6(n).                                      \tag{1}
$$
Indeed the first departure of $b$ costs $e_6(r-1)+1$ including that move. At departure every larger disk is still on the source. Every smaller disk must move again, since its final bottom is either larger and still to come, or $b$ itself, whose eventual landing requires a clear peg. Minimality gives $H_6(r)=R$.

It remains to exclude $r>S_{256}$. To see why, for $r\le S_{256}$ and $n\ge S_{257}$ the left side of the last inequality in (1) is minimized at $r=S_{256}$ by comparing marginal costs. For $n\ge S_{257}$ the gap
$$
 F_6(n)-B_{256}-F_5(n-S_{256})
$$
is nonincreasing. At $n\ge S_v$, $v\ge257$, we have $n-S_{256}\ge T_v$. At $n=186\,229\,582$ the gap is $27\cdot2^{256}+1$, and one disk later it is $1-35\cdot2^{256}$. This proves the claimed cutoff once the following exclusion is established. The Lean proof uses an equivalent comparison. For every $n\ge186\,229\,583$ use the split $u=S_{256}+185\,998$, $n-u\ge T_{257}$. Convexity bounds $F_5(n-r)-F_5(n-u)$ below by $F_5(T_{257}+u-r)-F_5(T_{257})$. Use the supporting lines of $F_5$ at $T_{262}$ and of $F_6$ at $S_{256}$ to contradict (1).

Suppose $r>S_{256}$. Choose $S_L<r\le S_{L+1}$, so $L\ge256$. Write
$$
 a=2^L,\quad W=T_L,\quad s=r-S_L,\quad R=B_L+as,\quad
 A(j)=R-F_6(r-j).
$$
The increasing concave function $A$ has increments at most $a$, and for $0\le j\le W$ we have $A(j)=a(j+\min(j,s))/2$. Let $z$ be least with $A(z)\ge d$, so $\ell<F_6(r-z+1)$. If we can evacuate $k+j$ disks on five pegs at cost at most $N+f$ with
$$
 d+f\le A(j),                                               \tag{2}
$$
then $\ell+N\ge F_6(r-j)+e_5(k+j)\ge E$, a contradiction. For $z<j\le W$ it suffices to pay at most $(j-z)a/2$.

## 2. Gathering bounds

Use $G(m)$ for a six-peg upper bound on gathering $m$ disks onto a given peg when at least two pegs are empty. Use $G^*(m)$ when in addition at most three pegs other than the target are occupied. All the bounds in this section are constructive and are zero at $m=0$.

Without restrictions one can gather $m$ disks on $p$ pegs for at most $\sum_{i<m}(1+F_p(i))$. If the largest disk is off target, gather the smaller disks on a third peg, move the largest, and transfer the smaller tower. If it is on target, recurse. Denote this sum for four pegs by $C(m)$.

For five pegs with one empty peg use $V$. If an empty peg distinct from the target is available use $V^*$. In each line below the minimum is over $u+k=m$, $k\ge1$.
$$
\begin{aligned}
 V(m)&=\min (V(u)+2F_5(u)+C(k)+F_4(k)),\\
 V^*(m)&=\min (V(u)+F_5(u)+C(k)),\\
 G(m)&=\min (G(u)+F_6(u)+V(k)),\\
 G^*(m)&=\min (G(u)+F_6(u)+V^*(k)).
\end{aligned}                                                \tag{3}
$$
First gather the smallest $u$ onto an empty peg $Q$. If $Q$ differs from the target, gather the other disks on target avoiding $Q$, then transfer the small tower. On five pegs when $Q$ is the target, gather $k$ on a spare peg, transfer $u$ to a third peg, move $k$ to target on four pegs, then replace $u$. On six pegs choose $Q$ different from target. The remaining five pegs have an empty peg, and in the starred case have one distinct from target.

All four functions are discretely convex. Given a prefix through $m-1$ of the left summand, convolve with the right summand restricted to positive arguments. From total size one onward the successive differences are the sorted merge of the left differences and the right differences after its first one. This proves convexity by induction on prefix length, as the first difference from zero is at most either next difference ($V(1)=2$, $V^*(1)=1$, $G(1)=2$, $G^*(1)=1$). For $G^*$ the left summand uses $G$. Hence chords between known upper bounds at knots are valid.

The function **preparations** computes bounds as follows. Given $V(T_{v-1})\le M$, put $k=U_j\le U_v$, $f=C_v-2^{v-1}k$. By (3) and the chord for $V(T_v-k)$, a valid increment from $M$ to a bound at $T_v$ is
$$
 \Delta=\left\lceil U_v(2f+C(k)+D_j)/k\right\rceil .
$$
Indeed the unknown endpoint occurs on the right with coefficient $1-k/U_v$. Minimize this increment over the tested $j$. Now $V^*(T_v)$ is bounded by the minimum of $M+\Delta-\lfloor k\Delta/U_v\rfloor+f+C(k)$. Use $u=S_{v-1}$, $k=T_v$ in the six-peg lines. Since $B_v=2B_{v-1}+C_v$, subtracting $B_v$ gives the two arrays of excess costs. Each starred bound uses the preceding **unstarred** excess. Between knots use their chords, since $F_6$ is affine there. The checker verifies that both arrays of upper bounds on the excess are nonnegative and nondecreasing. As a separate test, **check_small_gathering** evaluates (3) directly through $S_8=330$ and checks the chords at every integer in that range.

## 3. A lower bound for essential paths at the six-peg knots

For $1\le v$ with $S_v<n$ write $\gamma_v$ for a certified lower bound on $\Gamma_6(S_v)$. The [essential splitting lemma](../../lean/HanoiGrosu.lean) gives, for $v\ge2$,
$$
 \gamma_v\ \ge\ 2\min(\gamma_{v-1},\Gamma_5(T_v))
$$
as an available bound since $S_v=S_{v-1}+T_v$. There is always the disk count, hence also the seed $2^{v-1}$ for $v\ge1$.

Here is the other test used in **essential_table**. For a path costing at most $D$ on $m=S_v$ disks let $t=S_i$ be the number of tiniest disks, and take the largest $h$ disks separately. End a block each time all $t$ tiniest have moved since the block began. Set aside its final tiny move. At most $1+\lfloor D/\gamma_i\rfloor$ remaining intervals contain all the large moves. In each, a tiny disk sits still on some peg $Q$.

At the first large move in such an interval, let $y$ be the middle disks outside $Q$, counted by number. If $y<Y$, discard them and the $h$ large disks. For $w=m-h-Y+1>t$, at least $w$ disks remain. All retained middle disks are on $Q$. The tiny disks avoid both endpoints of the large move and can be gathered onto $Q$ at cost $G(t)$. Undo this preparation and follow the path in a direction in which the retained bottom departs. Such a direction exists by essentiality. Through that departure the cost is at least $(F_6(w)+1)/2$ by minimality, so
$$
 D+G(t)\ge (F_6(w)+1)/2.                                  \tag{4}
$$
If $y\ge Y$ and $\Gamma_5(Y)>D$, one of these outside disks must stay fixed. Indeed they cannot touch $Q$ throughout this interval and otherwise project to an essential five-peg path. The large moves thus avoid two fixed pegs. If $\Gamma_4(Q')>D$, at most $Q'-1$ distinct large disks move per interval.

Consequently, if (4) fails, the two strict essential inequalities hold and $h>(1+\lfloor D/\gamma_i\rfloor)(Q'-1)$, then $\gamma_v\ge D+1$. The first pass in the checker also uses the weaker lower bound $\lfloor h/Q'\rfloor\gamma_i$ in this alternative, since at least $\lfloor h/Q'\rfloor+1$ intervals are needed. It uses $m-h-Y$ instead of $w$ for that pass. Computing the whole table requires only earlier entries. At a given failure only the prefix through $L$ is invoked.

## 4. Parking a virtual tower

Use the first large move as the first mark. At a mark, among the pegs outside $P$ occupied by small disks, select the one whose next use by a large move comes last. Count a final test of the two required empty pegs as a use, and absence of a next use as infinity. Mark the next use of the selected peg, then repeat. Stop at infinity or after the final test. All cuts are immediately before the marked move or at the terminal test. The small disks avoid both tested pegs. They are never all on $P$, since $\ell<R$.

On the five pegs excluding $P$ park a virtual tower of $j$ disks smaller than the $k$ real large ones, initially moving it from the source to the first chosen peg. Each placement costs at most $F_5(j)$. The rule gives a legal evacuation at cost at most $N+M F_5(j)$ for $M$ marks. Between consecutive marks all small disks outside $P$ at the first mark must move. Every peg then occupied by them is tested by the next mark, possibly at that mark itself.

Fix $t=S_i<r$, and an upper bound $B$ on $G(t)$. At a mark write $I$ for the cumulative small moves, and $y$ for the number outside $P$ among the small disks except the tiniest $t$. For an interval to the next mark there are two alternatives.

* If one of those $y$ enters $P$, all $t$ tiniest move, costing at least $\gamma_i$. The ones on $P$ must clear it.
* Otherwise these $y$ move on five pegs, costing at least $\Gamma_5(y)$. For $y>0$ they actually cost at least
  $$
    \chi(y)=\Gamma_5(y+2)-2\ge\Gamma_5(y).
  $$
  The pair clear at the first mark differs from the pair clear at the next, since the selected peg belongs only to the latter. Add two larger disks. First move the largest across the first pair. Start the other on a peg of the last pair outside the first, and move it across the last pair at the end. This gives an essential path with just two extra moves. The last inequality follows from the five-peg increments and the values through five disks. Both lower bounds are nondecreasing.

Deleting those $y$ and preparing the tiniest $t$ onto $P$ completes the retained tower. If $b$ has not landed on $P$, it is deleted. We have $I+B\ge F_6(r-y)$. Undoing the preparation and proceeding to its landing costs at least $e_6(r-y)$ since the retained disks must clear both endpoints. Here $r-y+1\le r<n$. If $b$ has landed, charge its first departure, then reverse from the prepared tower to just after its landing, when every retained disk above it avoids the two endpoints. This second charge is at least $e_6(r-y-1)-B$ on a disjoint interval. Thus
$$
 \begin{array}{ll}
 3F_6(r-y)\le2\ell+4B+1 & \text{before landing},\\
 2(I+B)\ge R+F_6(r-y),\quad A(y)\ge2(R-I-B)& \text{after landing}.
 \end{array}                                                \tag{5}
$$

Before landing, $\ell<R$ gives $y\ge (B_L-4B-1)/(3a)$. Alternatively $F_6(r-z+1)>\ell\ge R/2$ gives
$$
 y\ge z-1+\left\lfloor(B_L-8B-2)/(6a)\right\rfloor .          \tag{6}
$$
Indeed the gap from $F_6(r-z+1)$ to $F_6(r-y)$ is at least $(F_6(r-z+1)-4B-1)/3$. In all uses the numerator in (6) is positive. We can replace $6a$ by $3a$ if we use the following distinction. For $r-z+1\ge S_L$ the cost at this argument is at least $B_L$. Otherwise each increment up to it is at most $a/2$.

After landing, suppose $B<a/2$, $z\ge3$ and consider the second alternative. For each small move let $v'=R-I'$ just before that move, so $v'\ge d$. Let $Y(v')$ be least with $A(Y(v'))\ge2(v'-B)$. By (5) it is at most $y$. For $z\le W$ we have $v'\ge d>A(z-1)\ge A(z-2)+a/2$, so concavity gives $Y(v')\ge 2z-3$. Charge $1/\chi(Y(v'))$ per move. The sum over an interval is at least one. The integers $v'$ are all distinct. Those assigned to a given $Y$ have $2(v'-B)$ in a half-open interval of length at most $a$, hence occur at most $a/2$ times. This bounds the number of these intervals by
$$
 \frac a2\,\mathcal T(2z-3),\qquad
 \mathcal T(X)=\sum_{y\ge X}\frac1{\chi(y)} .                  \tag{7}
$$
More generally, on moves with $v'\ge B+aX/2$ we have $Y(v')\ge X$ for any $X\ge1$. When $s\le s_+<X$, use $v'\ge B+a(X+s_+)/4$ and replace the prefactor by $a/4$. Indeed $A(y)\le a(y+s_+)/2$ and all increments from index $X$ onward are at most $a/2$.

## 5. The final window and tracking

Here $0\le l\le d\le h$ are actual move counts. Fix $1\le J\le W$, $X\ge1$, $K=3S_w$ and a window $V_0\ge l$ as in the last paragraph of §4. Designate a mark if $b$ has landed, $R-I\le V_0$, and at most $K$ small disks in total are outside $P$. In the following budget $m$ we allow twelve spare placements. They cover the last mark, a single crossing of the window, two boundary cuts and the two extra marks used in the zero case below. Use
$$
 m=12+\left\lfloor B_{L+1}/\gamma_i\right\rfloor+
 \left\lfloor B_{L+1}/\Gamma_5(p_0)\right\rfloor+
 \left\lfloor c_0\,\mathcal T(X)\right\rfloor+
 \left\lfloor (V_0-l)/((B_w-1)/2)\right\rfloor ,             \tag{8}
$$
where $p_0=\lfloor(B_L-4B-1)/(3a)\rfloor>0$ and $c_0=a/2$ or $a/4$ as above. Larger real upper bounds are also valid.

The first two quotients cover intervals with an entry into $P$ and pre-landing intervals without one. For the third, omit the one interval that crosses into the window, and use (7) outside. For the last, a mark inside the window with more than $K$ outside disks has a pile of at least $S_w$ on one of at most three exterior pegs. Its next test requires the pile to clear two pegs. Minimality gives a price of at least $e_6(S_w)=(B_w-1)/2$. All such intervals fit in $V_0-d$ moves. Thus (8) covers all nondesignated marks with the stated slack.

Let $\tau_0,\tau_1$ be the first and last designated cuts, if they exist. Between them let $x$ be the greatest small rank using $P$ (ranks start at zero), or $-1$ if none. The set $Y$ of disks of rank greater than $x$ among the small disks outside $P$ at $\tau_0$ stays off $P$. Put $y=|Y|$ and let $M_Y$ count their moves in the middle.

For $x\ge0$ bracket a use of $P$ by $x$ between consecutive designated cuts. At either cut at least $b'=\max(0,x-K)$ smaller disks are on $P$. Project from each cut toward that move, using each side's own selection of $b'$ disks. Clearing its two endpoints costs at least $2e_6(b')=F_6(b'+1)-1$ in total, within $V_0-l$. This charge misses $Y$. At $\tau_0$ delete $Y$ and gather ranks through $x$ onto $P$ at cost at most $G^*(x+1)$. The higher retained ranks are already there. For $x=-1$ both charges are zero. Let $\epsilon\ge0$ cover the excess of preparation over the two clearings. The second argument of (5) at $\tau_0$ now gives
$$
 M_Y\le A(y)/2-d+\epsilon .                                  \tag{9}
$$
When $y=0$, $x=-1$ is impossible. For $x\ge0$ the number $u$ of small moves after $\tau_0$ outside the bracketing interval satisfies $u+d\le\epsilon$ by those same disjoint charges.

For the finite levels **excursion** uses $q_*=K+F_6^{-1}(V_0-l+1)$, where the inverse returns the largest admissible integer. Then $q=x+1\le q_*$ and $q-(b'+1)\le K$. Use the interpolated starred excess from §2 at $q_*$, rounded up, plus $F_6(q_*)-F_6(q_*-K)+1$. This works by monotonicity of that excess bound and convexity of $F_6$, including $q\le K$.

Let $s_-\le s$, $g(j)=a(j+\min(j,s_-))/4\le A(j)/2$, and $f(j)=(m+4j)F_5(j)$. The following tests suffice:
$$
\begin{aligned}
 \max(h,\epsilon)+f(J)&\le g(J),\\
 \epsilon+f(1)&\le a &&\text{if }l\le\epsilon,\\
 \epsilon+f(j)&\le\max(g(j),l-\epsilon) &&(1\le j\le J).
\end{aligned}                                                \tag{10}
$$
If no mark is designated, park $J$ throughout and use the first test. For $y>0$, take $j=\min(y,J)$ and track the $j$ disks in $Y$ with fewest middle moves. Their projected path together with the real large disks uses only five pegs. Park normally outside the middle. At the two cuts, join the virtual tower to the required positions and back by unrestricted gathering and reversal. Each join costs at most $j(1+F_5(j))$. At the last cut resume with the scheduled peg there. Thus the additional cost over $N$ is at most $f(j)+jM_Y/y$.

For $j=y$, (9) gives $A(j)/2\ge l-\epsilon$. The last test therefore pays (2). For $j=J<y$, concavity gives $jA(y)/y\le A(j)$ and $d+(j/y)(\epsilon-d)\le\max(h,\epsilon)$, so the first test pays (2). For $y=0$ at most $u+2$ designated marks occur. Each consecutive designated pair except the bracketing pair needs a small move to free the earlier marked peg. Use one virtual disk throughout. The second test gives $d+u+f(1)\le a=A(1)$.

The left side of the last test is convex in $j$ by nonnegative increasing increments of $F_5$. The right side is piecewise affine. It suffices to test the endpoints, $s_-$, and neighboring integers at the two possible crossings with $l-\epsilon$. These are the tests in **late** and, in units of $a$, **endgame**.

## 6. Finite scalar certificate for $256\le L<4096$

First, by the five-peg formula and the decreasing ratio in the middle expression,
$$
 \mathcal T(T_v)\le
 8\frac{(v+1)(v+2)}{v^2-v+2}\,2^{-v}\le16\cdot2^{-v}
 \quad(v\ge5).                                               \tag{11}
$$
Indeed there are $U_{v+1}$ terms in the cell and one sums a geometric series over the cells. The function **reciprocals** starts at $T_{86}$ with this upper bound and works down, adding each reciprocal rounded up to a multiple of $2^{-180}$.

**Large $z$.** By (1), $d\le(R-1)/2-\gamma_L$. Take
$$
 \sigma=\max\left(
 \left\lceil(B_L-1-2\gamma_L)/a\right\rceil,
 \left\lceil(B_{L+1}-1-2\gamma_L)/(2a)\right\rceil
 \right).
$$
The checker verifies $0<\sigma<W$. If $s\le\sigma$ use the first term, otherwise the second, to get $A(\sigma)\ge d$. Hence $z\le\sigma$.

Put $c=\lfloor W/15\rfloor$. For $c<z\le\sigma$, **intermediate** partitions this range into inclusive bands $[x,h]$. Take $i<L$ with $16B\le xa$, using $B=B_i+$ the unstarred excess. At a pre-landing mark use the strengthened (6). After landing put $b_0=\lceil 2B/a\rceil$. Then $d-B>A(z-1-b_0)$ since each backward increment here is at least $a/2$. Concavity and (5) give $y\ge 2(z-1-b_0)+1$. If twice the argument exceeds $r$, the same conclusion of impossibility follows from $A(r)\le 2A(z-1-b_0)$. Thus use
$$
 p=\min\left(x-1+\lfloor(B_L-8B-2)/(3a)\rfloor,\ 2(x-1-b_0)+1\right).
$$
The checker takes $j=\min(W,h+U_L)$ and verifies
$$
 (12+\lfloor B_{L+1}/\gamma_i\rfloor+\lfloor B_{L+1}/\Gamma_5(p)\rfloor) F_5(j)
 \le (j-h)a/2 .
$$
This pays for all marks by §4.

**Intermediate $z$.** For $z\le c$ use **common** to choose $i$ with $B\le a/64$. The constant 12 and the first two quotients in (8), multiplied by $F_5(c+1)$, cost at most $a/8$. The checker also adds a redundant pre-landing allowance using (6). Assume $d>1024a$, so $z\ge1025$. Choose $u$ by $T_u\le2z-3<T_{u+1}$, hence $u\ge22$. We use
$$
 F_5(j)\mathcal T(2z-3)\le 3(j-z)/4,\qquad z<j\le c+1 .      \tag{12}
$$
Together with (7) this gives a cost at most $a/8+3a(j-z)/8\le a(j-z)/2$.

For $22\le u<35$, **short_bands** verifies (12) using the reciprocal sum at the smallest possible $z$ and the gain at the largest. For $35\le u<120$, **analytic_tail** chooses $j=T_{\lceil5u/6\rceil+1}$ and verifies the stronger factor $1/2$ using (11). All these choices are at most $T_{101}<c$. For $u\ge120$ take $j=z+1$. Then $j\le (T_{u+1}+4)/2\le T_{\lfloor .81u\rfloor+1}$ by the cubic formula (use $T_{u+1}\le(u+2)^3/6$). Hence $F_5(j)\le u^2 2^{.81u}$ and (11) gives a product at most $16u^2 2^{-.19u}\le1/4$. The checker verifies the initial comparison and the decreasing ratio after raising to the hundredth power.

**Final window.** For $d\le1024a$ use (8)–(10) directly with the same choice from **common**. Each row of **final_checks** specifies the upper endpoint, $J,X,w$, with the preceding endpoint as lower bound, starting from zero. Through $4a$, the EDGE rows use $1\le s\le7$ and the BODY rows $s\ge8$, in units of $a/256$. EDGE uses the narrower window. The REST rows continue from $4a$ to $1024a$ in units of $a$, with $s_-=1$. All ranges include both endpoints.

## 7. Uniform estimates for the infinite tail

We supply explicit estimates to avoid extrapolating the finite tables.

**Gathering.** For all $m$,
$$
 V(m)\le3F_5(m)+2^{600}.
$$
Below $T_{512}$ one can either use the unrestricted gathering construction or bound the recurrence itself by taking $k=1$ at every step, giving $V(m)\le 2m(1+F_5(m))<2^{600}$. For $T_v\le m<T_{v+1}$, $v\ge512$, set $b=\lceil\log_2 v\rceil+5$ and $k=U_{v-b}$. An optimal FS split has large part between $U_v$ and $U_{v+1}$, by distributing the cell offset between the two lists of equal increments. Thus for $u=m-k$,
$$
 F_5(u)\le F_5(m)/2+2^v(v+1)(b+1)\le .57 F_5(m),
 \qquad C(k)+F_4(k)\le v^3 2^{v-b}\le .07F_5(m).
$$
Use $b+1\le v/32$, $2^b\ge32v$ and $F_5(m)\ge C_v$. The result follows by induction in (3) since $5\cdot .57+.07<3$.

For $S_w<q\le S_{w+1}$, take the standard split with $T_w\le k\le T_{w+1}$ and $u\le S_w$, using $k=1$ for $w=0$. The excess of $G(q)$ over $F_6(q)$ increases over the excess at $u$ by at most $2C_{w+1}+2^{600}$. Summing over descending levels yields
$$
 G(q)\le F_6(q)+4(w+1)^2 2^w+(w+1)2^{600}.                 \tag{13}
$$
Here $C_{w+1}\le (w+1)^2 2^w$. In particular $G(S_v)\le1.1B_v$ for $v\ge1024$, by substituting $w=v-1$.

**Essential paths.** We show $\Gamma_6(S_v)\ge 2^vT_v/10$ for $v\ge2048$ with $S_v<n$. For $v\ge1800$ put $g=\lceil\log_2 v\rceil\le v/150$. Apply §3 with
$$
 i=v-6,\quad h=\lfloor .8 T_v\rfloor,\quad
 Y=T_{v+g},\quad Q'=U_{v+2g}.
$$
Suppose the cost is less than $2^vT_v/10$. Both $\Gamma_5(Y)$ and $\Gamma_4(Q')$ exceed this by their formulas and $2^g\ge v$. Also $Y\le1.021T_v$, $T_{v-1}\ge .998T_v$, so $S_v-h-Y\ge S_{v-2}$. Directly,
$$
 B_{v-2}/2\ge .12\cdot2^vT_v,\qquad G(S_i)\le1.1\cdot2^vT_v/64 .
$$
Their difference exceeds the assumed cost. Thus (4) fails. Since $h/Q'>v/4$ (use $Q'\le .515v^2$), the path costs at least $(v/4-1)\Gamma_6(S_{v-6})$. Writing $\lambda_v=\Gamma_6(S_v)/(2^vT_v)$, we obtain
$$
 \lambda_v\ge\min(1/10,(v/300)\lambda_{v-6})
$$
using $T_{v-6}/T_v\ge .98$. For $v\ge2048$ iterate twenty times. All factors are at least $v/320>1$ and the seed is at least $1/(2T_v)$. Since $(v/320)^{20}/(2T_v)>1/10$ already at 2048 and increases, this proves the bound.

## 8. Exclusion at every $L\ge4096$

Now $z\le\lceil .91W\rceil$ by (1), the two cases for $A$ in §6 and the preceding essential bound. Indeed $B_L\le aW$ and $T_{L+1}\le1.001 W$. Let $g=\lceil\log_2 L\rceil$, $i=L-3g-3$. Then
$$
 B=1.1B_i\le a/32,\qquad \gamma_i\ge a/5000 .
$$
Use $L\le2^g<2L$, $.989L\le i$ and §7. In (6) the floor is at least $W/7$ by the formula for $B_L$.

For $d>4096a$, $z>4096$. Use exactly the choices of §6 for $u\ge35$ since $T_{35}\le2\cdot4096-3$. We now allow $z$ up to $\lceil .91W\rceil$, including $z>c$. For $d\le4096a$ we will use $j\le24577$. In either case all choices satisfy
$$
 j\le T_{\lfloor .97L\rfloor},\qquad
 y\ge j+W/8\quad\text{at pre-landing marks}.
$$
Indeed either $j=z+1$ or $j\le T_{101}$, and $W/56>T_{101}+2$. For the least $v$ with $j\le T_v$, write $b=\lfloor L/32\rfloor$. Then $y\ge T_{v+b}$ since $(b+1)(1.02 L)^2/2<W/8$ bounds the increase from $T_{v-1}$. Thus
$$
 \Gamma_5(y)\ge 2^{b-2}F_5(j),\qquad
 F_5(j)\le a L^2 2^{-.03L}.
$$
Using $B_{L+1}\le a L^3$, the cost of 12 spare marks plus intervals with an entry into $P$ or a pre-landing start is bounded by
$$
 a(2^{13}L^5 2^{-.03L}+4L^3 2^{-\lfloor L/32\rfloor})<a/2^{24}.
$$
For the comparison replace the floor by $L/32-1$ and use that both terms decrease from 4096. Including $4jF_5(j)$ when $j\le24577$ still gives less than $a/2^{20}$. For $d>4096a$, (7) and (12) now finish the argument.

For the final range use the fifteen rows in **analytic_tail**, with upper endpoints $h/a=2^j/4$ for $0\le j\le14$, starting from $l=0$. In each row take the listed level $v$, $J=\lfloor6h/a\rfloor+1$, $C=\lceil T_v/2\rceil+1$, $V_0=Ca$, $X=T_v$, $w_0=v+4$ and $K=3S_{w_0}\le2\,000\,000$. This window is at least $B+aX/2$. Using (11) in (8), a bound for $f(j)/a$ including joins is
$$
 2^{-20}+ F_5(j)\left(
 \frac{4(v+1)(v+2)}{(v^2-v+2)2^v} + \frac{2C}{B_{w_0}-1}\right).
$$

For the excess in (9), set $q=x+1$ for $x\ge0$ and take $S_w<q\le S_{w+1}$. We have $w\le L$ since $q\le r-1$. From (13), convexity, and $F_6(b'+1)\le Ca+1$,
$$
 \epsilon\ \text{can be taken at most}\
 (K+4(L+1)^2)2^w+(L+1)2^{600}+1 .
$$
For $w<L-4g$ this is below $a/256$ using $2^{4g}\ge L^4$. Otherwise $w\ge .98L$, and $F_6(b'+1)\ge B_w-K2^w\ge 2^w L^3/7$ by the cubic formula. In both cases an admissible normalized upper bound is
$$
 \frac{\epsilon}{a}\le
 \frac{7(C+1)(K+4(L+1)^2)}{L^3}+\frac1{256}.
$$
The right side decreases, so use $L=4096$. With $s_-=1$ the checker verifies (10) in these units for every row. This excludes the remaining cases and completes the reduction.
