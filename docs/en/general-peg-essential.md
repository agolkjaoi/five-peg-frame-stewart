# Essential paths and the deficit at a first Frame–Stewart counterexample

Fix a number of pegs $p\ge5$. Write $H_p(m)$ for the true tower transfer distance, $F_p(m)$ for the Frame–Stewart cost, and $\Gamma_p(m)$ for the shortest path that moves every disk, with free endpoints. The following estimate uses tower optimality only at **strictly smaller disk counts on the same number of pegs**. It requires no Frame–Stewart optimality assumption on $p-1$ pegs.

**Claim.** With $L$ the level of $m$ defined below, for all sufficiently large $m$,
$$
 H_p(w)=F_p(w)\quad(1\le w<m)
 \quad\Longrightarrow\quad
 \Gamma_p(m)\ge \left(\tfrac14-O_p(L^{-1/2})\right)F_p(m).
$$
In a least counterexample, let $r$ count the smallest final evacuation bottom and all smaller disks, and $k=n-1-r$. For fixed $p$, (7) puts $k$ within $O_p(W_L\log L/L)$ of the FS level width $W_L$ at $r$. If $p$ itself is the least failing peg count, (12) narrows this to $O_p(L^{p-4})$ and bounds the deficit in small-disk moves by $O_p(2^L)$. The final section excludes the remaining candidates at sufficiently large levels by tracking disks between two placements. The two gathering constructions, the tracking path, and the projections with one or two blocked pegs have Lean proofs. The asymptotic estimates and the fixed-peg finite reduction are manuscript proofs.

For six pegs, the [quantitative version](six-peg-cutoff.md) uses the five-peg theorem to obtain a manuscript cutoff of **186,229,582 disks**. The general argument here leaves the constants dependent on the peg count.

## Level sizes

Put $T_L^{(q)}=\binom{L+q-3}{q-2}$. For $q=p$ abbreviate this to $T_L$, put $W_L=T_{L+1}-T_L=\binom{L+p-3}{p-3}$, and write $m=T_L+e$, $0\le e<W_L$. The FS increment on this interval is $F_p(m+1)-F_p(m)=2^L$. Summing the increments gives, uniformly in $e$,
$$
 F_p(m)=2^L\big(W_L+e+O_p(W_L/L)\big),\qquad
 F_p(m-W_L)=\tfrac12 F_p(m)+O_p(2^LW_L/L).                 \tag{1}
$$
For the first formula sum $2^{-i}W_{L-i}$ over $1\le i\le L$. For $i\le L/2$ the difference from $W_L$ is $O_p(iW_L/L)$, and the remaining tail is exponentially small. For the second formula, $m-W_L$ differs from $T_{L-1}+e$ by $W_{L-1}-W_L=O_p(W_L/L)$. Extending the affine formula of level $L-1$ by that many positions at either end changes it by at most $O_p(2^L W_L/L)$. In particular a fixed $b$ gives $F_p(T_{L-b})/F_p(m)$ between positive multiples of $2^{-b}$ for all sufficiently large $L$, with the multiples bounded independently of $b$ as $L\to\infty$ for each fixed $b$.

For fixed $q\ge3$ we also use
$$
 \log_2\Gamma_q(x)=\big((q-2)!\,x\big)^{1/(q-2)}+O_q(\log(x+2)).
                                                               \tag{2}
$$
For $q\ge4$ the lower bound is the essential-path inequality in the proof of Grosu's Theorem 3, and the upper bound follows from $\Gamma_q\le F_q$ and the FS increments. For $q=3$ use the exact essential-path formula. Only the leading constant in (2) is needed here. [Grosu, Theorems 3–5, the proof of Theorem 3, and the FS increment formula](https://arxiv.org/pdf/1508.04272)

## Gathering with two empty pegs

Let $B_p(m)$ be the maximum cost of gathering onto a specified peg, taken over all boards with at least two empty pegs and all choices of target. Then
$$
 B_p(m)\le \left(1+O_p(\log L/L)\right)F_p(m)
 \quad\text{as }m\to\infty\text{ for fixed }p\ge4.            \tag{3}
$$
Here and below the asymptotic constants can depend on the number of pegs. First, from an unrestricted board on $q\ge3$ pegs, gathering $k$ disks takes at most $A_q(k)=k(1+F_q(k))$. If the largest is on target, gather the smaller disks. Otherwise gather them on a third peg, move the largest, and transfer the small tower onto it. Induction adds at most $1+F_q(k-1)$ at the last step.

For any $u+k=m$, choose an empty peg $Q$ different from the target. Gather the smallest $u$ disks there, gather the largest $k$ on the target using the other $p-1$ pegs, then transfer the small tower. Larger disks can stay fixed during both operations on the small tower. Thus
$$
 B_p(m)\le B_p(u)+A_{p-1}(k)+F_p(u).                          \tag{4}
$$
The path constructions are formalized as `split_gather_two_empty` and `gather_prefix_of_transfers`. [Lean constructions](../../lean/HanoiFourPeg.lean)

For large $L$ choose $j=L-\lceil p\log_2 L\rceil$ and $k=T_j^{(p-1)}$. The binomial formula gives $0\le W_L-k=O_p(W_L\log L/L)$. Also $k=O_p(L^{p-3})$ and $F_{p-1}(k)=O_p(2^jL^{p-4})$ by the FS increments, including the three-peg case. Thus $A_{p-1}(k)=O_p(F_p(m)/L^4)$. By (1), going back $W_L$ disks halves the cost up to relative error $O_p(1/L)$; each of the $W_L-k$ positions added back costs at most $2^L$. Hence $F_p(u)/F_p(m)=1/2+O_p(\log L/L)$.

Let $E(m)=\max(0,B_p(m)-F_p(m))$ and, at large levels, set $S(m)=F_p(m)\log L/L$. Equation (4) gives $E(m)\le E(u)+O_p(S(m))$. The level of $u$ is $L+O(1)$, so $S(u)/S(m)\to1/2$ uniformly. In particular it is at most $3/4$ beyond a fixed level. Extend $S$ positively over the finite initial range. Choosing a constant above the initial ratios and four times the recurrence error proves $E(m)\le C_pS(m)$ by strong induction. This proves (3).

## Two blocked pegs

In an essential path of length $D$ on $m$ disks, call the smallest $t=T_{L-b}$ disks small and the largest $h$ disks large. All remaining disks are middle disks. End a block whenever all $t$ small disks have moved since its start. Set its final small-disk move aside, then start another block. Every completed block costs at least $\Gamma_p(t)$ small-disk moves by projection. In each remaining interval a small disk stays on a peg $P$, and all large-disk moves belong to the resulting at most $1+D/\Gamma_p(t)$ intervals. The fixed peg can change between intervals.

At the first large-disk move of an interval, let $y$ be the number of middle disks outside $P$. Discard these and all $h$ large disks. If $w=m-h-y>t$, the largest retained disk is a middle disk on $P$. The small disks occupy at most $p-2$ pegs at the selected move, so they can be gathered on $P$ at cost $B_p(t)$. All retained disks then form one tower. Undo the preparation and follow the projected original path forward or backward up to and including the first departure of its bottom from $P$. Such a departure exists in one direction because that disk moves on the full path. The other $w-1$ disks have cleared two pegs before departure. With $e_p(s)$ the minimum cost of such an evacuation from a tower, $2e_p(s)+1=H_p(s+1)$, by reversal, peg symmetry and cutting a transfer at the first and last moves of its largest disk. It follows that
$$
 D+B_p(t)\ge (H_p(w)+1)/2.                                   \tag{5}
$$

If the $y$ outside disks all move during the interval, their projection costs at least $\Gamma_{p-1}(y)$. They are larger than the fixed small disk and are outside $P$ at the selected time, so none can enter or leave $P$ in this interval. Otherwise one of them stays on a second peg. Every moving large disk then avoids both pegs throughout. Projecting onto the distinct large disks moved in the interval gives an essential path on $p-2$ pegs. By (1) and (2), a budget $D\le F_p(m)$ allows only $O_p(L^{p-4})$ such disks in an interval. [Lean projections behind one and two fixed disks](../../lean/HanoiEssential.lean)

**First obtain a positive constant.** We prove by strong induction that $\Gamma_p(m)\ge c_pF_p(m)$ whenever all smaller tower transfers are FS optimal. Take $h=W_L$. If $y\le2W_L$ then $w\ge m-3W_L\ge T_{L-4}$ for sufficiently large $L$, because four consecutive level widths sum to $(4+o(1))W_L$. Hence $F_p(w)\ge\eta_pF_p(m)$ for some fixed $\eta_p>0$. Choose $b>4$ large enough that (3) gives $B_p(t)<\eta_pF_p(m)/4$. Since $t<w<m$, (5) rules out $y\le2W_L$ on a path with $D<c_pF_p(m)$ provided $c_p\le\eta_p/4$.

For $y>2W_L$, (2) gives $\Gamma_{p-1}(y)>F_p(m)$ for large $L$, since its logarithm is at least $(2^{1/(p-3)}-o(1))L$. Thus both pegs are blocked. By induction at $t$, the number of intervals is at most $1+F_p(m)/F_p(t)=O_{p,b}(1)$. Together they move only $O_{p,b}(L^{p-4})$ distinct large disks, fewer than $h$. All thresholds in this contradiction are independent of $c_p$. Choose $c_p>0$ small enough for the finite base range using $\Gamma_p(m)\ge m$ for $m\ge1$. This closes the induction.

**A quantitative quarter bound.** It suffices to consider $D\le F_p(m)/4$. Take $b=\lceil(\log_2 L)/2\rceil$. By (1), $F_p(t)$ is between positive multiples of $F_p(m)/\sqrt L$, uniformly in $e$, since $W_{L-b}/W_L=1+O_p(\log L/L)$. The positive constant proved above bounds the number of intervals by $C_p\sqrt L$. Equation (3) gives $B_p(t)=O_p(F_p(m)/\sqrt L)$.

Set $y_0=\lceil W_L(1+A_p\log L/L)\rceil$. For a sufficiently large fixed $A_p$, (2) gives $\Gamma_{p-1}(y_0)>F_p(m)$. Indeed, the leading term in (2) at $y_0$ is $L+[A_p/(p-3)]\log L+O_p(1)+o(1)$ for fixed $A_p$, whereas the logarithmic error in (2) and the polynomial factor in $F_p(m)$ cost at most fixed multiples of $\log L$. Choose $h=\lceil K_p L^{p-7/2}\rceil$. If every interval with a large move had $y>y_0$, each would move at most $C'_pL^{p-4}$ large disks on $p-2$ pegs. Taking $K_p>C_pC'_p$ contradicts the count of $h$ distinct large disks. These constants precede the choice of $h$.

Some marked interval therefore has $y\le y_0$. It retains $w\ge m-W_L-O_p(W_L/\sqrt L)>t$ disks since $b\to\infty$. By (1) and the bound $2^L$ on marginal costs up to $m$,
$$
 F_p(w)\ge F_p(m-W_L)-O_p(2^LW_L/\sqrt L)
          \ge (1/2-O_p(L^{-1/2}))F_p(m).
$$
Insert this into (5), use $H_p(w)=F_p(w)$, and subtract the preparation cost above. This proves the claim.

## A necessary condition on a least counterexample

Suppose $n$ is the first failure for fixed $p$. Consider a shortest evacuation of $n-1$ disks and its smallest final bottom. Let $r$ count that disk and all smaller ones and put $k=n-1-r$. No larger disk visits its peg. Indeed, the largest visitor to a permitted destination must stay there from its first arrival in any shortest evacuation, since all of its subsequent moves can be deleted. Projecting the $k$ larger disks therefore gives a $(p-1)$-peg evacuation. Before the bottom's first move, its $r-1$ smaller disks clear two pegs. After that move they must all move again: at the cut every final bottom is still on the source. Counting these two disjoint portions gives
$$
 e_{p-1}(k)\le e_p(n-1),\qquad
 e_p(n-1)\ge (F_p(r)+1)/2+\Gamma_p(r-1).
$$
For the second bound $H_p(r)=F_p(r)$ is available since $r<n$. [Largest visitor and departure lemmas](../../lean/HanoiEvacuation.lean)

Write $r=T_L+\theta W_L$, $0\le\theta<1$, and set $\kappa=k/W_L$. As a necessary condition at large levels,
$$
 b(\theta)-O_p(1/\sqrt L)\le\kappa\le1+O_p(\log L/L),\qquad
 b(\theta)=
 \begin{cases}
 (1+\theta)/2 & 0\le\theta\le1/3,\\
 (3-\theta)/4 & 1/3\le\theta<1.
 \end{cases}                                                   \tag{6}
$$
The errors here are uniform in the position in the level: for each fixed $p$ and tolerance the inequalities with that tolerance hold above some level.

To see the upper bound, $H_{p-1}(k+1)\le H_p(n)<F_p(n)$, whereas $H_{p-1}(k+1)\ge\Gamma_{p-1}(k+1)$. If $k\ge r$, then $n\le2k+1$, and (2) contradicts this comparison for large $k$, since $1/(p-3)>1/(p-2)$. Hence large instances have $r\to\infty$ and $n\le2r+1$. Equations (1) and (2) first give $k=O_p(L^{p-3})=O_p(W_L)$. Now $n$ is within a bounded number of levels of $r$, so $\log_2F_p(n)=L+O_p(\log L)$. Applying (2) once more yields $((p-3)!(k+1))^{1/(p-3)}\le L+O_p(\log L)$, which proves the stated upper bound.

For the lower bound the claim at $r-1$ gives $F_p(n)/F_p(r)\ge3/2-O_p(1/\sqrt L)$, since $F_p(r-1)/F_p(r)=1-O_p(1/W_L)$. Using the upper bound on $\kappa$, the FS increments give
$$
 \frac{F_p(n)-F_p(r)}{2^L W_L}
 =\kappa+\max(0,\theta+\kappa-1)+O_p(\log L/L).
$$
Any overshoot into one further level is $O_p(W_L\log L/L)$, with marginal cost at most $4\cdot2^L$. Divide (1) by the same factor. The necessary inequality is $\kappa+\max(0,\theta+\kappa-1)\ge(1+\theta)/2-O_p(1/\sqrt L)$. Its left-hand side has slopes 1 and 2 in $\kappa$; inverting its two linear pieces gives (6).

## Narrowing the interval by moving a virtual tower

Let $\ell$ and $N$ be the actual move counts of the small $r$ disks and the large $k$ disks respectively. Put $W=W_L,\ a=2^L,\ R=F_p(r)$, and let $P$ be the final peg of disk $r-1$. For sufficiently large $L$ a least counterexample satisfies
$$
 |k-W|=O_p(W\log L/L),\qquad
 \ell\ge R-O_p(aW\log L/L),\qquad N=O_p(aW\log L/L).           \tag{7}
$$
This uses a variable virtual tower, as in the [five-peg argument](../bottom-size.md). At a hypothetical counterexample, $\ell+N<F_p(n)/2$. The following construction applies whenever $\ell<R$.

**Parking rule.** At the first large-disk move, at least one small disk is outside $P$, since putting them all on $P$ already costs $H_p(r)=R$. Choose, among pegs outside $P$ occupied by small disks, a peg whose *next use by a large move* comes last. Count an unused peg as having next use at infinity. Park a virtual tower of $j$ disks there on the $(p-1)$-peg projection of the large disks. Whenever a large move would use the current peg, make a fresh choice before the move. At the end include a final event whose two used pegs are the two required empty pegs. The real small disks avoid both at this event. A peg of infinite next use after including that event is an allowed destination. At every placement the two used pegs are free of real small disks. Each relocation, including placement from the source, costs at most $F_{p-1}(j)$ moves because all virtual disks are smaller than every real disk in the projection. With $M$ placements,
$$
 e_{p-1}(k+j)\le N+M F_{p-1}(j).                                 \tag{8}
$$
For (7), (6) ensures that $k>0$ at large levels.

**Counting placements.** Choose $t=T_{L-\lceil3\log_2 L\rceil}$. By (1), (3), and the positive essential-path bound at $t$,
$$
 B:=B_p(t)=O_p(R/L^3),\qquad \Gamma_p(t)\gg_p R/L^3.
$$
At a placement let $i$ be the cumulative small moves and $y$ the number of small disks outside $P$ excluding the smallest $t$. Every small disk then outside $P$ moves before or at the next event that triggers placement: its old peg is used by that time, by the last-next-use rule. If the terminal event supplies the use, the peg has been emptied by the endpoint. If any of the $y$ disks enters $P$ during this interval, all the smallest $t$ disks have moved, including those originally on $P$. Otherwise the $y$ disks give an essential path on $p-1$ pegs. The intervals between placements are disjoint in their small moves. In particular if $y\ge Y$ at every nonterminal placement, then
$$
 M\le 1+\ell/\Gamma_p(t)+\ell/\Gamma_{p-1}(Y).                   \tag{9}
$$

**Two prices at a placement.** Delete the $y$ disks and gather the smallest $t$ onto $P$ for at most $B$ moves. This gives $i+B\ge F_p(r-y)$. Before the final bottom lands on $P$, that bottom is among the deleted disks. Undo the preparation and proceed to its landing; the retained tower clears two pegs. This gives $\ell-i+B\ge e_p(r-y)$, hence $F_p(r-y)\le(2\ell+4B+1)/3$, using optimality for $r-y+1\le r$. After the bottom has landed, the prefix up to its first departure costs $e_p(r-1)+1$ including that departure. Undo the preparation and go backward to its landing to charge an additional $e_p(r-y-1)-B$ small moves after that landing. These two time intervals are disjoint, even when the first departure is the landing. Thus at every nonterminal placement
$$
 F_p(r-y)\le
 \begin{cases}
 F_p(n)/3+(4B+1)/3 &\text{before landing},\\
 F_p(n)-R+2B &\text{after landing}.
 \end{cases}                                                      \tag{10}
$$

**Cost of a relocation.** Write $s=\lceil A W\log L/L\rceil$ for a sufficiently large constant $A=A(p)$. Uniformly for integers $0\le j\le0.7W$, equations (1) and (2) give
$$
 \Gamma_{p-1}(j+s)>L^2 F_{p-1}(j),\quad
 e_{p-1}(W+s)>2F_p(n),\quad
 F_{p-1}(j)=o_p(R/L^3).                                          \tag{11}
$$
For the first inequality use the FS upper bound and the essential-path lower bound in (2) (with the FS upper bound supplied directly by the increment formula). Up to $W+s$ the derivative of $x\mapsto((p-3)!x)^{1/(p-3)}$ is at least $c_p L/W$ at every positive $x$, so the gain over $s$ disks absorbs both logarithmic errors and $2\log_2 L$. The case $j=0$ follows from $F_{p-1}(0)=0$. The same gain above $W$, where the leading exponent is $L+O_p(1)$, proves the second inequality using $2e_{p-1}(v)+1=H_{p-1}(v+1)\ge\Gamma_{p-1}(v+1)$. For the last inequality the exponent is at most $(0.7^{1/(p-3)}+o(1))L$. Consequently, if $k+j\ge W+s$ and every nonterminal placement has $y\ge j+s$, (9) yields $MF_{p-1}(j)=o_p(R)$, and (8) contradicts (11).

**Lower bound on $k$.** Suppose $d=W-k\ge C s$ for a constant $C$ to be chosen. From (6), $k/W\ge1/2-o(1)$. Since here $k\le W$, the increment calculation in (6) has error $O_p(1/W)$ when normalized by $aW$: the extra disk in $n=r+k+1$ costs at most $4a$, and $W_{L+1}\ge W$. The elementary inequality $\kappa+\max(0,\theta+\kappa-1)\le\kappa(1+\theta)$ and (1) yield $R-F_p(n)/2\ge c_p a d-O_p(aW/L)>0$. Therefore $\ell<R$ and the parking argument applies.

The level of $n$ is $L+O(1)$; its width differs from $W$ by $O_p(W/L)$. Equation (1) gives $F_p(n-W)=F_p(n)/2+O_p(aW/L)$. In the after-landing alternative of (10), the gap from $F_p(n)/2$ is at least $c_p a d-O_p(aW/L+B)$. Before landing the gap is at least $F_p(n)/6-O(B+1)$, which also bounds a positive constant times $a d$ up to the same error. All increments up to $\max(n-W,r)$ are at most $O_p(a)$. Hence
$$
 (n-W)-(r-y)\ge c'_p d-O_p(W/L),\qquad
 y\ge d-1+c'_p d-O_p(W/L).
$$
Choose $C$ large enough that this exceeds $d+2s$. Now $j=d+s\le0.7W$ for large $L$, $k+j=W+s$, and $y\ge j+s$. The contradiction after (11) proves $k\ge W-O_p(s)$. This and (6) give the first part of (7).

**Small and large move budgets.** Choose $j=\max(0,W-k)+s=O_p(s)$, so $k+j\ge W+s$. If $R-\ell$ exceeds a sufficiently large constant times $a s$, we again have $\ell<R$. At each placement $F_p(r-y)\le i+B\le\ell+B$, and $F_p(r)-F_p(r-y)\le a y$. Thus $y\ge(R-\ell-B)/a\ge j+s$. The same contradiction proves the lower bound on $\ell$. Finally $F_p(r+W)=2R+O_p(aW/L)$ by (1) at the translated level, or by summing the increments. Replacing $r+W$ with $n=r+k+1$ changes the value by $O_p(a s)$. Subtract $\ell$ from $F_p(n)/2$ to obtain the upper bound on $N$.

## A bounded deficit at the first failing peg count

If the general conjecture fails, choose the **least failing peg count** $p$, then the least failing disk count $n$ for that $p$. Now $q=p-1$ satisfies FS at every size, and the FS recurrence gives exactly
$$
 E:=\frac{F_p(n)-1}{2}
 =\min_{u+v=n-1}\{F_p(u)+e_q(v)\},\qquad
 e_q(v)=\frac{F_q(v+1)-1}{2}.
$$
Here $p\ge5$ by the three- and four-peg theorems. Every allowed destination must be occupied at the end: an empty destination had no visitor by the largest-visitor lemma, so the entire evacuation would be feasible on $q$ pegs, implying $H_p(n)\ge H_q(n)=F_q(n)\ge F_p(n)$. Put $d=R-\ell$ and $A(x)=R-F_p(r-x)$ for $0\le x\le r$. The projection $N\ge e_q(k)$ and $\ell+N<E$ imply $d>0$. We show that, for sufficiently large $L$,
$$
 0<d=O_p(2^L),\qquad
 T_L^{(q)}-O_p(1)\le k\le T_{L+3}^{(q)}+O_p(1).               \tag{12}
$$

**The split test.** For any $0\le j\le r$, the FS minimum is at most $F_p(r-j)+e_q(k+j)$. Thus (8) excludes a counterexample as soon as
$$
 M F_q(j)\le A(j)-d.                                           \tag{13}
$$
We are free to reuse the parking schedule for different $j$. Take $z$ minimal with $A(z)\ge d$. This exists since $A(r)=R$. From (7) and the fact that the first $\lfloor W/2\rfloor$ backward increments at $r$ are at least $a/2$, we have $z=O_p(W\log L/L)=o(W)$. We can therefore use the same lower bound $a/2$ on backward increments through $j=\lfloor5z/4\rfloor$. We show that (13) holds for all sufficiently large $z$, uniformly at large $L$.

**Cost before landing or when a middle disk enters $P$.** Retain only $t=T_{L-\lceil(p+2)\log_2 L\rceil}$ small disks in the preparations. By (1) and (3), $B=o_p(a)$, and $R/\Gamma_p(t)=O_p(L^{p+2})$. Each interval in which any of the $y$ disks enters $P$ costs at least $\Gamma_p(t)$. At a pre-landing placement the sharper form of (10) is $F_p(r-y)\le(2\ell+4B+1)/3$. Since $\ell<R$ and $A(y)\le ay$, this gives $y\ge c_p W$. The intervals starting there in which all $y$ disks avoid $P$ cost at least $\Gamma_q(\lfloor c_p W\rfloor)$ each. Their total number is bounded by $R/\Gamma_q(\lfloor c_p W\rfloor)$. Because $j=o(W)$, $\log_2 F_q(j)=o_p(L)$ for positive $j$, whereas $\log_2\Gamma_q(\lfloor c_p W\rfloor)\gg_p L$. Multiplying both counts and the one extra placement in (9) by $F_q(j)$ gives $o_p(a)$ in total.

**Cost after landing when all $y$ disks avoid $P$.** At the start of such an interval put $v=R-i$. The after-landing price gives $A(y)\ge2(v-B)$. For each small move of this interval put $v'=R-i'$, using its cumulative count $i'$ just before the move. Then $d\le v'\le v$. Define $Y(v')$ to be the least $x$ with $A(x)\ge2(v'-B)$; it exists here and $Y(v')\le y$. For large $L$ and $z\ge4$, $d>A(z-1)\ge A(z-2)+a/2$, and $B<a/2$. Concavity of $A$ gives $A(2z-4)\le2A(z-2)<2(v'-B)$, so $Y(v')\ge2z-3$.

Charge the move $1/\Gamma_q(Y(v'))$. Since the interval has at least $\Gamma_q(y)$ small moves, its charges sum to at least 1. The disjoint intervals use distinct integers $v'$. For a positive integer $x$, the condition $Y(v')=x$ restricts $2(v'-B)$ to the interval $(A(x-1),A(x)]$ of length at most $a$. Thus at most $a/2+1$ moves are charged for each $x$. The total placement cost from these intervals is at most
$$
 (a/2+1)F_q(\lfloor5z/4\rfloor)\sum_{x\ge 2z-3}\frac1{\Gamma_q(x)}.
$$
The product after the prefactor tends to zero for fixed $q$. Indeed (2) bounds the tail by a polynomial in $z$ times $2^{-((q-2)!(2z-3))^{1/(q-2)}}$ (integrate after substituting $u=x^{1/(q-2)}$); the FS upper bound has the same exponent evaluated at $5z/4$ with positive sign. The strict gap in the two exponents dominates the polynomial. For all sufficiently large $z$ and $L$, the full cost is consequently less than $a/2$, while $A(j)-d\ge (j-z)a/2\ge a/2$. This proves (13) in that range. Hence a least counterexample has $z=O_p(1)$ and $d\le A(z)=O_p(a)$.

**Localizing $k$.** The excess of $R+e_q(k)$ above the FS minimum $E$ is nonnegative and less than $d$, because $N\ge e_q(k)$. Write $d\le C_p a$ and fix an integer $J>4C_p+4$. If $k+J<T_L^{(q)}$, move $J$ disks from the $r$ side of the split to the $k$ side. The former saves at least $Ja/2$ while the latter costs at most $Ja/4$, by the increments of $e_q$. This would save more than $d$. If $k-J\ge T_{L+3}^{(q)}$, redistribute $J$ disks the other way. The $q$-peg side saves at least $4Ja$ while the $p$-peg side costs at most $2Ja$, again impossible. For large $L$, all these shifts lie within their size domains whenever invoked. This proves (12), in particular $|k-W|=O_p(L^{p-4})$ since $W=T_{L+1}^{(q)}$. It also gives $N=O_p(2^L L^{p-4})$ by the last argument of (7) with this narrower band.

## Closing the bounded-deficit case for large levels

**Fixed-peg finite reduction.** For each fixed $p\ge5$, the preceding estimates and the argument below give a level threshold depending only on $p$. Above it there is no first failure on $p$ pegs if the $(p-1)$-peg conjecture holds. Equivalently, there is a disk threshold $N_p$ up to which proving $H_p=F_p$, together with optimality on $p-1$ pegs, suffices for all disk counts on $p$ pegs. This is a manuscript theorem. No numerical value of $N_p$ is computed here. It does not settle the finite instances as $p$ varies.

Write $d\le D_p a$ by (12). Choose an integer $J>4D_p+8$ and a small fixed tolerance, say $\eta=1/32$. All subsequent constants may depend on $p$ and $J$. Use the same placements as in (8), including a terminal event if a relocation is needed there. The midpoint of a real large move and a cut just before it give the same small-disk board; use cuts just before moves throughout. Take $t=T_{L-\lceil(p+2)\log_2 L\rceil}$ so that the earlier $B=o(a)$ estimate applies.

**Rare placements outside the last window.** Designate a placement when the smallest bottom $b=r-1$ is already on $P$, the remaining allowance $R-i$ is at most $Ca$, and at most $K$ of the $r$ small disks are outside $P$. For any fixed cost multiplier $U\ge1$, constants $C,K$ can be chosen so that the number $m_0$ of nondesignated placements obeys $m_0 U\le\eta a$ for every sufficiently large $L$.

Indeed pre-landing placements and intervals in which a middle disk enters $P$ contribute $o_p(a)$ placements by the estimates before (13). Among the other post-landing intervals starting with $R-i>Ca$, set aside the single interval, if any, which crosses $Ca$. All remaining small moves in these intervals have $v'=R-i'\ge Ca$, so their indices $Y(v')$ in the proof of (13) are at least $\lfloor 2C\rfloor-2$, since $A(x)\le ax$ and $B<a/2$. The resulting count is at most $(a/2+1)\sum_{x\ge\lfloor2C\rfloor-2}1/\Gamma_q(x)$. Increase $C$ to make this tail sufficiently small. In the last $Ca$ small moves each completed interval starting with more than $K$ outside disks costs at least $K$ small moves: all the initially occupied exterior pegs are used by the next placement, counting the terminal empty-peg event. There are at most $Ca/K$ such intervals. Increase $K$, and count the last uncompleted interval once. This proves the assertion. It uses total outside occupancy, including the smallest $t$.

For example, there is an arithmetic tail bound for this choice of $C$. For $s$ sufficiently large in terms of $q$, Grosu's bound at level $v-1$ gives $\Gamma_q(T_v^{(q)})\ge2^{v-1-2(q-2)}$ for $v\ge s$. With $W_v^{(q)}=T_{v+1}^{(q)}-T_v^{(q)}$,
$$
 \sum_{x\ge T_s^{(q)}}\frac1{\Gamma_q(x)}
 \le 2^{2(q-2)+1}\sum_{v=s}^\infty 2^{-v}W_v^{(q)}
 = 2^{2(q-2)+2-s}\sum_{h=0}^{q-3}\binom{s+q-3}{q-3-h}.
$$
The equality is Vandermonde's identity and $\sum_{i\ge0}2^{-i}\binom ih=2$. [Grosu's essential-path estimate](https://arxiv.org/pdf/1508.04272)

Choose $U=J(1+F_q(J))$. Outside any interval between the first and last designated placements, following the ordinary schedule costs at most $(m_0+O(1))U$. At two cuts, joining a tower of at most $J$ virtual disks to prescribed positions, or gathering it back, costs at most $2U$ in total by the unrestricted gathering bound above and path reversal. Thus all exterior costs, including these joins, are at most $\eta a+o_p(a)$. If no placement is designated, use $j=J$ throughout. Then $A(J)\ge Ja/2>d+\eta a+o_p(a)$, so (13) excludes a counterexample.

**Price of reusing the bottom peg.** Let $\tau_0,\tau_1$ be the first and last designated cuts. If any small disk uses $P$ as source or destination in the intervening path, let $x$ be the largest rank that does so (ranks start at zero). Otherwise put $x=-1$. Define $Y$ to be the disks among the small $r$ of rank greater than $x$ that are outside $P$ at $\tau_0$. They remain off $P$ until $\tau_1$. Write $y=|Y|\le K$, $M_Y$ for their move count between the cuts, and $i_0$ for the cumulative small moves at $\tau_0$. The bottom $b$ is already fixed, so $x<b$ and $b\notin Y$.

For $x\ge0$, bracket one of its moves involving $P$ by the nearest designated cut on either side. These two cuts are consecutive among designated cuts. At each cut at least $h=\max(0,x-K)$ disks smaller than $x$ are on $P$. At the intervening move all of them clear $P$ and its other endpoint. Project onto $h$ such disks from each cut independently, walking backward for the latter cut. The two time intervals are disjoint and cost at least $2e_p(h)=F_p(h+1)-1$ moves of disks smaller than $x$. Both fit in the last $Ca$ small moves, so $2e_p(h)\le Ca$. The sets of disks selected on the two sides need not coincide. [Lean round-trip charge](../../lean/HanoiRoundTrip.lean)

At $\tau_0$ delete $Y$. Every retained small disk of rank greater than $x$ is already on $P$, so the retained tower can be completed there for $B_x\le B_p(x+1)$ moves by preparing just the lowest $x+1$ ranks. They occupy at most $p-2$ pegs at this cut. For fixed $K$, the increments in (1) give $F_p(x+1)/F_p(h+1)\to1$ as $x\to\infty$. Equation (3) and the bound $F_p(h+1)\le Ca+1$ imply
$$
 E_x:=\max(0,B_x-2e_p(h))=o_p(a).
$$
This is uniform over $x$: beyond any sufficiently large fixed rank the relative error can be made arbitrarily small, and the bounded ranks cost $O_{p,K}(1)$. For $x=-1$ the tower after deleting $Y$ is already assembled; take both the preparation and round-trip charges to be zero.

Apply the after-landing argument of (10) at $\tau_0$ with this preparation. It charges $e_p(r-1)+1$ through the first departure of $b$, and, by reversing to its landing, $e_p(r-y-1)$ more moves after subtracting $B_x$. Thus $i_0+B_x\ge(R+F_p(r-y))/2$. The round trip just found occurs after $\tau_0$ and uses no disk of $Y$. Adding the charges gives
$$
 M_Y\le A(y)/2-d+E_x.                                          \tag{14}
$$
When $y=0$ and $x\ge0$, let $u$ be the small moves after $\tau_0$ outside the two cuts bracketing the chosen move of $x$. The same disjoint charges give the stronger $u+d\le E_x$.

**Tracking rather than parking in the middle.** For $y>0$, take $j=\min(y,J)$, and retain the $j$ members of $Y$ with the fewest moves in the middle, preserving their size order. Their total charge is at most $jM_Y/y$. Both these disks and the $k$ large disks avoid $P$. Hence projecting the middle path onto them gives a legal path on $q$ pegs with the prescribed endpoint boards. Use the ordinary parking schedule outside the middle and the two bounded joins described above. This constructs an evacuation of $k+j$ disks, so
$$
 e_q(k+j)\le N+jM_Y/y+\eta a+o_p(a).
$$
Only the real large moves outside the middle and the projected large moves inside it are included in $N$. [Lean construction of the projected path and its joins](../../lean/HanoiTracking.lean)

If $j=y$, (14) shows that the gain of the split exceeds its cost by at least $A(j)/2-\eta a-o_p(a)>0$, since $A(j)\ge a/2$. If $j=J<y$, concavity gives $jA(y)/y\le A(j)$. The gain then exceeds the cost by at least $A(J)/2-d-\eta a-o_p(a)>0$ by the choice of $J$. In both cases $\ell+N\ge F_p(r-j)+e_q(k+j)\ge E$, contradicting the putative counterexample.

If $y=0$ and $x=-1$, all small disks were already on $P$ at $\tau_0$, contradicting $\ell<R$. If $y=0$ and $x\ge0$, the number of designated placements is at most $u+O(1)$. Between each consecutive pair outside the bracketing cuts, at least one small disk moves to free the previous mark; intermediate ordinary placements do not invalidate this charge. The pair straddling the chosen move is counted once. Ordinary placements still cost at most $\eta a+o_p(a)$ with one virtual disk. Since $F_q(1)=1$ and $u+d\le E_x=o_p(a)$, the total parking cost plus $d$ is strictly below $A(1)\ge a/2$ for large $L$. Equation (13) with $j=1$ gives the last contradiction.

All constants in this exclusion are chosen with $p$ fixed, before inspecting a particular path. The argument leading to (6) shows that unbounded $n$ would force unbounded $L$. Thus large levels are excluded and a fixed-peg finite reduction follows. Determining adequate numerical thresholds or proving optimality throughout the remaining ranges, uniformly over $p$, is a further requirement for the full conjecture.
