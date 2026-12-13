# An explicit bound for the first failure of Grosu’s five-peg conjecture

**Update.** A [subsequent manuscript](grosu-levels.md) keeps the common cut and Section 8 and lowers the bound to **1,771 disks**.

[日本語](../grosu-switch.md) · [Earlier estimates](grosu-cut.md) · [Lean](../../lean/HanoiGrosuCut.lean) · [Arithmetic](../../checks/verify-grosu-switch.py)

**Theorem (manuscript).** Let $\Gamma_5(n)$ be the shortest path moving every disk at least once, with both endpoints free. Put $G_5(n)=n$ for $n\le3$ and $G_5(n)=(F_5(n)+9)/4$ for $n\ge4$. If [Grosu's Conjecture 6](https://arxiv.org/pdf/1508.04272) $\Gamma_5(n)=G_5(n)$ fails, the first failure satisfies
$$
 n\le \binom{2^{1024}+2}{3}.
$$
The implication concerns the first failure. It does not establish equality at all larger sizes without checking the smaller ones.

**Reading guide.** Sections 1–5 estimate the two arms at one cut. Use (6) at the start of Section 7 and then Section 8 to recover the missing cost. Section 9 makes the constants explicit. Section 6 and the part of Section 7 from (7) onwards give independent refinements and are optional.

**Verification.** Lean checks the cut lemmas, the reinsertion of the smallest disk in Section 8 (`lift_smallest`) and the corresponding cost comparison (`residual_price`). The full theorem is a manuscript proof. Run `python checks/verify-grosu-switch.py` to sample the supporting lines, weights, three-peg gathering costs and constants.

Assume a first failure at $n$ with a shortest essential path of length $D<G_5(n)$. We use the definitions and small cases of the [earlier note](grosu-cut.md). The known construction gives $\Gamma_5\le G_5$. We need only consider $L\ge 2^{1024}$, so the finite certificates at small sizes are not assumptions of this argument. We have $H_5(w)=F_5(w)$ for $w<n$ by the [same-size inequality](README.md#essential-paths-at-the-same-disk-count). Write
$$
 T_i=\binom{i+2}3,\quad U_i=\binom{i+1}2,\quad
 T_L<n\le T_{L+1},\quad W=U_L,\quad W'=U_{L-1},\quad \lambda=2^{L-2}.
$$
Here $\Theta_p(w)=(F_p(w)+1)/2$ for $w\ge1$ and $e_p(w)=\Theta_p(w+1)-1$. The latter is the minimum cost of clearing a tower from its peg and one other peg, whenever the tower distance on $w+1$ disks is exact. Reversal and reflection about a move of the new bottom disk give the lower bound. The FS construction gives the upper bound. From a tower, moving all $w$ disks costs at least $\Theta_p(w)$ by stopping at the first move of its bottom disk.

## 1. A bound at every cut

Take any proper cut. If the two pieces move $a,b$ distinct disks, then $a,b<n$ by shortest length. Projection and induction give $D\ge G_5(a)+G_5(b)$. Use the supporting line of slope $\lambda/2$ through $T_{L-1}$ on each piece. The sum of these two lines is
$$
 G_5(n)+2+\frac{\lambda}{2}\big(2W'+2-(2n-a-b)\big).
$$
Consequently at least $2W'+3=L(L-1)+3$ disks move on just one side. If the smallest $r$ move on both sides, **$k=n-r\ge 2W'+3$**. This excludes the previous numerical family $k=U_L+1$ already for $L\ge5$. Lean checks these implications in `exclusive_lower`, `exclusive_upper` and `large_group_lower`. The rest of the proof is at manuscript level, with the additional Lean lemmas noted above.

## 2. Choosing both blocked pegs at this cut

Maximize $r$ as in the earlier note. It is less than $n$ by minimality of the length. If $r=0$, inequality (1) of the earlier note gives $D\ge1+G_4(\lceil(n-1)/2\rceil)$. This exceeds $G_5(n)$ since $(n-1)/2\ge T_L/2>U_{L+2\lceil\log_2 L\rceil}$ at these levels, by the initial estimates of Section 9. Hence $1\le r<n$. Among disks $1,\ldots,r$ let $A$ be the latest first move and $B$ the earliest last move, with $A<B$. Disk $b=r+1$ cannot move on both sides of any cut after move $A$ and before move $B$. Up to reversing time there are two possibilities.

* $\epsilon=0$. Disk $b$ finishes before $A$. Cut just after $A$. The disk moved at $A$ was stationary on $P$ until then. Disk $b$ is now fixed on a different peg $Q$, since it moved while $P$ was blocked.
* $\epsilon=1$. Disk $b$ moves just once between $A$ and $B$, from $P$ to $Q$. Set this move aside and take the two remaining pieces. The small disks are clear of $P,Q$ at the cut.

Read both pieces outwards, reversing the first. Call them arms. Set $R=r+\epsilon$. In each arm let $S_i$ count moves of the $r$ small disks and $M_i$ moves above rank $R$. Thus $D=\epsilon+S_1+S_2+M_1+M_2$. The disks above $R$ start the arms in the same positions. Those moving on the first arm avoid $P$, and those moving on the second avoid $Q$. This includes the case $\epsilon=0$ because the reversed move $A$ is the first move of the first arm. Each arm moves all $r$ small disks.

Partition the disks above $R$ into $X,Y,Z$ moving on the first arm only, second arm only and both, of sizes $x,y,z$. At the cut $X$ is on $Q$ and the three remaining pegs, called exterior pegs. Similarly $Y$ is on $P$ and the exterior pegs. No exterior peg holds both an $X$ and a $Y$, since the smaller would block the larger throughout its active arm. All $Z$ are exterior.

Applying the two supporting lines to the arms gives $x+y+2\epsilon\ge2W'+3$. Also $G_4(x+z),G_4(y+z)\le D<G_5(T_{L+1})$, so $x+z,y+z\le W+O(L\log L)$ by the triangular formula. Thus
$$
 x,y=W+O(L\log L),\qquad z=O(L\log L),\qquad R=n-W-W'+O(L\log L).
$$

## 3. Four-peg cost when the blocked peg changes

Use three supporting lines of slope $\lambda$ for $F_5,G_4,\Theta_4$ respectively, through $T_{L-2},U_L,U_{L-1}$. We reuse $A$ for the first line now that the cut has been chosen.
$$
 A(R)=F_5(T_{L-2})+\lambda(R-T_{L-2}),\quad
 \mathcal P(u)=2+\lambda(u-W+L-1),\quad
 \mathcal Q(v)=1+\lambda(v-W'+L-2).
$$
Substitution gives **$A(R)+\mathcal P(u)+\mathcal Q(v)=G_5(n)$** whenever $R+u+v=n$. In particular the split of the last two arguments does not matter.

For $x,y\ge3$, we claim
$$
 M_1+M_2\ \ge\ \mathcal P(x+z)+\mathcal Q(y)-E,\qquad
 E\le 2^z-1-z. \tag{1}
$$
We can take $E=0$ for $z\ge L-1$, since $G_4(x+z)+G_4(y+z)$ suffices by $\mathcal Q(v)-\mathcal P(v)=(L-1)\lambda-1$. If all of $Y$ starts on $P$, use $\Theta_4(y)$ for that tower and $G_4(x+z)$ on the first arm. The same works with the arms interchanged.

Otherwise write $f$ for the smallest exterior disk in $X\cup Y$, say in $X$ on peg $I$. Let $g$ be the smallest exterior $Y$, on peg $T$, and $J$ the remaining exterior peg. Split $Y$ at $f$. The $s$ smaller disks start as a tower on $P$ and the $h=y-s\ge1$ larger disks move on $P,J,T$, since $f$ stays on $I$.

**A one-arm estimate.** The moves of $Y$ alone cost at least $\Theta_4(y-1)+1$. If $h=1$ use the small tower and one more move. For $h\ge2$ project to the $h$ large disks and group maximal runs of the same unordered edge. Each run moves just one disk, with all others on the third peg. Replace an even run by one move and swap its two peg names throughout the rest of this projection. Odd runs can also be replaced by one move. This preserves all disk visits and changes of edge. Thus the number of runs is at least $\Gamma_3(h)=1+2^{h-2}$ by [Grosu](https://arxiv.org/pdf/1508.04272).

At the first event in each run the $s$ disks are on $I$ and the unused peg of $P,J,T$. Consecutive unused pegs differ. If the first is $P$, skip it. We have at least $2^{h-2}$ successive events starting with an unused peg different from $P$. Use them to evacuate a tower of $s+h-2$ disks. Put $h-2$ new disks under the $s$ on $P$ and play their ordinary three-peg transfer at the first $2^{h-2}-1$ events. At the first event choose the destination of this transfer to fit its first move. After each event we can exchange the two empty peg names for the future **small** path, so the next unused peg fits the next edge. The last event leaves the small disks clear of $P$ and one other peg, choosing the unused peg to be the transfer destination. This is possible because the last move ends on that destination. When $h=2$ just use the first selected event. Hence the small cost plus $2^{h-2}-1$ is at least $e_4(y-2)$. Adding the cost of the large disks proves the estimate. This is the [repeated evacuation argument](../psi-four-repeated.md).

If any $Z$ is larger than $f$, include one such disk with $Y$ in this estimate. It too avoids $I$ and $Q$, and the result already exceeds $\Theta_4(y)$. Hence assume **every $Z$ is smaller than $f$**. If $J$ holds an $X$ smaller than $g$, all $Y$ at least as large as $g$ are restricted to $P,T$. Only one can move on two pegs, so this is $g$ alone. Its move from $T$ to $P$ clears both pegs of the remaining $y-1$ disks, initially on $P$. This gives $\Theta_4(y)$.

In the remaining case let $H$ be the cost of gathering the central $Z$ onto $I$ using only $I,J,T$. Then $H\le2^z-1$ by recursion on the largest disk. Reverse the first arm projected to $X\cup Z$. Keep $g$ on $T$ throughout, as it was there originally. At the cut gather $Z$ on $I$ and move $g$ from $T$ to $J$. This is legal since $J$ has no smaller $X$ and all exterior $X$ are larger than $Z$. This four-peg path moves $x+z+1$ disks. If $N_2$ counts the moves of $Z$ on the second arm, we have
$$
 M_1\ge G_4(x+z+1)-H-1,\qquad M_2\ge\Theta_4(y-1)+1+N_2.
$$
The extra unit of argument in the first price cancels the missing unit in the second. Thus (1) holds with **$E=\max(0,H-N_2)$**, at most $2^z-1-z$. In particular $z=0,1$ incur no loss.

## 4. Replacing a shortfall on one arm

We justify using the price $A(R)$ even if the small disks have no tower at the cut. Throughout this section take $L$ sufficiently large. For one arm abbreviate its blocked peg as $P$, its other special peg as $Q$, and put
$$
 A_0=(A(R)+1)/2-\epsilon,\quad S=S_i,\quad d=A_0-S,\quad \mu=\lambda/2.
$$
If $d>0$, we can adjoin $j\ge1$ new disks to this arm on its four available pegs. They are smaller than every disk above $R$, start as a tower on $Q$ and all move. The cost $C$ of their moves satisfies
$$
 d+C\le \lambda j-\lambda/4. \tag{2}
$$
No other large moves are changed. The new disks can be left fixed on the opposite arm since $Q$ is blocked there. If $d\le0$ simply put $j=C=0$.

**Marks.** At every large move some small disk is outside $P$. Otherwise, if $\epsilon=0$, follow the path toward a move of the small bottom to charge $\Theta_5(r)\ge A_0$. If $\epsilon=1$, follow it to the central cut to charge $e_5(r)\ge A_0$. Both contradict $d>0$.

Mark the first large move and choose a peg outside $P$ occupied by a small disk whose next use by a large move is latest, allowing infinity. Mark that next use and choose again. At each mark keep the new tower on the chosen peg until just before the next mark. Initial placement from $Q$, changes and one optional transfer to ensure every new disk moves cost at most $(m+2)F_4(j)$ for $m$ marks. Between consecutive marks every small disk that was outside $P$ at the former mark moves, since its peg is used by the end of the interval.

Put $t=T_{L-\lceil6\log_2 L\rceil}<r$ and $B=3F_5(t)=o(\lambda)$. The ratio $D/G_5(t)$ is polynomially bounded in $L$. At a mark let $i$ count earlier small moves and $y_0$ count small disks of rank above $t$ outside $P$. Delete these $y_0$ disks and [gather](../bottom-size.md) the first $t$ on $P$ in at most $B$ moves, using the two empty pegs at the event. Reverse this gathering and follow the retained path toward a move of the retained bottom for $\epsilon=0$, or toward the central cut for $\epsilon=1$. This costs at least $\Theta_5(R-y_0)-\epsilon\ge A_0-\mu y_0$, including preparation. If only $t$ remain, $B$ already covers the bound. Thus
$$
 \mu y_0\ge d+\min(i,S-i)-B. \tag{3}
$$
Until the next mark either one of these $y_0$ uses $P$, forcing all $t$ smaller disks to move, or they all move on four pegs. The first alternative costs at least $G_5(t)$, the second at least $G_4(y_0)$.

**Large deficits.** All asymptotic implications can be read along an arbitrary sequence with $L\to\infty$. First $d=O(\lambda L\log L)$. Otherwise pass to a subsequence with $d/(\lambda L\log L)\to\infty$. At every mark $y_0/(L\log L)\to\infty$ uniformly. Take $j=\lceil cL\log_2 L\rceil$ with fixed $c$ large enough that the original number of active large disks plus $j$ is at least $U_{L+\lceil3\log_2 L\rceil}$ by Section 2. The number of marks is bounded by
$$
 1+D/G_5(t)+D/G_4(\min y_0).
$$
Multiplying by $F_4(j)$ gives $o(\lambda)$ since $\log_2 F_4(w)=\sqrt{2w}+O(\log(w+2))$ and $D=O(\lambda L^2)$. Yet the augmented four-peg essential path costs more than $D+\lambda$ by the triangular formula. This is impossible.

For a sharper count, divide each half of the small-move clock into bands of width $\mu$ measured from the nearer end. There are $O(L^2)$ bands. Discard from the count the last mark, gaps crossing a boundary (at most one per boundary), and gaps costing at least $G_5(t)$. These account for only polynomially many marks. In band $h$ starting at distance $h\mu$, the remaining gaps cost at least $G_4(\max(1,\lfloor d/\mu\rfloor+h-1))$ since every gap costs at least one small move. Hence their count is at most
$$
 2\mu\sum_{h\ge0}\frac{1}{G_4(\max(1,\lfloor d/\mu\rfloor+h-1))}.
$$
For $d/\lambda\to\infty$ take $j=\lfloor3d/(2\lambda)\rfloor$. Then $j=O(L\log L)$, so polynomially many placements cost $o(\lambda)$. The sum times $F_4(j)$ tends to zero, since the tail from $w$ is at most a polynomial in $w+1$ times $2^{-\sqrt{2w}}$ by grouping triangular levels, and $j/w\to3/4$. Thus $C=o(\lambda)$ and (2) follows.

**Bounded deficits.** It remains to consider a subsequence $0<d/\lambda\le D_0$. Fix an integer $J_0>4D_0+8$ and put $U=J_0(1+F_4(J_0))$. This covers the cost of joining any board of at most $J_0$ new disks to a specified tower or conversely by recursion. Designate those marks with $\min(i,S-i)\le c\lambda$ and at most $K$ small disks outside $P$ in total. Choose fixed $c$ large and then $K$ large. The number of undesignated marks times $U$ is at most $\lambda/32$ for sufficiently large $L$. Indeed the band sum starting at $\lfloor2c\rfloor-1$ has arbitrarily small tail. Near either end each undesignated gap costs at least $K$ by the mark rule, apart from a bounded number crossing the boundaries. If no mark is designated use $j=J_0$ directly.

All designated marks are near the same end. In the case $\epsilon=1$ none can be near the central cut, since projecting the pile on $P$ toward the cut costs at least $e_5(r-K)\gg c\lambda$. Here and below $A_0$ has order $L^2\lambda$ and $\Theta_5(R-O(1))/A_0\to1$ by Section 2. For $\epsilon=0$, if there are marks near both ends, their piles on $P$ share at least $r-2K$ disks. Their common bottom cannot move in either short end piece. It must move in between, charging at least $2\Theta_5(r-2K)-1$ by following these disks from both marks, more than $S$.

Read from that end toward the long part of the arm, keeping the original marked events. Between the first and last designated marks let $q$ be the largest small rank using $P$ (zero if none). Small disks above $q$ outside $P$ form a fixed set $Y_*$ of size $y_*\le K$ there. If $q>0$, bracket a move of $q$ at $P$ by consecutive designated marks. On each side at least $\max(0,q-1-K)$ smaller disks start on $P$ when followed toward this move. Projecting each side separately charges the disks up to rank $q$ at least
$$
 B'=2e_5(\max(0,q-1-K))=F_5(\max(1,q-K))-1.
$$
For $q=0$ set $B'=0$. Since $B'\le c\lambda$, we have $q<r-K-1$ for large $L$. At the last designated mark gather the first $q$ onto $P$ for $B_q$ using the [two-empty-peg estimate](general-peg-essential.md#gathering-with-two-empty-pegs). Uniformly $B_q\le B'+o(\lambda)$, since $B_q\le(1+o(1))F_5(q)$ for growing $q$, $K$ is fixed and bounded $q$ costs $O(1)$.

Delete $Y_*$. The retained pile excluding the first $q$ has a bottom which for $\epsilon=0$ must move toward the long part, as the short end including the interval costs at most $c\lambda$ and the assembled tower needs $\Theta_5(r-y_*)$. For $\epsilon=1$ follow the long part to the central cut. The cost beyond the last designated mark is at least $A_0-\mu y_*-B_q$. Subtract this and $B'$ from $S$. The number $N_*$ of moves of $Y_*$ in the designated interval satisfies
$$
 N_*\le\mu y_*-d+o(\lambda).
$$

For $y_*>0$ take the $j=\min(J_0,y_*)$ cheapest of these disks, reproducing their actual moves and positions inside that interval on four pegs. Outside it use ordinary tower placements. The two joins and a transfer ensuring all disks move cost $O(U)$ extra, even if the interval is read in reverse. Thus
$$
 C\le jN_*/y_*+\lambda/32+o(\lambda).
$$
If $j=y_*$ the $d$ cancels, and otherwise $j=J_0>4D_0+8$. Both give (2).

If $y_*=0$, the total number of small moves inside the interval beyond $B'$ is $o(\lambda)$ and $d=o(\lambda)$. Here $q>0$ since otherwise all small disks would be on $P$. Outside the pair of consecutive designated marks bracketing the move of $q$, every further designated gap uses at least one of those extra moves. Inside that pair there are only undesignated marks besides the endpoints. Thus $j=1$ with ordinary placements suffices. This proves (2) by the two subsequence alternatives.

## 5. What remains

Apply (1) to the augmented arms. Their extra disks start on $Q,P$ respectively, so they do not affect $Z$, $H$, $N_2$ or the order of exterior exclusive disks. Let $\sigma_i=\lambda j_i-C_i-d_i\ge0$. Since $2A_0+\epsilon=A(R)+1-\epsilon$,
$$
 D\ge G_5(n)+1-\epsilon+\sigma_1+\sigma_2-E. \tag{4}
$$
Thus a sufficiently large first failure requires **$2\le z\le L-2$**, all shared large disks smaller than $f$, and $H>N_2$. A deficient arm in (2) even forces $2^z-1-z>\lambda/4$. Section 8 resolves the loss that remains in (4).

## 6. How large must the shared disks be?

Include the virtual disks of Section 4 when applying this test. They start on the special pegs, and we count them as smaller than every member of $Z$. For a nonempty subset $B\subseteq Z$ let $b=|B|$ and let $v$ count disks of the augmented $Y$ smaller than $\max B$. All $v$ start on $P$. Write $C_B$ for any cost of going on four pegs from a tower of these $v+b$ disks on $P$ to their central arrangement.

Prepend that path to the second arm projected to the augmented $Y$ and $B$. The larger disks stay in their original places during preparation. In this new arm the $b$ disks also start on $P$ and are smaller than $f$. Thus the one-arm estimate in Section 3 applies with $y$ increased by $b$ in addition to the virtual disks. All omitted $z-b$ shared disks still cost one move each on the original second arm. Use the unmodified first-arm estimate with the cost $H$. A first failure requires
$$
 C_B > b\lambda-H+z-b+1-\epsilon+\sigma_1+\sigma_2. \tag{5}
$$
In particular the following restrictions hold.

* For one disk take $C_B=F_4(v+1)$. Evacuate the $v$ smaller disks, move the selected one to its prescribed peg, then undo the evacuation. If $z\le L-3$, then $F_4(v+1)>\lambda/2$ for **every** shared disk.
* For any two disks the central board on those $v+2$ disks occupies at most three pegs. Hence $C_B\le3F_4(v+2)$ by [the gathering construction](../bottom-size.md). As $H\le\lambda-1$, necessarily $3F_4(v+2)>\lambda$ even for $z=L-2$. Thus **all except possibly the smallest shared disk** are larger than $W-O(L\log L)$ disks of the augmented $Y$. Indeed for $a=L-\lceil\log_2 L\rceil-5$, $3F_4(U_a)<\lambda$ for sufficiently large $L$.
* More generally among the $j$ smallest shared disks some $b=\lceil j/3\rceil$ lie on one peg. Apply (5) to those $b$ with $C_B\le3F_4(v+b)$. If $j\ge cL$ for a fixed $c>0$, then $3F_4(v+b)>(b-1)\lambda$, so $v\ge W-O_c(L)$ by the triangular formula.

These rank conditions restrict the location of a potential loss. The argument still needs to recover $H-N_2$ when it is positive and even the second smallest shared disk has many smaller disks on $P$.

## 7. Two shared disks are impossible

Write $v=y+j_2-1$, so the augmented right exclusive group has $v+1$ disks. Include its virtual disks in $Y$ for the rest of this section, and write $M'_2=M_2+C_2$. Indeed $M'_1+M'_2<\mathcal P(x+z+j_1)+\mathcal Q(y+j_2)$ by (2) and the definition of the two slacks, where $M'_1=M_1+C_1$. In the remaining case of Section 3, subtract $M'_1\ge\mathcal P(x+z+j_1+1)-H-1$ and move one unit of argument from the second price to the first. We get
$$
 M'_2 < \mathcal Q(v)+1+H \le \Theta_4(v)+1+H. \tag{6}
$$
The second-arm estimate gives $M'_2\ge\Theta_4(v)+1+N_2$. Thus $N_2<H$ and the excess of $\Theta_4(v)$ above its support is less than $H-N_2<\lambda$. One step above $U_L$ already gives excess $\lambda$. Below $U_{L-1}$ the first two steps each give excess $\lambda/2$. In particular $U_{L-1}\le v\le U_L$ when $2\le z\le L-3$.

We prove a more general necessary condition. If
$$
 2\le z\le L-3,\qquad 2(U_{z+2}+z+1)\le L-2, \tag{7}
$$
then some member of $Z$ must **enter $P$ and subsequently leave it** on the second arm. For $z=2$ this is impossible since $2\le N_2<H\le3$ allows just one move per disk. So a sufficiently large first failure requires **$3\le z\le L-2$**.

Suppose no such departure occurs. Keep $s,h$ from Section 3, now with $s+h=v+1$. Call the $h$ larger members of $Y$ the high disks. Until any high move incident to $P$, no shared disk has yet entered $P$, since it would still be there and is smaller than every high disk. Through the last high move incident to $P$, no high move can use the edge $JT$ either. At such a move all shared disks would have gathered on $I$ using just $I,J,T$, contradicting $N_2<H$.

If a high move uses $P$, then the high sequence starts with an edge incident to $P$. Up to the last such edge it can only switch between $PJ$ and $PT$. Each switch costs a shared move. Indeed the shared disks are on $I$ and the unused peg, and never all on $I$. After this there is at most one run of $JT$. Thus for $h\ge2$,
$$
 1+2^{h-2}\le m\le N_2+2\le 2^z,
$$
where $m$ is the run count. In particular $h\le z+1$. The case $h=1$ with a move incident to $P$ costs at least $e_4(s)+1=\Theta_4(v+1)$ on $Y$ alone, sufficient by the support at $v+1$.

For $h\ge2$ the first unused peg is different from $P$. Section 3 needs only the first $2^{h-2}$ runs to charge the low disks, leaving at least one further change of unused peg. At the last event used in that charge, let $w$ low disks be outside $I$. All $w$ must move before or at the extra change. These moves are disjoint from the charged low moves and the high moves. By (6) they cost less than $H$, so $G_4(w)<2^z$ and $w<U_{z+2}$.

If no high move uses $P$, only $JT$ is available and $h=1$. At its first move at least one shared disk is already on $P$. Otherwise the shared disks have gathered on $I$ using only the three exterior pegs. At entry of that shared disk all $s$ low disks have already moved. Those smaller than the entering disk had to clear $P$. Those larger had to move before being permanently blocked there. At the first move of the low bottom, all low disks are off $P$ just after the move. This costs at least $\Theta_4(s)=\Theta_4(v)$. The $w$ of them then outside $I$ must move again by the first high move, since they are on $J,T$. Again (6) gives $w<U_{z+2}$.

In both cases $s-w$ low disks, originally on $P$, have formed a tower on $I$. This alone contradicts (6). In fact $s=v+1-h$, $h\le z+1$, and
$$
 F_4(s-w)\ge F_4(v)-(w+h-1)2^{L-1}>\Theta_4(v)+1+H
$$
by (7), $F_4(v)\ge1+(L-2)2^{L-1}$ and $H\le2^{L-3}-1$. This proves the condition. In particular $z=2$ is excluded as soon as Section 4 applies and $L\ge28$. The lower threshold for Section 4 has not been made explicit.

This leaves open both a temporary visit to $P$ when (7) holds, and the larger values of $z$ beyond (7).

## 8. A weighted estimate leaves only $z=L-2$

Here we use the [four-peg repeated clearing inequality](../psi-four-repeated.md), including the one-clearing estimate for arbitrary starting boards. Write $d=L-2$, $\lambda=2^d$, and use **zero-based ranks within a projection** in this section. Set
$$
 w_a(i)=2^{\min(a,\max\{j:U_j\le i\})},\qquad
 W_a(E)=\sum_{i\in E}w_a(i),\quad [k]=\{0,\ldots,k-1\},
$$
$$
 P_a(E)=(1-a)2^a-1+W_a(E),\qquad
 C_M(d)=\min_{j\ge0}\{M(2^j-1)-j\lambda\}.
$$
Clearing a peg holding $E$ and one more peg costs at least $P_a(E)$ for every $a$. Starting on two pegs with a fixed common peg and with $B$ on the other one, $M$ successive changes of the other allowed peg cost at least $W_d(B)+C_M(d)$. At each change the common peg and just one other are allowed. The two empty names can be exchanged for the future at each event to fit the alternating convention.

### A tower and up to two additional disks

Start with $b$ ordinary disks on $P$ and $q\in\{1,2\}$ additional disks elsewhere, ordered arbitrarily among them. Stop at a board supported on $I$ and one other peg, with $I\ne P$. Write $A$ for those now on $I$ and $B$ for the rest. Assume each additional disk now on $I$ visited $P$ earlier. If this path costs $D_0$, then
$$
 D_0+W_d(B)\ge W_d([b+q])-q\lambda/2. \tag{8}
$$

This is immediate if $A$ is empty. Otherwise let $m$ be the largest member of $A$, with $k$ ordinary and $t$ additional disks smaller than it. Disk $m$ has been on $P$. At a move touching $P$ before its final arrival on $I$, or at that very arrival if it comes from $P$, the smaller disks clear two pegs including $P$. Charge from the beginning up to just before this move. Charge backwards from the end to just after the final arrival, when two pegs including $I$ are clear of the smaller disks. These charges are disjoint and leave at least one move of $m$.

Take $a=\min(d,\max\{j:U_j\le k+1\}-1)$ and $c=2^a$. Initially the $k$ ordinary ranks below $m$ have weight at least $W_a([k])$. At the end the weight of the ranks on $I$ below $m$, plus the weight on the other peg below $m$, is $W_a([k+t])=W_a([k])+tc$. The one-clearing inequalities, and $W_d\ge W_a$ on the other peg, give
$$
 D_0+W_d(B)\ge 2P_a([k])+1+tc+W_d([b+q])-W_d([k+t+1]).
$$
Here $2P_a([k])+1\ge W_d([k+1])$. Up to $k+1=U_{d+1}$ the uncapped optimal support gives $F_4(k+1)$, with the two adjacent choices agreeing at a boundary. Beyond that point the left side grows by $2\lambda$ per disk and the right by $\lambda$. Finally
$$
 W_d([k+t+1])-W_d([k+1])\le t(c+\lambda/2).
$$
If $k+1\ge U_d$, then $c\ge\lambda/2$. If $k+1\le U_d-2$, the next two weights are at most $\lambda/2$. At $k+1=U_d-1$ they are $\lambda/2,\lambda$, with $c=\lambda/4$. This proves (8).

### Applying (8) at the first high move

Continue with the augmented right arm and the notation $s+h=v+1$ of Section 7. First let $h\ge2$. At the first high move the $s$ low disks and the shared disks are on $I$ and the unused peg. Select one or two shared disks, each either on the unused peg or having visited $P$ before the move. At least one is available. Otherwise all shared disks have collected on $I$ using only $I,J,T$, contrary to $N_2<H$.

Apply (8) to the $s$ low disks and the $q$ selected ones up to this event. After the event use the repeated clearing bound for the next $M=2^{h-2}$ changes of unused peg, guaranteed by the three-peg run count. These costs involve only the low and selected disks. Adding the high moves and at least one move per omitted shared disk gives
$$
 M'_2\ge W_d([s+q])-q\lambda/2+C_M(d)+M+1+z-q.
$$
The elementary inequalities
$$
 W_d([u])\ge1+\lambda(u-U_d+d-1),\qquad
 C_M(d)+M\ge \lambda(1+h-L)
$$
follow by summing weights and by $2^j\ge1+j$ for every integer $j$, respectively. Hence
$$
 M'_2\ge\mathcal Q(v)+1+q\lambda/2+z-q. \tag{9}
$$

For $h=1$, a high move incident to $P$ already gives $\Theta_4(v+1)$ on $Y$. Otherwise use the first high move on $JT$. If the bottom of the $s=v$ low disks has not moved yet, omit that bottom and apply (8) with $b=s-1$ to the board on $I,P$ at this event. All selected disks are smaller than that bottom because they are on $P$ or have visited it. The later first move of the bottom gives one clearing of $P$ and one other peg, so use $P_d(B)$ and count the bottom move and the high move separately. Substitution again gives (9).

If the low bottom has already moved, consider its first move. For a move from $P$ to $J$ or $T$, the other $s-1$ disks first clear $P$ and the destination, and then clear $J,T$ at the high move. These two events have common allowed peg $I$ and different other allowed pegs. As in Section 3, one virtual disk underneath the $s-1$ gives a clearing of a tower of $s$ disks, so $Y$ costs at least $e_4(s)+1=\Theta_4(s+1)$. If that first move is to $I$, the other $s-1$ disks are then on $J,T$ and all move again before the high move. Thus $Y$ costs at least $\Theta_4(s)+G_4(s-1)+1$. This suffices since (6) forces $s=v\ge U_{L-1}-1$ and $G_4(s-1)>\lambda$ for large $L$.

### Residual case

By (6) and (9), $H>q\lambda/2+z-q$. Thus $z\le L-3$ is impossible, and so is the availability of two selected disks. Together with Section 3 this leaves only
$$
 \boxed{z=L-2,\qquad H>\lambda/2+z-1.}
$$
At the first high move **exactly one** shared disk is off $I$ or has visited $P$. The other $z-1$ are on $I$ and have not used $P$. In fact each is larger than every low disk then on $I$ in the projection of (8). If one were smaller than a low disk on $I$, select it as well. The proof of (8) requires only that the largest member of $A$ has visited $P$, which still holds. This would give (9) with $q=2$.

### Recovering the last half of the price

In the residual case write $u$ for the unique selected disk. The set $A$ in (8) cannot be empty. Also $u$ cannot be on the other peg and larger than every disk of $A$. In either situation the proof of (8) loses nothing, since there is no additional disk below $m$ ($t=0$), or the full weight is already on the other peg. This would replace $q\lambda/2$ in (9) by $\lambda$, contradicting (6).

Thus $u$ is either the largest disk $m$ of $A$ or is smaller than $m$. **Every other shared disk is larger than $m$.** Otherwise we could select that disk too, since $m$ would still be the largest member of $A$ and has visited $P$. Hence $u$ is the smallest shared disk.

Let $H'$ be the three-peg cost of gathering the other $z-1$ shared disks on $I$ from the central board. They have actually done so by the first high move without using $P$. Their moves were omitted from all the projections leading to (9). Replace the term $z-1$ there by $H'$. On the other hand, reinserting the smallest disk into a path of length $H'$ costs at most one move before each step to put it on the unused peg and one move at the end. Therefore
$$
 H\le 2H'+1\le H'+2^{z-1}=H'+\lambda/2.
$$
Now (9) gives $M'_2\ge\mathcal Q(v)+1+\lambda/2+H'\ge\mathcal Q(v)+1+H$, in direct contradiction to (6).

Consequently no first failure is possible at sufficiently large levels. This is a finite reduction for the five-peg essential path conjecture, conditional only on the lower bounds and constructions proved in the referenced arguments. Only the notation and (6) are needed from Section 7.

## 9. An explicit, conservative cutoff

The following constants make the “sufficiently large” in Section 4 quantitative. Put
$$
 L_0=2^{1024},\qquad L\ge L_0,\qquad \ell=\lceil\log_2 L\rceil.
$$
We show that Section 4 applies uniformly. This gives the following manuscript bound on the first failure, if one exists.
$$
 \boxed{\displaystyle n\le T_{L_0}=\binom{2^{1024}+2}{3}.}
$$
The constant was chosen for ease of checking. The resulting search is far beyond a practical enumeration.

**Initial estimates.** Use $t=T_{L-6\ell}$ in place of the rounded choice in Section 4. Throughout, $\ell\le\sqrt L$ and $2^\ell<2L$.
The identities $F_5(T_i)=2^i(1+\binom i2)-1$ and $F_4(U_i)=1+(i-1)2^i$ give
$$
 D<2\lambda L^2,\quad G_4(U_{L+2\ell})>2\lambda L^2+\lambda,\quad
 3F_5(t)\le\lambda/L^3,\quad G_5(t)\ge\lambda/(2L)^6.
$$
In particular $x+z,y+z<W+3L\ell$. Since $x+y\ge2W'+1$, each is greater than $W-5L\ell$, as are $x,y$. With $R=n-x-y-z$ this gives $R\ge T_{L-2}-10L\ell$, $r>T_{L-3}>t$ and $A_0\ge\lambda L^2/8$. The charge for two separated designated marks on opposite ends in Section 4 follows already from $\Theta_5(r-2K)\ge A_0-K\lambda$ when $\epsilon=0$. For $\epsilon=1$ use $e_5(r-K)\ge A_0-K\lambda/2$.

**Counting the marks.** Let $\Delta=d/\lambda>0$ in the notation of Section 4. At most $L^{10}$ marks and extra placements are outside its band sum. Indeed there are at most $8L^2+4$ boundaries, $D/G_5(t)\le128L^8$ expensive gaps and a constant number of endpoints. For $w\ge6$ and $j\ge1$,
$$
 \sum_{i\ge w}1/G_4(i)\le64\cdot2^{-\sqrt{2w}},\qquad
 F_4(j)\le4j\,2^{\sqrt{2j}}.
$$
For the first inequality, take $U_a\le w<U_{a+1}$. Each level $b\ge a\ge3$ contributes at most $8\cdot2^{-b}$ and $\sqrt{2w}<a+2$. The second follows directly from the increments.

If $\Delta\ge2^{14}$ take $j=\min(\lfloor3\Delta/2\rfloor,\lfloor L^2/32\rfloor)$. Then $F_4(j)\le2^{L/3}$. The exceptional placements cost at most $\lambda/256$ since $L^{10}2^{L/3}\le\lambda/256$. For the others the bound on cost divided by $\lambda$ is at most
$$
 384\Delta\,2^{\sqrt{3\Delta}-\sqrt{4\Delta-4}}
 \le 768\Delta\,2^{-\sqrt{\Delta}/4}<1/256.
$$
Here the band sum starts at $\lfloor2\Delta\rfloor-1$ and the last expression decreases from $\Delta=2^{14}$ onwards. If the cap on $j$ is reached, the augmented number of active large disks is at least $W-5L\ell+\lfloor L^2/32\rfloor>U_{L+2\ell}$. This contradicts the initial four-peg bound, since $C<\lambda$. Otherwise $j-\Delta\ge\Delta/2-1$, giving (2).

For $0<\Delta<2^{14}$ use
$$
 J_0=2^{17},\qquad U=J_0(1+F_4(J_0))\le2^{600},\qquad c=2^{24},\qquad K=2^{768}.
$$
The placement and joining costs outside the selected interval, including a bounded number of extra transfers, are at most
$$
 U\left(L^{10}+64\lambda\,2^{-\sqrt{2(2c-2)}}+2c\lambda/K+20\right)<\lambda/32.
$$
The three terms before the constant cover the exceptional gaps, the far bands, and the two near ends, respectively. Crossing one of the two end boundaries adds at most two more exceptions, included in the constant. This also covers the undesignated marks between consecutive designated ones in the $y_*=0$ case.

**Gathering at the selected mark.** We verify the only remaining approximation needed in Section 4,
$$
 B_q\le B'+\lambda/128,\qquad B'\le c\lambda.
$$
For $q\le t$ use $3F_5(t)$. Otherwise use $F_5(T_{L-3})>c\lambda+1$, giving $q\le T_{L-3}+K<r-K-1$.

Write $T_j<q\le T_{j+1}$. We have $j\ge L-6\ell$, $q-K\ge T_{j-1}$ and $F_5(q-K)\le c\lambda+1$. Thus $2^j\le 16c\lambda/L^2$, using $1+\binom{j-1}2\ge L^2/4$. This gives
$$
 F_5(q)\le B'+1+16c\lambda K/L^2.
$$
For the gathering bound, at any current size $w>t$ remove $k=U_{L-8\ell}$ disks from the recurrence, leaving $w-k$. Choose a vacant peg distinct from the target, gather the smallest $w-k$ there, gather the remaining $k$ onto the target with four pegs, and transfer the smaller tower. The four-peg board uses at most three pegs. Thus
$$
 B_w\le B_{w-k}+F_5(w-k)+3F_4(k).
$$
For $T_i<w\le T_{i+1}$ we have $2F_5(w-U_{i+1})\le F_5(w)$ by the level formula or the FS split. Also $U_{i+1}-k\le10L\ell$ and $i\le j$. Therefore
$$
 2F_5(w-k)-F_5(w)\le20 L\ell\,2^j,\qquad 3F_4(k)\le\lambda/L^5.
$$
There are at most $32\ell$ iterations because $q-t\le 6\ell U_L$ and $k\ge U_L/4$. Subtract $F_5(w)$ from the recurrence and sum. The excess of $B_q$ over $B'$ is at most
$$
 1+16c\lambda K/L^2+\lambda/L^3
 +32\ell(320c\lambda\ell/L+\lambda/L^5)<\lambda/128.
$$
For this last comparison use $\ell^2\le\sqrt L$ for $L\ge2^{1024}$. The same bounds show that the short end plus preparation cannot move the retained bottom, since $2c\lambda+\lambda/128<A_0-\lambda K$.

Now $N_*\le\lambda y_*/2-d+\lambda/128$. For $y_*>0$ the cost satisfies $C\le jN_*/y_*+\lambda/32$. For $y_*=0$ the sum of $d$ and the uncharged small moves in the interval is at most $\lambda/128$, so $j=1$ works. In all cases $d+C\le\lambda j-\lambda/4$. This proves (2) with the claimed cutoff.
