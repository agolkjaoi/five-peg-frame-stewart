# A finite reduction for four successive clearings on five pegs

> The later replay proof establishes both the [essential cost](../../lean/HanoiReplayFiveExact.lean) and the [successive clearing lower bound](../../lean/HanoiReplaySuccessive.lean) in Lean for the full range. This note records the earlier finite reduction.

**Update.** The [short-gap argument](gap-bounds.md) uses this reduction to lower the bound to **1,326 disks**.

[Japanese proof](../r5-cutoff.md) · [Integer checker](../../checks/verify-r5-cutoff.py) · [Common cut](grosu-switch.md) · [Placement estimates](grosu-levels.md)

**Theorem (computer-assisted manuscript).** On five pegs let $R_5(L)$ be the least number of legal moves on $L$ disks with both endpoints free subject to the following requirements. At times $0=t_0\le t_1\le t_2\le t_3=T$, the pairs $(0,4),(0,3),(0,2),(0,1)$ must respectively be empty. Other pegs may be empty, and peg 0 may be used between these times. Take $R_5(0)=0$. If the conjecture

$$
 R_5(L)\ge (F_5(L+4)-7)/4
$$

fails, the **first** failure satisfies $L_0\le5843$. Here $F_p$ is the Frame–Stewart transfer count. The theorem has not been fully formalized in Lean. The calculation below checks inequalities, leaving a finite range of the conjecture open.

## Two constructions

Write $H_p$ for the true tower distance, $\Gamma_p$ for the minimum length of a path moving every disk at least once with free endpoints, and $G(n)=(F_5(n)+9)/4$ for $n\ge4$, with $G(n)=n$ below four. Put $T_j=\binom{j+2}3$ and $U_j=\binom{j+1}2$.

Add four disks larger than all original disks, initially under the original board on pegs 4, 3, 2, 1 in decreasing size order. At each specified time move its disk to 0. Earlier arrivals are larger, so even coincident times work. Each original disk has to leave its starting peg. Thus

$$
 \Gamma_5(L+4)\le R_5(L)+4.
$$

For $N=L_0+4$ this gives $\Gamma_5(N)<G(N)$. Earlier failures of the essential-path conjecture could exist, so its first-failure bound of 1,771 is insufficient. Independently, the [four-peg certificate](through-35.md) gives $\Gamma_5(n)\ge\max(n,2n-10,4n-50)=G(n)$ for $4\le n\le35$. This excludes $L_0\le31$ and is optional for the upper bound.

Suppose $T_\ell<N\le T_{\ell+1}$ with $\ell\ge21$. Then

$$
 H_5(w)=F_5(w)\quad(1\le w\le\min(T_\ell,N-U_\ell-1)). \tag{1}
$$

Choose $2\le k\le\ell$ with $T_{k-1}\le w\le T_k$, set $v=U_{k-1},\,s=k-1$ and $n'=w+U_k=w+v+s+1<N$. The [FS increments](general-peg-propagation.md) give $F_5(n')=2(F_5(w)+F_4(v)+F_3(s))+1$.

Starting from a tower of $a$ disks, clearing its peg and one other costs $(H_p(a+1)-1)/2$. Cut a transfer at the first and last moves of its bottom disk for one inequality. Reflect a clearing about a new bottom move, interchanging the two empty pegs, for the converse. Arrange three groups of $w-1,v-1,s-1$ disks in increasing size order. Gather the first group onto 4 by reversing an optimal five-peg clearing, starting on 1, 2, 3. The second group starts on 1, 2 and similarly gathers onto 3 without using 4. The third group starts on 1 and transfers to 2 using 0, 1, 2. Each later group can wait underneath all earlier groups. The four required events are the start and the three completions, including any empty groups. Thus $R_5(n'-4)\le(H_5(w)+F_4(v)+F_3(s)-3)/2$. A saving at $w$ would violate minimality, proving (1).

## Recovering the essential-path bound from tower distances

We prove that, under (1), $\Gamma_5(n)\ge G(n)$ for $5848\le n\le N$. The induction includes weaker bounds below 5,848. Write $T_l<n\le T_{l+1}$. At $l\ge21$ we need exact towers only through $n-U_{l+1}-1$. This is covered by (1), since for $l<\ell$ it is at most $T_l\le T_{\ell-1}\le N-U_\ell-1$.

The initial table $h_0$ uses $h_0(0)=0,h_0(1)=1$ and the maximum of $n,2n-10,h_0(n-1)$ and $2\min(h_0(n-j),G_4(j))$ at selected $1\le j<n$. Here $G_4(j)=j$ up to two and $(F_4(j)+7)/4$ thereafter. Use [Grosu, Theorem 5 and Lemma 11](https://arxiv.org/pdf/1508.04272), projection, and the fact that two disks moving once cannot use the same unordered peg pair.

Assume $D=\Gamma_5(n)<G(n)$. Apply [the common cut, Section 2](grosu-switch.md) to a shortest essential path. Only shortest length is used to choose the cut. Maximize the initial segment of $r$ disks moving on both sides of some cut. If $r=0$, the smallest disk moves once, giving $D\ge G_4(\lceil(n-1)/2\rceil)>G(n)$ as in [the earlier level estimates](grosu-levels.md). Otherwise, after possible reversal the next disk finishes before the latest first move of the $r$ disks, or moves once between their latest first move and earliest last move. In the first case cut just after that latest first move and set $\epsilon=0$. In the second omit the central move and set $\epsilon=1$. Put $R=r+\epsilon$, $m=n-R$. Each arm read from the center moves all $r$ small disks and has some large move, since otherwise that arm could be dropped. The moving large disks avoid a different fixed peg on each arm.

Write $x,y,z$ for the counts moving only on the first arm, only on the second, and on both among the $m$ large disks. The small and large move counts give $D=S_1+S_2+M_1+M_2+\epsilon$. For a nondecreasing table $h$ already proved at smaller sizes, if $m<b_0$ then

$$
 D\ge C(n,b_0)=\min_{1\le i\le\lfloor(b_0+1)/2\rfloor}
 \{h(n-i)+h(n-(b_0+1-i))\}.
$$

Indeed the two arms move $n-y-\epsilon,n-x-\epsilon$ distinct disks, both strictly below $n$. Their losses sum to at most $b_0+1$, so we may pad to that sum.

For $m\ge b_0$ choose $U_{l+1}+1\le b_0\le l^2-l+1$. Then $R$ is in the tower range (1). Set

$$
 \lambda=2^{l-2},\quad u=1+U_{l-1}+n-T_l,\quad a_l=l^2-2l+3,
 \qquad P_l(m)=3+\lambda(m-a_l).
$$

We have $G(n)=2+\lambda u$. Sections 3 and 8 of [the common-cut proof](grosu-switch.md) give $M_1+M_2\ge P_{l+b}(m)$ for all integers $b\ge0$. This uses only four-peg arguments. If $x\le2$, the support for $G_4(y+z)$ alone suffices because the remaining charge at level $j=l+b$ is $1+2^{j-2}(x-U_{j-1}+j-2)<0$. The case $y\le2$ is symmetric.

Set $A_0=\lambda(u+a_l-m)/2-\epsilon$, $p=A_0/\lambda\le3l^2/4$, and $\delta_i=(A_0-S_i)/\lambda$. Then $2A_0+\epsilon+P_l(m)=G(n)+1-\epsilon$. Allow a slack of $w\lambda$ per arm. For $\delta\le w$ add nothing. Otherwise insert $j$ virtual disks on the available four pegs, starting on the peg blocked on the opposite arm. Require all of them to move, with total cost $C$. It suffices to achieve

$$
 \delta-w+C/\lambda\le (2^b-1)(b_0-a_l)+2^b(j-2b(l-1)-b^2). \tag{2}
$$

The right side is $(P_{l+b}(b_0+j)-P_l(b_0))/\lambda$ and increases weakly on replacing $b_0$ by $m$. For two insertions, use the higher of the two slopes for its own increment first. The remaining increment at that slope covers the other right side since its constant term is nonpositive at $b_0\le l^2-l+1$. Subtracting costs gives $D\ge G(n)+1-\epsilon-2w\lambda$.

## Bounds on placements

We detail the changes to [Sections 2–5 of the placement proof](grosu-levels.md). Use its gathering table $B_5$, with $F_5\le B_5\le2F_5$. Choose $t$ maximal with $B_5(t)\le\beta\lambda$. Mark the first large move and at each mark choose a small-occupied peg outside the blocked peg whose next large use comes latest. Mark that next use, stopping if none exists. If no such peg is occupied the small tower already costs $A_0$ by (1), following it to a bottom move or to the central clearing. The virtual tower waits on the chosen peg. With $M$ gaps the cost is at most $(M+3)F_4(j)$ including a transfer if needed to move every disk.

If $i$ small disks above rank $t$ are outside the blocked peg at a mark, the distance to the nearer end on the small-move clock divided by $\lambda$ is at most $i/2-\delta+\beta$. Delete those $i$ and gather the first $t$ there. Undo the gathering and follow the retained bottom to a move, or go to the central clearing when $\epsilon=1$. The support through $T_{l-2}$ charges at least $A_0-i\lambda/2$ including preparation. Every outsider must move by the next mark. If one of the $i$ touches the blocked peg, all $t$ smaller disks move. Otherwise the $i$ move on four pegs. Thus a gap costs at least $g_i=\min(g_*,\max(1,G_4(i)))$, where we replace the previous induction input by **$g_*=h(t)$ or $h_0(t)$**.

For a deficit interval $[D_0,D_1]$, take $K=0$ when $D_0\ge40$ and $\beta\le D_0/3$, or $K=145$ for the small-deficit test at $l\ge31,\ \beta\le1$. In both cases $K\le(1+U_{l-3})/2+D_0-2\beta-1$. The support of slope $\lambda/2$ through $T_{l-2}$ gives
$$
 (F_5(r-2K)+1)/\lambda
 \ge (1+U_{l-3})/2+p-K-1/2\ge S_i/\lambda+2\beta+1/2 .
$$
The affine expression is negative on negative arguments, so $r-2K$ is positive. This proves $r>t+2K$ and the required separation of the two ends.

For $D_0\ge40$, every index is at least $h_*=\lceil2(D_0-\beta)\rceil$. With $p\le p_{\max}$, two upper bounds for $(M+3)/\lambda$ are

$$
 \frac3\lambda+\frac{p_{\max}-D_0}{g_{h_*}},\qquad
 \frac{4l+25}\lambda+\frac{p_{\max}-D_0}{g_*}
 +\sum_{i\ge h_*}\frac1{G_4(i)}.
$$

For the second, count only $g_i$ moves per gap and multiply by the telescoping expansion of $1/g_i$ down to $1/g_*$. At threshold $k$ the gaps starting at indices at most $k$ occupy two windows of combined normalized length at most $k-h_*+1$, apart from two boundary crossings. Multiplying by the reciprocal differences and summing gives the displayed tail. Crossings cost at most $2\log(g_*)$ in total by $1-x\le-\log x$. Since $g_*\le l^2\lambda$, the overhead suffices. Multiply the better bound by $F_4(j)$ in (2).

For $0<\delta\le40$, only $w=0$ and $l\ge31$ require a test. Use the old uniform level-28 test at $b=0$. The tracking and gathering estimates there use tower equality only through $R$, and the separation above. Their uniform error bounds need only $F_5(t)\le\beta\lambda$. The uncapped reciprocal differences are independent of $g_*$. For $31\le l\le51$ the checker verifies for $(d,1/\beta)=(4,128),(10,32),(20,8),(40,1)$ that
$$
 \frac{3l^2}{4h_0(t)}\le \frac{12(394-d)}{\beta\,2^{26}} .
$$
Thus even the minimum old allowance on each band covers our base term. The overhead $(4l+25)/\lambda$ also decreases.

## Finite arithmetic and continuation

Run `python checks/verify-r5-cutoff.py` with assertions enabled. It first runs the earlier level checker. Costs are rounded up in units of $2^{-160}$.

Start with $h=h_0$ through $T_{21}$. In levels 21–33 divide each level into five bands ending at $T_l+\lfloor v U_{l+1}/5\rfloor$, $1\le v\le5$. For each trial slack start with $b_0=U_{l+1}+1$ and use $p_{\max}=(u_{\rm end}+a_l-b_0)/2$. From $\max(40,w)$ to that bound try closed intervals of width one, or one half when $w=0$. Increase $b_0$ whenever needed for (2). Earlier witnesses remain valid since the clock bound decreases and the gain increases. Discard thresholds above $l^2-l+1$. For the retained pairs put

$$
 h(n)=\max\left(h_0(n),h(n-1),\max_{(w,b_0)}
 \min(C(n,b_0),G(n)-2w\lambda)\right).
$$

Every queried $t$ is at most $T_l$. The last gap $G(5847)-h(5847)$ is $2,684,354,558$. Every entry from 5,848 to $T_{34}=7140$ attains $G$.

For $l\ge34$ take $b_0=l^2-l+1$. If $m<b_0$, both arm sizes $a,b$ are at least $n-(l^2-l+2)\ge6017$. The support of slope $\lambda/2$ at $T_{l-1}$ gives
$$
 D\ge G(a)+G(b)\ge G(n)+2+\frac{\lambda}{2}(l^2-l+2-(2n-a-b))\ge G(n)+2 .
$$
For $m\ge b_0$ the checker verifies (2) at $w=0$ without raising $b_0$ through level 51, using only $h_0(t)$ for gap costs.

For $l\ge52$ the [original level proof](grosu-levels.md) applies in full to this last case. With $v=\lceil\log_2(l+1)\rceil\le l/4$, both active large counts are below $U_{l+v}$ by the four-peg price. Thus $r>T_l-2U_{l+\lfloor l/4\rfloor}-1>5847$ and $x,y\ge3$. The induction input $S_i\ge G(r)$ is available. In the original uniform estimates $t$ is maximal with $2F_5(t)\le\beta\lambda$ and $\beta\ge1/128$. Since $2F_5(5848)\le2^{50}/128$, one has $5848\le t<r$. This supplies the other induction input $\Gamma_5(t)\ge G(t)$. All tower arguments lie within (1). The original inequality for insertion is exactly (2) with this $b_0$ and $w=0$, including its analytic tail. This closes the induction.

For $L_0>5843$ the conclusion at $N=L_0+4$ contradicts the four added disks construction, proving the bound.
