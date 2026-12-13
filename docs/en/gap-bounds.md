# Short gaps in five-peg essential paths and successive clearings

> The later replay proof establishes both the [essential cost](../../lean/HanoiReplayFiveExact.lean) and the [successive clearing lower bound](../../lean/HanoiReplaySuccessive.lean) in Lean for the full range. This note records the earlier finite reduction.

[日本語](../gap-bounds.md) · [Integer checker](../../checks/verify-gap-bounds.py) · [Common cut](grosu-switch.md) · [Earlier essential-path reduction](grosu-levels.md) · [Earlier clearing reduction](r5-cutoff.md)

**Theorem (computer-assisted manuscript).** Write $F_p$ for the Frame–Stewart transfer count, $H_p$ for the true tower distance and $\Gamma_p$ for the shortest path moving every disk at least once with free endpoints. Put $G(n)=n$ for $n\le3$ and $G(n)=(F_5(n)+9)/4$ otherwise.

| Inequality | Previous bound on a first failure | Improved bound |
| --- | ---: | ---: |
| $\Gamma_5(n)\ge G(n)$ | 1,771 | **1,140** |
| $4R_5(L)\ge F_5(L+4)-7$ | 5,843 | **1,326** |

For $R_5$, require the pairs $(0,4),(0,3),(0,2),(0,1)$ to be empty in order at four weakly increasing times including the start and finish. More pegs may be empty. Peg 0 may be used in between. Endpoints are otherwise free. The bounds concern the first failure if there is one. The path arguments are manuscript proofs. The checker verifies parameter inequalities and does not enumerate all paths or formalize the theorem in Lean.

## Inputs from the two earlier reductions

Let $T_l=\binom{l+2}3$, $U_l=\binom{l+1}2$, $T_l<n\le T_{l+1}$ and
$$
 \lambda=2^{l-2},\quad u=1+U_{l-1}+n-T_l,\quad a_l=l^2-2l+3,\quad G(n)=2+\lambda u .
$$
Take a shortest essential path of length below $G(n)$. Use [the common cut, Section 2](grosu-switch.md), maximizing the number $r$ of smallest disks moving on both arms. Set $R=r+\epsilon$ with $\epsilon=1$ for an omitted central move, 0 otherwise. Each arm moves all $r$ small disks. The $m=n-R$ large disks that move on a given arm avoid a fixed peg $P$, different on the other arm. The combined large cost is at least $P_j(m)=3+2^{j-2}(m-a_j)$ for each integer $j\ge l$, by Sections 3 and 8 of that proof.

Here are the numerical conditions for using those sections down to level 9. If an exclusive group has size at most two, the four-peg support on the opposite arm leaves at most $1+2^{j-2}(2-U_{j-1}+j-2)<0$ to pay. Otherwise (6) there follows by subtracting the first-arm support if the combined bound fails. In Section 8 with one high disk and an early move of the low bottom, $s\ge U_{j-1}-1$ so $G_4(s-1)\ge G_4(U_{j-1}-2)=2+(j-3)2^{j-3}>2^{j-2}$ for $j\ge9$. Here $G_4=\Gamma_4$ by [Grosu, Theorem 5](https://arxiv.org/pdf/1508.04272). The checker also verifies $G_4(\lceil T_l/2\rceil)>G(T_{l+1})$ at each new level. This rules out $r=0$ by splitting around the only move of the smallest disk.

Assume $m\ge b_0$ with $U_{l+1}+1\le b_0\le l^2-l+1$ and exact towers through $R$. If $S$ counts small moves of one arm, put
$$
 A_0=\lambda(u+a_l-m)/2-\epsilon,\quad p=A_0/\lambda,\quad \delta=(A_0-S)/\lambda.
$$
Allow slack $w\lambda$ per arm. For $\delta\le w$ add nothing. Otherwise seek a virtual tower of $j$ disks costing $C$ with
$$
 \delta-w+C/\lambda\le (2^b-1)(b_0-a_l)+2^b(j-2b(l-1)-b^2) \tag{1}
$$
for an integer $b\ge0$. As in [the earlier clearing reduction](r5-cutoff.md), starting each tower on the opposite blocked peg and using the higher of the two slopes yields a lower bound $G(n)+1-\epsilon-2w\lambda$ when both arms meet this condition.

## A separate charge inside each gap

Use the gathering upper bound $B_5$ and marks from [Sections 2–3 of the earlier level proof](grosu-levels.md). At the first large move and each subsequent mark choose a peg outside $P$ occupied by small disks with latest next large use. Mark that next use, stopping if it never occurs. Positive deficit ensures such a peg exists. The ordinary tower waits there until the next mark. With $M$ gaps this costs at most $(M+3)F_4(j)$ including a transfer to ensure all virtual disks move.

Fix $D\le\delta\le D'$ and a nondecreasing lower bound $h$ for $\Gamma_5$ at smaller sizes, with $h(0)=0$. At a mark let $z$ denote the nearer endpoint distance on the small-move clock divided by $\lambda$. If $i$ small disks above rank $t$ are off $P$, delete them and gather the first $t$ there. The earlier tower argument gives $z\le i/2-D+B_5(t)/\lambda$.

Let $q$ be the highest small rank touching $P$ during a gap, zero if none. Let $f$ count small disks above $q$ outside $P$ at its start. Every initial outsider must move by the next mark. Those $f$ move on four pegs. When $q>0$, all disks below $q$ initially on $P$ have to move as well to let $q$ touch $P$. Hence the length $d$ in small moves satisfies
$$
 d\ge G_4(f)+
 \begin{cases}0&q=0,\\1+h(q-1)&q>0.\end{cases}
$$
The same $q,f$ may be used for $t,i$ in the tower estimate.

Write $g_i=G_4(i)$ for $i\ge1$, $g_0=1$. Let $t_i$ be least with $h(t_i)\ge g_{i+1}$ and put $\beta_i=B_5(t_i)/\lambda$. If $d<g_{i+1}$ then $q\le t_i$ and $f\le i$. Thus
$$
 z\le W_i-D,\qquad W_i=\max_{0\le f\le i}\{f/2+B_5(q_i(f))/\lambda\},
$$
where $q_i(f)$ is the largest positive $q$ with $1+h(q-1)+G_4(f)<g_{i+1}$, or zero when there is none. In particular $W_i\le i/2+\beta_i$. We stop before any unavailable $t_i$.

## Restricting short gaps at opposite ends

Put $A=(1+U_{l-3})/2-1$. Use thresholds with $2\beta_i\le A+D$, so $t_i<r$ by (5) of the earlier level proof with $K=0$. If two marks have at most $h',i$ outsiders above $t_i$, respectively, they lie on the same half of the clock whenever
$$
 (h'+i)/2+2\beta_i\le A+D. \tag{2}
$$
Indeed, delete the union of the outsider sets and gather the first $t_i$ at either mark. The common tower has at least $r-h'-i$ disks. The support of slope $\lambda/2$ through $T_{l-2}$ gives
$$
 (F_5(r-h'-i)+1)/\lambda
 \ge (1+U_{l-3})/2+p-(h'+i)/2-1/2
 \ge S/\lambda+2\beta_i+1/2 .
$$
For $\epsilon=0$ the common bottom cannot move toward either nearer end. If the marks are on opposite halves it must move between them. Charging from both sides exceeds $S$ even after both preparations and one possibly duplicated move. For $\epsilon=1$ the central clearing alone excludes the half near the cut.

Assign a gap its class $i$ when $g_i\le d<g_{i+1}$, capping at $e$. The ordinary test conditions on the smallest class $h'$. For $i\ge h'$ the shortest gap's start has at most $h'$ outsiders above $t_i$ by monotonicity of $t_i$. Thus all starts through class $i$ lie in one end window of normalized width $W_i-D$ under (2), or in the two such windows otherwise. Denote their number by $b_i$. The faster test `rate` takes $h'=i$ in (2), a sufficient condition even without knowing the shortest gap.

With $c_i=1/g_i-1/g_{i+1}$ and $S/\lambda\le s_{\max}$ this gives
$$
 (M+3)/\lambda\le 3/\lambda+s_{\max}/g_e+
 \sum_{i=h'}^{e-1} b_i c_i (W_i-D+g_i/\lambda). \tag{3}
$$
Use only $g_k$ moves from each gap of class $k$ and multiply by $1/g_e+\sum_{i=k}^{e-1}c_i$. Each window contributes at most one crossing gap, charged at most $g_i$ moves. Classes with $W_i<D$ are impossible. Include the empty sum for no gaps or a smallest class at the cap. The ordinary test maximizes over $h'$ and stops when all remaining thresholds have two windows, since later sums only shrink. Any choice of cap is valid.

## Short deficits and tracking

The `short` test uses the schedules of [Sections 4–5 of the earlier proof](grosu-levels.md) with two changes.

First choose $K+2\beta_K\le A+D$ and use $t=t_K,\ \beta=\beta_K$. For marks with at most $K$ outsiders above $t$, use their actual outsider counts as classes. A gap of class $i\le K$ costs at least $g_i$. If there are more than $K$ outsiders the gap costs at least $g_{K+1}$, so we may switch to length classes. At threshold $v>K$, all starts through class $v$ have at most $v$ outsiders above $t_v$, by monotonicity for the low classes and the split at $q$ for the others. Use the width $v/2-D+\beta_v$ and (2) with $h'=i=v$. For low thresholds use the earlier cumulative estimates. Allow two exceptional gaps per threshold and $10F_4(j)$ for endpoints, transfers and joins. At each join the tracked board occupies at most two pegs and costs at most $2F_4(j)$ to gather. This allowance includes the boundary gap leaving the tracked interval.

Second, keep both inequalities in (7) of that proof. In its notation let $a$ be the number deleted, $u'$ the outsider allowance, $v=i-a$, $x$ the size prepared, and $N'$ the counted moves. Substituting $B'=F_5((x-u')_+)-1-2\beta\lambda$ into both gives
$$
 N'/\lambda+\delta\le a/2+2\beta+
 \frac{\min(B_{\rm end}(x),(v/2-\beta)\lambda)-F_5((x-u')_+)+1}{\lambda}.
$$
The checker bounds the last fraction by maximizing over $x$. For either gathering table $B_5$ or $B^+$ the difference from $F_5$ is nondecreasing, verified by the previous checker. Hence the maximum is at the two integers bracketing the crossing with the time cap, or at the endpoint if the domain ends earlier. Test $B^+$ on the whole range and $B_5$ through $\max(t+u',\max\{s:k(s)\le u'\})$, where the cheaper table may be unavailable. If the time cap is nonpositive the original clock bound alone suffices. Use $u'=v$ for ordinary and tracking estimates, $u'=i$ for the joint estimate. The shared `check_schedules` tests all required minimum classes and persistent counts.

## Finite verification

For **Grosu's conjecture**, the earlier cutoff leaves levels 18–20 to check above $T_{18}$. Minimality gives $h=G$, exact towers below $n$, and $m\ge l^2-l+1$ by the common cut. The original supports give $p\le(l^2+4)/2$ and $\delta\le(l^2+4)/4$. With $w=0$ and $b_0=l^2-l+1$, the checker covers 203, 188 and 204 intervals respectively. Thus a first failure has at most 1,140 disks.

For **successive clearings**, the [two constructions](r5-cutoff.md) give $\Gamma_5(N)<G(N)$ at $N=L_0+4$ and exact towers through $\min(T_\ell,N-U_\ell-1)$, where $T_\ell<N\le T_{\ell+1}$. The construction uses splits with $k\ge2$ and also applies at $\ell=19,20$. Assume $1331\le N\le5847$ by the earlier clearing cutoff. For $n\le N,\ m\ge U_{l+1}+1$ the required towers through $R$ are in range. Earlier essential-path failures remain possible.

Initialize $h$ with the previous elementary table through $T_9=165$. At each level 9 through 31 freeze the inputs to the gap bounds through $T_l$. Since $S\ge h(R-1)$, in a band ending at $n_*$ and for $m\ge b_0$ the following upper bound lets us discard impossible deficits.
$$
 \delta\le\max_{1\le R\le n_*-b_0}
 \left\{(1+U_{l-3}+R-T_{l-2})/2-h(R-1)/\lambda\right\}.
$$
Use 20 bands ending at $T_l+\lfloor vU_{l+1}/20\rfloor$. The positive integer slacks are listed in `first_r5`. Include zero starting at level 19 and use only zero from 23. For positive slack use (3) from $D=w$ in unit intervals. For zero slack first check through 40 with $p\le3l^2/4$ and $b_0=U_{l+1}+1$, then use unit intervals from 40. Increase $b_0$ by binary search as necessary to pay (1) or exclude a deficit. Previous witnesses remain valid. Discard thresholds above $l^2-l+1$.

For $m<b_0$ the two arm sizes lose a total of at most $b_0+1$. Use the previous lower bound $C(n,b_0)=\min_{1\le i\le\lfloor(b_0+1)/2\rfloor}(h(n-i)+h(n-b_0-1+i))$. Each surviving pair gives $\min(C(n,b_0),G(n)-2w\lambda)$. Maximize these with $h_0(n)$ and $h(n-1)$. The last gap is $h(1330)=21,889,026<G(1330)=22,544,386$. Every row from 1,331 through 5,984 attains $G$. For a fixed $N$ use only rows through $N$, contradicting the strict shortfall there. Hence $L_0\le1326$.

Run `python checks/verify-gap-bounds.py` from the repository root with assertions enabled. It first runs both previous checkers. Costs and time widths round upward in units of $2^{-160}$. The full-price test starts with half-unit intervals and bisects when needed. Each test bounds the deficit by the upper endpoint in (1) and uses the lower endpoint to bound the gap count.
