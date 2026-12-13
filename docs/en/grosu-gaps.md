# A 1,140-disk bound for Grosu's five-peg conjecture

> The later replay proof establishes both the [essential cost](../../lean/HanoiReplayFiveExact.lean) and the [successive clearing lower bound](../../lean/HanoiReplaySuccessive.lean) in Lean for the full range. This note records the earlier finite reduction.

[日本語](../grosu-gaps.md) · [Integer checker](../../checks/verify-grosu-gaps.py) · [Common cut](grosu-switch.md) · [Earlier 1,771-disk bound](grosu-levels.md)

**Theorem (computer-assisted manuscript).** Write $F_p$ for the Frame–Stewart transfer count, $H_p$ for the true tower distance and $\Gamma_p$ for the shortest path moving every disk at least once with free endpoints. Put $G(n)=n$ for $n\le3$ and $G(n)=(F_5(n)+9)/4$ otherwise. If [Grosu's Conjecture 6](https://arxiv.org/pdf/1508.04272) fails on five pegs, the smallest $n_0$ with $\Gamma_5(n_0)<G(n_0)$ satisfies

$$
 \boxed{n_0\le T_{18}=\binom{20}3=1140}.
$$

Combined with the [lower bound through 35 disks](through-35.md), this leaves $36\le n_0\le1140$. The checker verifies parameter inequalities. The path arguments are manuscript proofs. The [Lean file](../../lean/HanoiGrosuCut.lean) covers the earlier cut and reinsertion lemmas.

## Reduction to three levels

Assume a first failure at $n=n_0>1140$. The [earlier bound](grosu-levels.md) gives $n\le1771$, leaving levels 18, 19 and 20. By minimality $\Gamma_5(t)\ge G(t)$ for $t<n$. The [same-size inequality](README.md#essential-paths-at-the-same-disk-count) $H_5(t)\ge4\Gamma_5(t)-9$ together with the direct small cases gives $H_5(t)=F_5(t)$ throughout that range.

Let $T_l=\binom{l+2}3$, $U_l=\binom{l+1}2$, $T_l<n\le T_{l+1}$ and
$$
 \lambda=2^{l-2},\quad u=1+U_{l-1}+n-T_l,\quad a_l=l^2-2l+3,\quad G(n)=2+\lambda u .
$$
Take a shortest essential path of length below $G(n)$. Use [the common cut, Section 2](grosu-switch.md), maximizing the number $r$ of smallest disks moving on both arms. Set $R=r+\epsilon$ with $\epsilon=1$ for an omitted central move, 0 otherwise. Each arm moves all $r$ small disks. There are $m=n-R$ large disks. Those moving on one arm avoid a fixed peg $P$. The blocked peg on the opposite arm is different. The combined large cost is at least $P_j(m)=3+2^{j-2}(m-a_j)$ for each integer $j\ge l$, by Sections 3 and 8 of that proof.

Here are the numerical conditions for using those sections down to level 18. If an exclusive group has size at most two, the four-peg support on the opposite arm leaves at most $1+2^{j-2}(2-U_{j-1}+j-2)<0$ to pay. Otherwise (6) there follows by subtracting the first-arm support if the combined bound fails. In Section 8 with one high disk and an early move of the low bottom, $s\ge U_{j-1}-1$ so $G_4(s-1)\ge G_4(U_{j-1}-2)=2+(j-3)2^{j-3}>2^{j-2}$ for $j\ge18$. Here $G_4=\Gamma_4$ by [Grosu, Theorem 5](https://arxiv.org/pdf/1508.04272). The checker also verifies $G_4(\lceil T_l/2\rceil)>G(T_{l+1})$ at each new level. This rules out $r=0$ by splitting around the only move of the smallest disk.

Let $a,b$ count the distinct disks moving on the two arms respectively. Both are less than $n$ by shortest length. The support of slope $\lambda/2$ through $T_{l-1}$ gives

$$
 G(n)>G(a)+G(b)\ge G(n)+2+\frac{\lambda}{2}\big(l^2-l+2-(2n-a-b)\big).
$$

Thus $m+2\epsilon\ge2n-a-b\ge l^2-l+3$, giving $m\ge m_0=l^2-l+1$. If $S$ counts small moves on one arm, put

$$
 A_0=\lambda(u+a_l-m)/2-\epsilon,\quad p=A_0/\lambda,\quad \delta=(A_0-S)/\lambda .
$$

Then $2A_0+\epsilon+P_l(m)=G(n)+1-\epsilon$. The supporting lines in [Section 1, (2) of the earlier proof](grosu-levels.md) give $p\le(l^2+4)/2$ and $\delta\le(l^2+4)/4$. For $\delta\le0$ add nothing. For $\delta>0$ it suffices to insert a virtual tower of $j$ disks on the four available pegs, moving each virtual disk at least once at a total cost $C$ such that for some integer $b\ge0$

$$
 \delta+C/\lambda\le (2^b-1)(m_0-a_l)+2^b(j-2b(l-1)-b^2). \tag{1}
$$

The right side is $(P_{l+b}(m_0+j)-P_l(m_0))/\lambda$ and can only increase when $m_0$ is replaced by $m$. Start each tower at the cut on the peg blocked on the opposite arm and leave it stationary on that arm. For two towers apply the larger of the two slopes first to its own increment and then to the other tower. This covers both gains since the right side of (1) is nonpositive at $j=0$. Subtracting the insertion costs yields a total of at least $G(n)+1-\epsilon$, a contradiction.

## A separate charge inside each gap

Use the gathering upper bound $B_5$ and marks from [Sections 2–3 of the earlier level proof](grosu-levels.md). At the first large move and each subsequent mark choose a peg outside $P$ occupied by small disks with latest next large use. Mark that next use, stopping if it never occurs. Positive deficit ensures such a peg exists. The ordinary tower waits there until the next mark. With $M$ gaps this costs at most $(M+3)F_4(j)$ including a transfer to ensure all virtual disks move.

Fix $D\le\delta\le D'$ and use the lower bound $h(t)=G(t)$ for $0\le t\le T_l<n$ by minimality. At a mark let $z$ denote the nearer endpoint distance on the small-move clock divided by $\lambda$. If $i$ small disks above rank $t$ are off $P$, delete them and gather the first $t$ there. The earlier tower argument gives $z\le i/2-D+B_5(t)/\lambda$.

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

Assign a gap its class $i$ when $g_i\le d<g_{i+1}$, capping at $e$. The ordinary test conditions on the smallest class $h'$. For $i\ge h'$ the shortest gap's start has at most $h'$ outsiders above $t_i$ by monotonicity of $t_i$. Thus all starts through class $i$ lie in one end window of normalized width $W_i-D$ under (2), or in the two such windows otherwise. Denote their number by $b_i$.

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

Run the following from the repository root with assertions enabled.

```sh
python checks/verify-grosu-gaps.py
```

The script first runs the [earlier checker](../../checks/verify-grosu-levels.py). On the three additional levels, the test starts with half-unit intervals for $\delta$ and bisects when needed. It uses the lower endpoint to bound the gap count and the upper endpoint for the deficit in (1). Costs and time widths round upward in units of $2^{-160}$.

| Level $l$ | Disk counts $n$ | Intervals checked |
| ---: | ---: | ---: |
| 18 | 1,141–1,330 | 203 |
| 19 | 1,331–1,540 | 188 |
| 20 | 1,541–1,771 | 204 |

All 595 intervals satisfy (1). This excludes a first failure above 1,140 disks.
