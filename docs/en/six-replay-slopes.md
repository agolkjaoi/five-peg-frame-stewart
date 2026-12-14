# Halve the slope at the preceding observation

**Update.** The [later proof candidate](six-replay-five.md) combines the positive-index prices and the five-peg capacity check for all sizes. The cutoffs below describe this stage of the argument.

[日本語](../six-replay-slopes.md) · [Levels 9 and above](six-replay-credit.md) · [Lean](../../lean/HanoiReplaySlopes.lean) · [Scalar checks](../../checks/verify-six-replay-slopes.py)

**Manuscript result.** $Q_6(8)$ holds. Together with the previous papers this gives all levels $l\ge8$. A first six-peg failure of Grosu's essential-path formula would satisfy

$$
 \boxed{71\le n\le330}.
$$

The remaining replay levels are $5,6,7$. Another sufficient target for tower optimality is the single open bound
$$
 32n\le\Gamma_6(n)+4733\qquad (153\le n\le330).
$$
These numbers bound an essential-path search. They give no direct cutoff at 330 for a first tower failure.

## 1. Why two quantities are propagated

Take the setup and symbols of [the previous note, §§1–4](six-replay-credit.md). Use $\mu=32$, $K=99$, $J=15$, $L_*=1887$. Write $w_h=2^h$ and
$$
 C_h=\max_{n\ge0}(w_h n-E(n)),\qquad
 (C_0,\ldots,C_5)=(1,5,25,105,385,1281).
$$
The earlier $C$ is $C_5$. For a prefix cost $p$ and a number $u$ of ordinary disks, a credit $z$ at index $h$ means $p\ge w_h u-C_h+z$.

At an observation we want a price for each **future first departure**. We also want a price for the **present prefix**, up to the observation and including all its low letters. The latter is needed when the high tower avoids one peg. The former is needed when the largest visitors give a new cut within the tower. When passing an observation we may use the preceding prices at **half the slope**. Keeping both prices also handles the case of no new departure.

## 2. One step at a fixed rank

Consider a projection to $s$ disks. At a board $B$, the largest $s-a$ form a waiting tower on the private peg, and $1\le a<s$. Count from $B$. Let $X$ include moves through the first departure of $s$ and possibly a further tail, with **one move subtracted** for that departure. Assume the counted path contains a complete interval, and hence all $a$ low disks move in it. They were off the private peg at the first high departure. The complete interval may end after rank $s$ moves.

There is an $r$ with $a\le r<s$ and a cost $D$ as follows. Either $r=a,D=0$, or $r>a$ and $D$ counts the moves from $B$ strictly before the first departure of rank $r$. For $s\ge4$,
$$
 2(X-D)\ge E(s)+E_4(s-r)+1. \tag{1}
$$
Use the smallest maximum visitor at the stop just before $s$ moves. When the visitor is above $a$, take its rank for $r$. The [visitor proof](six-replay-tail.md#3-a-uniform-allowance-for-a-tower-with-outsiders) activates all first $r$ from its departure and clips the upper tower on four pegs. This gives (1) before charging the tail. Otherwise take $r=a$. Clip the upper tower only up through the first departure of $s$, then reinsert all low moves **including those in the tail**. We do not need the upper tower to avoid a peg in the tail. The algebra is that of [the preceding note](six-replay-credit.md#1-the-observation-that-changes-the-estimate).

[gate_step](../../lean/HanoiReplaySlopes.lean) proves the two alternatives, given activity of the low ranks and the sharp essential inequality, on any $q\ge4$ pegs. It keeps $D$ explicit. On five pegs, for $1\le h\le5$ the result is
$$
 X-D\ge w_hs-C_h-(w_{h-1}r-C_{h-1}). \tag{2}
$$
Indeed apply the slope $w_h$ to both terms of (1) and use the FS split identity for the intercepts. The checker verifies the comparison directly for every $r<s\le99$. For $s<4$ the right side is at most $s-r-1$. Those intervening tower disks have to leave before $s$, after the cut when $r>a$.

The preceding cost $D$ in (2) matters. In particular, (2) does not permit replacing the reserve $H(a)$ of the preceding note by the single line $16a-385$ at small ranks.

## 3. Numerical setup

Use the previous definitions of $m,j,c,f,A,A_0,N,S,V,y,Y,b_0$ and the same two tests for the number of intervals. Here $f(j)=F_4(j)$, and $A(j)$ pays for arbitrary gathering on four pegs. There are $g$ shares and $k$ ordinary disks in the right low group. The last ordinary disk first leaves at $t$. No complete interval starts after $t$ by the same numerical test as before, now with minimum margin 18. The possible straddler is counted by $c$. Use the last pre-$t$ completion with at least $j$ untouched shares for the switch, copying the last $j$ shares in touch order through it for $A_0$ moves. The $N$ subsequent pre-$t$ intervals each cost at least $f(m)$, and have at most $j-1$ untouched shares at their ends. The aim is
$$
 S+N f(j)\le V+Y,\qquad
 S=A(j)+(1+c)f(j),\quad V=32(2j-g).
$$
Here $y=L_t-A_0-32k+C_5\le Y=L-A_0-32k+C_5$. The bounds $b_0\le y\le \min(32g-1,32(16-g)-3)$ and the entire test in cost order in the previous note are unchanged.

Two upper bounds can be lowered a little. Write $s_0$ for the number of all small shares below the first exclusive common resident, and $r_0\ge g$ for the number kept in the [right-only estimate](six-replay-tail.md#2-setup-and-a-sharper-size-estimate). In that estimate, dropping the other $s_0-r_0$ shares from the right still counts at least one actual letter per such share. Those letters are separate from the retained low prefix and the upper exclusive projections. Thus
$$
 y+32g+(s_0-g)\le y+32r_0+(s_0-r_0)\le509 .
$$
By [the gathering criterion](replay-packets.md#3-a-paid-share-is-necessary), failure requires $A(s_0)>32g$. The previous gathering recurrence gives $A(s)\le256$ through 17 and $A(s)\le480$ through 21. Hence at $g=8$ use $y\le243$ and at $g=15$ use $y\le22$.

## 4. Two prices at each endpoint

Use a final segment of $N$ counted intervals, indexed by $i=1,\ldots,N$. This convention allows the actual list to be longer when the upper budget has saturated. Denote the endpoint by $B_i$, the number of ordinary disks started by $d_i$, the number of shares that have touched the private peg by $e_i$, and put $b_i=g-e_i$. We always have $e_i\ge g-j+1>0$. Count the whole low prefix through $B_i$ less $A_0$ as $p_i$.

For $u>d_i$ let $T_i(u)$ count $p_i$ plus the projected cost after $B_i$ strictly before the first departure of ordinary disk $u$. Retain only the ordinary disks and the $e_i$ shares already touched. In particular $T_i(k)\le L_t-A_0$. Our two estimates with common credit $Z_i(h)$ are
$$
 \begin{aligned}
 p_i &\ge w_h d_i-C_h+Z_i(h),\\
 T_i(u)&\ge w_h u-C_h+Z_i(h)\quad(d_i<u\le k).
 \end{aligned} \tag{3}
$$
We also record a credit $R_i(h)\ge Z_i(h)$ valid for the second estimate alone.

A basic credit at every index is $B=i\Gamma_4(b_i)+e_i$. Each untouched share must move in every one of these intervals, on four pegs. Each touched share has made at least one move onto the private peg. These moves are disjoint from the copies. Ordinary moves before any first departure cost at least $E(u)$, and through the endpoint at least $E(d_i)$. Thus use $R_1(h)=Z_1(h)=B$ at the first endpoint and always use $R_i(0)=Z_i(0)=B$. Also
$$
 i\Gamma_4(b_i)+2e_i\le y
$$
since the touched shares must leave by $t$.

For $i>1$, write $a=e_{i-1}$, $e=e_i$, $b=b_i$ and
$$
 w=\max\{G(g-a),\ \Gamma_4(b)+e-a\}.
$$
The $g-a$ previously untouched shares start the interval off the private peg, so all move. Among them the $b$ still untouched move on four pegs, and the newly touched ones enter the private peg. These give the two terms. Set, for $h\ge1$,
$$
 \begin{aligned}
 R_i(h)&=\max\{B,\ Z_{i-1}(h-1)+w_{h-1}a+w\},\\
 Z_i(h)&=\max\{B,\ \min(R_i(h), Z_{i-1}(h)+f(m))\}.
 \end{aligned}\tag{4}
$$

**Proof.** Start at $B_{i-1}$, retaining the ordinary disks and the $a$ earlier shares. The low threshold in §2 is now $d_{i-1}+a$, since all retained shares lie below the next unstarted ordinary disk. Use $s=u+a$ for a future departure. In the first alternative of (2), use $p_{i-1}$ at half slope. In the second use $T_{i-1}(r-a)$ at half slope. Indeed $r$ is a waiting ordinary disk and $D$ ends just before its first move. Both alternatives give
$$
 p_{i-1}+D\ge w_{h-1}(r-a)-C_{h-1}+Z_{i-1}(h-1).
$$
Adding (2) leaves $w_hu-C_h+w_{h-1}a+Z_{i-1}(h-1)$. The extra $w$ comes from shares omitted in this step, using only the interval through $B_i$. This proves the second estimate with credit $R_i(h)$.

If $d_i>d_{i-1}$, take $u=d_i$ and use the path through $B_i$ including the tail after this departure. This is precisely why the tail was allowed in §2. The prefix enjoys at least the same lower bound, even disregarding the subtracted move. If $d_i=d_{i-1}$, keep the previous prefix estimate at the same slope and add the duration $f(m)$ or more. This proves the first estimate and hence (4). The basic credit applies independently.

## 5. Paying by changing the switch again

At any $B_i$ we could instead copy $z$ of the $b_i$ untouched shares through this endpoint, $1\le z\le b_i$. Denote the new copied cost by $A'_0$. For this plan we need a lower bound on $L_t-A'_0-32k+C_5$. Initially we can use $e=e_i$ at all indices in (3), since the $e$ entry letters are disjoint from the new copies.

Apply (4) to up to seven more completions, keeping the **same set** of $e$ shares in the projection. For the first step count $G(b_i)$ extra moves, since the omitted shares are still off the private peg at $B_i$. For later steps use zero extra. The existing $f(m)$ is still a lower bound on each of these intervals. Retain $e$ at index zero and omit the basic term at positive indices. Each resulting $R(5)$ is a lower bound for this new budget, by taking $u=k$. Let $P$ be the maximum of those bounds and $e$. Seven is just a limit on the number of valid tests used. If
$$
 A(z)+(N-i+1+c)f(z)\le32(2z-g)+P
$$
for any such $z$, this plan works. In a longer list truncated to a final segment, $N-i$ still counts exactly all the remaining pre-$t$ completions.

## 6. Finite calculation and scope

Use the range of $N$ and the upper bound on $y$ from [the chronological test](six-replay-credit.md#6-counting-in-time-order), taking a **suffix** of the tested length when $y$ has reached its cap. At a step use the actual candidate $e$ and $b=g-e$. With a lower bound $p$ at the previous endpoint, strengthen the earlier rank test to
$$
 H(d_i+e)\ge p+32e-y+\Gamma_4(b).
$$
This is [the previous estimate (4)](six-replay-credit.md#3-what-one-interval-pays), adding the $b$ omitted shares' disjoint moves in the interval. At the first step start with $p=d=0$. At subsequent steps use the preceding lower bounds. Reject $d_i+g\ge K$. Use the previous prefix update (8), strengthened by the six prefix estimates (3). Reject $R_i(5)>y$ or a prefix above the previous cap. Throughout these upper tests $y$ can be replaced by its candidate upper bound.

For each $e$ keep separate minima of $d_i,p_i$ and all six $Z_i(h)$ over surviving predecessors. These are lower bounds even if attained at different predecessors. All the updates are nondecreasing in these inputs. Touch counts are nondecreasing. The [checker](../../checks/verify-six-replay-slopes.py) handles all $15\cdot16=240$ triples $(g,m,c)$. In 82 the budget range is empty, 48 use cost order, and 110 use the time order above. The latter test examines 835 suffix candidates and 22,070 scalar transitions. These counts include attempts at plan sizes before a successful one is found.

This proves the required price on paper. The [path diagnostics](../../checks/verify-six-replay-cover-paths.py) also test (3) and the stronger departure bound on sampled paths. They do not enter the proof. Lean checks the one-step clipping argument, the slope arithmetic and the **conditional** conclusion [six_from_slopes](../../lean/HanoiReplaySlopes.lean). The extraction of the paths and the cost and time order arguments remain outside Lean.

Use [the supporting-line induction](six-replay-tail.md#6-a-single-finite-supporting-line-suffices-for-towers) at index 4. The knots are 210 and 330. The line is automatic for $n\le152$ by $\Gamma_6(n)\ge n$. A first essential failure above 330 would supply the finite premise and contradict that induction. The lower end 71 uses [the initial computation](free-slots.md).

~~~sh
lake build HanoiReplaySlopes
lake env lean checks/CheckReplaySlopes.lean
python -S checks/verify-six-replay-slopes.py
python -S checks/verify-six-replay-cover-paths.py
~~~
