# Start the descent one interval earlier

**Update.** The [later proof candidate](six-replay-five.md) combines the positive-index prices and the five-peg capacity check for all sizes. The cutoffs below describe this stage of the argument.

[日本語](../six-replay-credit.md) · [Previous proof](six-replay-covers.md) · [Lean](../../lean/HanoiReplayCoverCredit.lean) · [Numerical certificate](../../checks/verify-six-replay-credit.py)

**Manuscript result.** The uncapped two-arm inequality $Q_6(l)$ holds for $l\ge9$. This note proves levels 9, 10 and 11. Use the [previous proof](six-replay-covers.md) from 12 onwards. With the [initial range](free-slots.md), the first possible failure of Grosu's essential-path formula on six pegs is confined to

$$
 \boxed{71\le n\le495}.
$$

The open replay levels are $5,6,7,8$ in view of the [first price](six-price-zero.md). For six-peg tower optimality there is also a single sufficient inequality, still open,

$$
 64n\le\Gamma_6(n)+15293\qquad (243\le n\le495).
$$

The two intervals refer to essential paths. Neither is asserted to bound the size of a first tower counterexample. Lean checks the core descent, and the conclusion **given** the high prices and the finite inequality. The derivation of the prices uses path arguments on paper and exact integer inequalities checked in Python.

## 1. The observation that changes the estimate

Use $F_q$ for Frame–Stewart cost, $E_q(n)=(F_q(n)-1)/2$ for $n>0$ and zero for $n\le0$. Write $E=E_5$. Let $\Gamma_q$ denote the minimum number of moves to move every disk at least once, allowing arbitrary initial and final boards. Throughout this proof $E_4,E_5$ are exact evacuation costs before the first bottom move. Write $G=\Gamma_5$, so $G(n)=(E(n)+5)/2$ for $n\ge4$ and $G(n)=n$ otherwise. Similarly $\Gamma_4(n)=(E_4(n)+4)/2$ for $n\ge3$ and $n$ below.

On any number of pegs distinguish a peg $P$. A **complete interval** includes observations at which each other peg in turn is empty of the disks under consideration. A **peak** is a board with all these disks off $P$. Any path including both a complete interval and a peak moves every disk. A stationary disk would be off $P$ at the peak and would prevent its peg from being cleared. The peak may be inside the interval, before it or after it. This is [cover_active](../../lean/HanoiReplayCoverCredit.lean).

Now suppose the top $a$ disks have arbitrary initial positions and the remaining $M-a>0$ form a tower on $P$. Take a path **starting at the start of a complete interval**. No tower disk moves until after that interval. Stop immediately before rank $M$ departs for the first time. Ranks here are one-based. For an integer $U\ge2$, suppose

$$
 E(s)-E_4(s-a)-1\le2U\qquad(a<s\le M).
 \tag{1}
$$

Then the path to the stop costs at least $E(M)-U$.

**Proof.** For $a=0$ use the ordinary tower. For $s>a$, denote by $N_s$ the cost up to, but excluding, the first departure of rank $s$. Project onto ranks through $s$. All larger ranks were waiting. We prove $N_s+U\ge E(s)$ by induction. The result is immediate for $s\le3$. At every other rank use the [smallest maximum visitor](six-replay-tail.md#3-a-uniform-allowance-for-a-tower-with-outsiders). If that visitor has rank $r>a$, the proof there transfers the **same** allowance from $r$ to $s$.

In the remaining branch the high tower of $s-a$ disks avoids one peg, including at the imminent departure. The entire low projection is active. Indeed the low disks were all off $P$ when the first high disk departed, and we included the complete interval. Clip the high tower word of length $H$ to an essential replay of length $h$ with $4h+F_4(s-a)\le4H+5$. Reinsert the actual low letters. This produces an essential word of length $Z=N_s+1-H+h$ on all $s$ disks. Hence

$$
 F_5(s)+9\le4Z\le4(N_s+1)+5-F_4(s-a),\qquad
 2N_s\ge E(s)+E_4(s-a)+1 .
$$

Equation (1) suffices. The earlier descent could only use the high tower directly in this branch. Starting one interval earlier makes the low letters available in the essential bound.

The [Lean calculation](../../lean/HanoiSixReplayTail.lean) **active_clip** works on $q\ge4$ pegs with true tower distances if $4\Gamma_q(s)\ge H_q(s)+2q-1$. The clipping constant on $q-1$ pegs is $2q-5$. **at_rank_credit** and **cover_descent** implement the induction with a rankwise reserve. This use of two observations extends to arbitrary peg counts conditional on the sharp essential input.

## 2. Setup for the three levels

We use [the two cuts and the arm reduction](six-replay-tail.md#2-setup-and-a-sharper-size-estimate) and [the request scan](six-replay-covers.md#1-the-part-of-the-earlier-proof-we-need). In particular the [asymmetric four-peg estimate](replay-corner.md#6-consequence-for-the-six-peg-reduction) is a manuscript input. Set

$$
 \mu=2^{l-3},\quad T_l=\binom l3,\quad C=\mu T_l-E(T_l),\quad
 J=2l-1,\quad K=T_{l+1}+J,\quad L_*=\mu K-C.
$$

Suppose the price fails. On the right there are $k$ ordinary disks on $P$ and $g$ shares on four common pegs in the low group. We have $1\le g\le J$ and $k+g\le K$. Let $t$ be the first departure of the last ordinary disk. The low group is all off $P$ immediately afterwards. Count its moves strictly before $t$ and the later or equal cut $v$ as $L_t,L$. The [sharpened prefix count](six-replay-covers.md#the-last-case-g23epsilon0) applies unchanged at these levels. In the right-only estimate (1) of the earlier reduction, count the whole low prefix $L_t$ in place of $E(k)$. It is disjoint from the separately charged upper moves, and $r\ge g$. Thus

$$
 E(k)\le L_t\le L<\mu(k+g)-C,\qquad
 L_t-\mu k+C\le(2l-g)\mu-3 .
 \tag{2}
$$

These tests already force $k>0$. All upper moves before $v$ are requests for their two common endpoints to be clear of the low group. End an interval as soon as the union of requests covers the four common pegs. Reuse that final request as the next start. Durations count low moves strictly between requests and are disjoint. A duration zero would put the entire group on $P$, excluded by the [two-direction evacuation](replay-frontier.md#5-an-evacuation-in-either-time-direction).

For each $k,g$ satisfying the numerical constraints (2) the checker verifies $E(k)+G(k+g)\ge\mu(k+g)-C$. Thus no complete interval starts after $t$, by applying the peak observation from just after $t$. Write $c=1$ if one straddles $t$, else $c=0$. A straddler costs at least $G(k+g)\ge(\mu(k+g)-C)/2$.

We need a plan keeping $j$ shares on the left with extra cost $W$ to follow those requests on four pegs and end on the prescribed peg. The sufficient inequality from the earlier reduction is

$$
 W\le L-\mu(k+g)+C+2\mu j . \tag{3}
$$

## 3. What one interval pays

Define
$$
 H(a)=\begin{cases}
 \max(2,E(a)) & a\le T_l,\\
 E(T_l)+(\mu/2)(a-T_l) & a>T_l .
 \end{cases}
$$

Fix any complete interval ending before $t$. Include the ordinary disks and any $e$ shares that have touched $P$ by its end. Let $d$ ordinary disks have departed by then. Put $M=k+e,\ a=d+e$. The chosen shares are below the next unstarted ordinary disk, since it would otherwise have barred their entry. Thus the largest $M-a$ ranks were waiting on $P$ throughout the interval.

In this projection, from the **start** of the interval to just before $t$ the cost is at least
$$
 \boxed{\mu(k+e)-C-H(d+e).} \tag{4}
$$
Apply (1) with $U=H(a)+E(M)-\mu M+C$. For $a\le T_l$ use the FS split at $a$ for $a>0$ and $E(s)\le E_4(s)$ for $a=0$. Above $T_l$, the maximum of $\mu w-E_4(w)$ is attained at $w=T_{l+1}-T_l$. There $E(T_{l+1})=2E(T_l)+1+E_4(w)$. The excess of $E(s)$ over its line on $[T_l,T_{l+1}]$ cannot exceed the excess at $M$ when $T_l<s\le M$. These facts give (1). The checker independently verifies this reserve over the entire rank range. The increments of $H$ lie between 0 and $\mu/2$.

The board immediately after the first departure of ordinary disk $d$, or the initial board for $d=0$, is a peak for those $d$ ordinary disks and **all $g$ shares**. Smaller shares must have cleared $P$ and larger shares could not have entered. This observation determines which cost to use on the two sides of the peak.

## 4. Choosing the switch

Write $f(j)=F_4(j)$. For $1\le m\le g$ look at the last pre-$t$ completion with duration $<f(m)$, taking the initial board if none exists. Take the largest $m$ with at least $m$ shares still untouched there, where untouched means never yet on $P$. The test works at $m=1$.

Order shares by first touch, putting never-touched shares last. For any $1\le j\le m$ take the last pre-$t$ completion with at least $j$ untouched, again allowing the initial board. Copy the last $j$ shares through this point for $A_0$ moves. This projection is legal on the common pegs. Beyond the switch there are $N$ pre-$t$ completions, each costing at least $f(m)$ and ending with at most $j-1$ untouched. The [representative construction](replay-frontier.md#7-from-a-word-of-requests-to-a-left-preparation) and [four-peg gathering bound $A$](six-replay-covers.md#stronger-preparation-and-descent) give
$$
 W\le A_0+S+Nf(j),\qquad S=A(j)+(1+c)f(j).
$$
Write $V=(2j-g)\mu,\ y=L_t-A_0-\mu k+C,\ Y=L-A_0-\mu k+C$. It suffices to show $S+Nf(j)\le V+Y$. The chronological test will use the smaller $y$ instead. We have
$$
 0\le y\le Y,\qquad y\le h=\min\{\mu g-1,(2l-g)\mu-3\}
$$
by (2), since the ordinary cost is disjoint from the copies.

Put
$$
 M_e=\max_{0\le a\le K}\{\max(2,E(a))-G(a)-E(a-e)\}.
$$
For $e=g-m$ we have
$$
 y\ge b_0=\max(0,\mu e-M_e-2(f(m+1)-1)).\tag{5}
$$
For $e=0$ this follows directly. Otherwise there is a complete interval of duration $x<f(m+1)$ by whose end the first $e$ have touched $P$, by maximality of $m$. Project to them and the ordinary disks, disjoint from the copies. The prefix before this interval costs at least $E(d)+G(a)-2x$. If the peak precedes the interval, reaching the peak costs at least $E(d)$ and the rest through the interval costs at least $G(a)$. If the peak lies inside, then $G(a)\le x$ and the prefix costs at least $E(d)-x$. Add (4) to get (5).

## 5. Counting in cost order

Use $e=g-j$ and project away the copied shares. For **any nonempty subset** of the $N$ intervals with total duration $D$ and maximum $x$,
$$
 D\le Y-\mu e+M_e+3x,\qquad
 D\le Y+\lfloor L_* /(1+c)\rfloor-\mu g. \tag{6}
$$
For the first bound apply (4) to the chronologically last selected interval. Its cost is included in that suffix bound, so removing it costs at most $x$. All earlier selected durations are removed in full. Before the last selected start, the unremoved projected prefix costs at least
$$
 p+\min(E(d),p),\qquad p=\max(0,G(a)-x).
$$
Indeed read from the peak to the next selected start and, in reverse, to the previous selected end. Adding the adjacent interval on either side activates all first $a$ ranks. If there is no earlier interval use $E(d)$ on the left. A peak inside a selected interval gives $p=0$. These disjoint costs and (4) give (6), since $H(a)-2G(a)\le2\le M_e$ and $H(a)-G(a)-E(d)\le M_e$. The second bound subtracts the straddler, if present, from $L-A_0$.

Write $V+b_0-S=qf(j)+r$ with $0\le r<f(j)$. Use this test only for $q\ge0$. If payment fails, retain the most expensive $q+1$ intervals. For any nonempty subset of the survivors add all discarded intervals in (6). The maximum is unchanged and the added cost is at least $f(j)(N-q-1)$. Hence (6) holds on the survivors with $Y$ replaced by $b_0+f(j)-r-1=:y_*$. This is the [integer deletion argument](six-replay-covers.md#an-inequality-for-every-subset-of-intervals).

Sort the survivors by increasing duration. Given a lower bound $s$ on the preceding sum, the next duration $x$ satisfies
$$
 x\ge\max\left(f(m),\left\lceil\frac{s-y_*+\mu e-M_e}{2}\right\rceil\right).
$$
Also keep the previous lower bound on $x$. Exceeding the second cap in (6) rules out failure.

## 6. Counting in time order

For a candidate $N>0$ assume payment fails even with the smaller budget $V+y$. Use the upper bound $u=\min(h,S+Nf(j)-V-1)$ on $y$. Since the shares alone from the switch through the last completion and on to the peak at $t$ are active, $G(g)\le y$. The cost of these share moves is disjoint from $A_0$ and $E(k)$.

Process the $N$ completions in chronological order. Initially $p=d=0$. Maintain lower bounds $p$ on the full low prefix through the previous endpoint **less $A_0$**, and $d$ on the number of ordinary disks already started.

At completion $i$, if $b$ shares are untouched, they have moved on the four common pegs in every one of these $i$ intervals. The other $g-b$ shares must enter $P$ and leave by $t$. Neither move is copied. Thus
$$
 b<j,\qquad i\Gamma_4(b)+2(g-b)\le u .
$$
If no $b$ qualifies the candidate is impossible. Otherwise use the largest qualifying $b$ and put $e=g-b$. Apply (4) to the interval with those $e$ shares. The prefix before its start includes all copied letters, even if some copied shares have now touched $P$. Increase $d$ to at least the least nonnegative integer satisfying
$$
 H(d+e)\ge p+\mu e-u. \tag{7}
$$
We may select exactly $e$ shares. A value $d+g\ge K$ is impossible because $d<k$. Put $O(d)=E(d)+{\bf1}_{d>0}$. Update
$$
 p\ \leftarrow\ \max\bigl(p+f(m),
     \min\{O(d)+G(d+g-j),\ p+G(d+g)\}\bigr). \tag{8}
$$
To see this, use the actual number started at the endpoint, then monotonicity. If its peak lies inside the current interval, all these ordinary disks and all shares move in the interval. If the peak precedes it, reaching the peak costs at least $O(d)$ ordinary moves. From there through the completion omit the $j$ copied shares to avoid charging any of their copied letters, and apply the peak observation. This explains the two different ranks in (8).

A contradiction occurs when
$$
 p>\min\{u+L_*-\mu g,\ \lfloor L_* /(1+c)\rfloor\}.
$$
The first cap uses $L_t-A_0$, the second uses $L$ less the straddler. It suffices to test
$$
 \left\lfloor\frac{V+b_0-S}{f(j)}\right\rfloor+1
 \ \le N\le\
 \left\lfloor\frac{V+h-S}{f(j)}\right\rfloor+1.
$$
Use this test only when the left endpoint is positive. At the right endpoint $u=h$, so its contradiction also excludes every longer list by the same initial segment.

**Example.** At $l=9,g=17,m=j=14,c=0$ we have $h=61,\ V=704,\ S=262,\ f(j)=113$. For $N=4$ failure requires $y\le9<G(17)=24$. From $N=5$ use $u=61$. The successive lower bounds are

| $i$ | largest $b$ | $d$ | $p$ |
|---:|---:|---:|---:|
|1|13|33|210|
|2|13|46|554|
|3|10|63|1154|
|4|8|84|2210|
|5|7|118|5028|

The last cost exceeds 3772. Thus the large number of actual low moves needed to make successive observations feasible rules out the demand for five transfers of the packet.

## 7. Checks and implication

The [certificate](../../checks/verify-six-replay-credit.py) tries all triples $(g,m,c)$. It first checks whether (5) is compatible with $h$, then looks for one usable $j$ in cost order and finally in time order. Each triple is counted once.

| $l$ | $K$ | minimum margin excluding post-$t$ intervals | empty range | cost order | time order |
|---:|---:|---:|---:|---:|---:|
|9|137|162|114|152|40|
|10|184|642|152|228|0|
|11|241|2050|194|268|0|

This proves (3) in all three levels. No six-peg path enumeration enters the certificate. The [separate path test](../../checks/verify-six-replay-cover-paths.py) samples 1,051 actual paths with 2,836 chronological and 2,356 cumulative checks. It is a diagnostic only.

Use the [supporting-line induction](six-replay-tail.md#6-a-single-finite-supporting-line-suffices-for-towers) at index $5=9-4$. The upper knot is $\binom{12}4=495$, the preceding one is 330, and the intercept is 15293. Up to 242 the line follows from $\Gamma_6(n)\ge n$. A first essential failure beyond 495 would give the finite input to the induction and hence all subsequent supporting lines, a contradiction. [six_from_credit](../../lean/HanoiReplayCoverCredit.lean) proves the implication for towers conditional on the high prices and the finite line.

~~~sh
lake build HanoiReplayCoverCredit
lake env lean checks/CheckReplayCoverCredit.lean
python -S checks/verify-six-replay-credit.py
python -S checks/verify-six-replay-cover-paths.py
~~~
