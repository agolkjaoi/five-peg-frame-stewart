# Six pegs from level 12 by counting intervals at several costs

**Update.** The [later proof candidate](six-replay-five.md) combines the positive-index prices and the five-peg capacity check for all sizes. The cutoffs below describe this stage of the argument.

[日本語](../six-replay-covers.md) · [Earlier reduction](six-replay-tail.md) · [Lean](../../lean/HanoiReplayCovers.lean) · [Levels 14–60](../../checks/verify-six-replay-covers.py) · [Level 13](../../checks/verify-six-replay-restart.py) · [Level 12](../../checks/verify-six-replay-order.py)

**Manuscript result.** The uncapped replay price $Q_6(l)$ holds for $l\ge12$. Thus a first six-peg failure of Grosu's essential-path formula, if any, lies in
$$
 \boxed{71\le n\le S_{12}=\binom{15}4=1365}.
$$
This leaves seven prices $5\le l\le11$ after the [computer-assisted first price](six-price-zero.md). A separate sufficient target for **tower optimality alone** is
$$
 \boxed{512n\le \Gamma_6(n)+394\,749\qquad (773\le n\le1365).} \tag{1}
$$
That inequality is open. The size cutoff concerns a first essential failure, not a first tower failure. Lean proves the interval split (3) for arbitrary peg counts, the descent with a preparation and the implication from the prices and (1) to optimality. The extraction of the paths, counting argument and earlier asymmetric input are manuscript proofs. The numerical tests use exact arithmetic.

## 1. The part of the earlier proof we need

Use [§2 of the earlier proof](six-replay-tail.md#2-setup-and-a-sharper-size-estimate), including its inequality (3). Its inputs include the [four-peg asymmetric bound](replay-corner.md), the [two cuts](replay-packets.md) and the [five-peg theorem](five-exact.md). Levels at least 61 already follow there. Sections 1–7 handle $14\le l\le60$. Sections 9 and 10 cover $l=13$ and $l=12$ respectively. Write
$$
 E_q(n)=(F_q(n)-1)/2\quad(n>0),\qquad E_q(n)=0\quad(n\le0),\qquad E=E_5 .
$$
Here $F_q$ is the Frame–Stewart cost and $\Gamma_q$ is the least length of a legal path moving every disk, with free endpoints. In particular $E_4,E_5$ are exact costs before a tower's bottom can depart. Put
$$
 \mu=2^{l-3},\quad T_s=\binom s3,\quad C=\mu T_l-E(T_l),\quad
 J=2l-1,\quad P_0=T_l-4l+1,\quad K=T_{l+1}+J,\quad L_*=\mu K-C.
$$

In a failed pair the right low group $G$ consists of $k\ge P_0$ ordinary disks initially on the private peg $P$ and $g\le J$ shared disks initially on the four common pegs, with $k+g\le K$. Ordinary disks are $u_1,\ldots,u_k$ in increasing size. Before the cut $v$, upper moves use only common pegs. Each such move **requests** both its endpoints clear of $G$. Move $t\le v$ is the first departure of $u_k$. All of $G$ are off $P$ immediately afterwards. Count $L$ moves of $G$ strictly before $v$.

Keep $j$ low shares on the left. Let $W$ be the cost in extra moves on the four common pegs of clearing the requests in order and finishing on the designated peg. By the earlier proof it suffices to show
$$
 W\le L-\mu(k+g)+C+2\mu j. \tag{2}
$$
Consequently $L<\mu(k+g)-C\le L_*$ by taking $j=0$. We have $L\ge E(k)$ and $E(m)\ge\mu m-C$ for all $m$, so $g>0$. If all of $G$ are on $P$ at any board through $v$, a forward or reverse departure costs $E(k+g)$ by [the evacuation argument](replay-frontier.md#5-an-evacuation-in-either-time-direction). We may therefore assume at least one disk outside throughout.

Scan the requests, ending an interval as soon as their union covers the four common pegs. Restart **with** its last request. Ignore the final incomplete interval when counting. The duration of a complete interval is the number of $G$ moves strictly between its endpoint requests. Durations count disjoint letters. Each is positive, since a fixed outside disk blocks its peg. On a contiguous request word with $\rho$ complete intervals, the [representative construction](replay-frontier.md#7-from-a-word-of-requests-to-a-left-preparation) costs at most
$$
 (\rho+3)F_4(j).
$$
Gather to a peg missed up to the first completion for at most $2F_4(j)$, change as a tower at most once per completion, then transfer to the designated peg. All other retained common residents are larger. When starting at a shared boundary request, include it again in the constraints on the tower, copying the request itself only once.

## 2. What a short interval says about both endpoints

Take **any projection** of $G$, ordered by increasing size. In an interval of duration at most $x$, let $r$ be the one-based rank of the largest projected disk moving to or from $P$ there, or zero if none. At one side of its move, all first $r$ are off $P$. Each must move during the interval, since a stationary disk there would preclude the cover. Among ranks above $r$, let $u$ be the number outside. Their identities are fixed as a set. They too must move, entirely on the four common pegs. Thus
$$
 \Gamma_5(r)+\Gamma_4(u)\le x . \tag{3}
$$
This distinguishes the disks that can be gathered cheaply from the ones that can simply be omitted.

At either endpoint the first $m$ disks, after omitting the high outsiders among them, form a tower on $P$ except for a top of at most $r$ disks. Two common pegs are clear there. Section 3 bounds gathering the top by $c\Gamma_5(r)$ with $c=6$ for $l\ge15$ and $c=5$ for $l=14$. Define
$$
 \phi_x(m)=\max\left(0,\min_{\substack{0\le u\le m\\\Gamma_4(u)\le x}}
 \{E(m-u)+c\Gamma_4(u)-cx\}\right). \tag{4}
$$
It increases weakly in $m$ and decreases weakly in $x$. The new choice $u=m$ when increasing $m$ cannot lower a positive value, since if admissible so was omitting all disks at the preceding size.

From either endpoint, in either time direction, reaching a board with the first $m$ all off $P$ costs at least $\phi_x(m)$ projected moves. Prepend the reverse of the gathering. The retained bottom must depart in the resulting path, so the original path pays at least $E(m-u)-c(x-\Gamma_4(u))$. If $u>m$ the asserted bound is zero. The same estimate holds **before** the imminent first departure of a retained bottom which has stayed on $P$, by appending that departure and counting it on both sides. These artificial preparations are solely for lower bounds.

## 3. Gathering with two common pegs clear

We use the [arbitrary four-peg gathering bound](replay-packets.md#3-a-paid-share-is-necessary) $2F_4(n)$. With an initially empty auxiliary peg distinct from the target the bound becomes $\tfrac32 F_4(n)$. Indeed take an optimal split $n=z+w$, $w>0$. Gather $z$ small disks onto that peg, gather $w$ larger ones on the other three pegs for at most $2^w-1$, and return the small tower. The bound is $3F_4(z)+2^w-1$.

On five pegs with at least two initially empty pegs, gathering to **any** target costs at most $2F_5(n)$. Gather $z$ recursively onto an empty auxiliary, gather $w$ on four pegs and return $z$, costing at most $3F_5(z)+2F_4(w)$. For the final target $P$ with two *common* pegs empty, the remaining four pegs still have an empty auxiliary. Now $3F_5(z)+\tfrac32 F_4(w)=\tfrac32 F_5(n)\le6\Gamma_5(n)$. The distinction between an arbitrary target and $P$ matters when the small disks are gathered recursively.

For level 14 we need only $n\le482$. The following finite recurrence certifies $5\Gamma_5(n)$ without enumerating boards. All costs start at zero. Minima run over $z+w=n,\ w>0$.

* $A(n)$ is a four-peg upper bound with arbitrary target. Minimize over $2F_4(n)$, also $F_4(n)$ for $n\le5$ by the [small corner lemma](../../lean/HanoiCornerPreparation.lean), and
$$
 A(z)+2F_4(z)+2^w+2^{w-1}-2 .
$$
To see the last option, if any large disk is off target, park the small ones on a non-target peg containing at least one such disk. Gather the other large ones by a three-peg pass costing at most $2^{w-1}-1$. Move the small tower to a third peg, gather all large ones by a second pass costing at most $2^w-1$, and return the small tower. If all large ones are on target already, just gather the small ones to target.
* On four pegs with an empty auxiliary, take $A'(n)$ to be the minimum of $A(n)$ and $A(z)+F_4(z)+2^w-1$.
* On five pegs with two empty pegs and arbitrary target, take $D(n)=\min(D(z)+F_5(z)+A(w))$.
* With both empty pegs distinct from the target, take $H(n)=\min(D(z)+F_5(z)+A'(w))$. The checker verifies $H(n)\le5\Gamma_5(n)$ at every required size.

Here $\Gamma_4(n)=(E_4(n)+4)/2$ from $n=3$ and $\Gamma_5(n)=(E(n)+5)/2$ from $n=4$. At smaller sizes use $n$.

## 4. The observation and the unspent moves

Choose an integer $j_*$ as specified in §7. Set $T=F_4(j_*)$. Let $\beta$ be the final request of the last complete interval of duration $<T$, or the initial board if there is none. Use the board at the request, whose low positions do not change during it. We check
$$
 E(k)+\phi_{T-1}(k+g)\ge\mu(k+g)-C . \tag{5}
$$
Thus $\beta<t$. Otherwise the request is strictly after the low move $t$, and (4) in reverse to the board just after $t$ adds to the independent ordinary cost $E(k)$, contradicting the bound on $L$.

Let $e$ shares have touched $P$ by $\beta$, let $b=g-e$, and project to $G'$ consisting of those $e$ and the $k$ ordinary disks. Put $M=k+e$ and $m_0=\mu M-C$. Each included share is smaller than the next unstarted ordinary disk. In particular the bottom of $G'$ is $u_k$.

We allow two ways of following the requests.

1. Copy $j\le b$ untouched shares through $\beta$ with the upper moves, then use a tower for the remaining requests. This is a legal projection on the common pegs. Let $A_0$ be the number of copied low moves. Count only the complete intervals **after** $\beta$, starting the scan again with the boundary request. All counted durations are at least $T$.
2. Start with a tower at the beginning, using any $j\le g$. Set $A_0=0$ and count **all** intervals. This permits using shares that later touched $P$.

Omit from the count for the moment the at most one interval straddling move $t$. For $x\ge T-1$ let $D_x$ be the **sum of the durations** of all counted intervals of duration at most $x$. On the first route these durations and $A_0$ use disjoint letters. On both routes they may include moves outside $G'$.

For $1\le s\le K$ choose $w_s$ least positive with $E_4(w_s)\ge E(s)$ and set $a_s=s-w_s+1$. Put
$$
\begin{aligned}
 U&=\max\left(3,\max_s\{E(s)-\phi_{T-1}(s)-\phi_{T-1}(a_s)-E(a_s-J)\}\right),\\
 B_x'&=\max\left(3,\max_s\{E(s)-\phi_x(s)-\phi_x(a_s)
      -\min(\phi_x(a_s),E(a_s-J))\}\right),\\
 B_x&=\min(L_*,B_x'),\qquad B_0^*=B_{T-1}.
\end{aligned} \tag{6}
$$

**Cumulative bound.** On either route,
$$
 L-A_0\ge m_0-U,\qquad L-A_0-D_x\ge m_0-B_x. \tag{7}
$$
The same fixed deficit works no matter how many intervals were removed.

**Proof.** For the first inequality take $\alpha=\beta$, no removed intervals and endpoint parameter $T-1$. For the second, remove the intervals counted by $D_x$ and take as $\alpha$ the last end of a removed interval before $t$, or $\beta$ if there is none. This gives $\beta\le\alpha<t$. Indeed on the second route the interval ending at $\beta$, if present, is itself removed. No removed letters occur strictly between $\alpha$ and $t$. Ignore everything from $t$ onwards. If $\alpha$ is the initial board with no endpoint witness, $e=0$ and the ordinary bound $E(k)$ suffices.

At $\alpha$, let $d$ ordinary disks have departed and $a=d+e$. In $G'$ exactly the last $M-a$ ranks are the **unstarted ordinary disks**, all on $P$. Let $p$ count the unremoved $G'$ moves up to $\alpha$. This avoids all $A_0$ letters. Immediately after the first departure of $u_d$, or initially for $d=0$, all first $a$ disks of $G'$ are off $P$. Indeed the smaller ones must clear the peg and larger shares could not have entered it before that departure. Call this the intermediate board.

In the first inequality the path to that board costs $E(d)$ or more, and from $\alpha$ backwards to it costs at least $\phi_{T-1}(a)$. Hence $p\ge E(a-J)+\phi_{T-1}(a)$. For the second inequality,
$$
 p\ge\min(E(a-J),\phi_x(a))+\phi_x(a). \tag{8}
$$
Use the last removed endpoint before the intermediate board, or the original start if none. On the other side use the first removed start after the board, or $\alpha$ if none. The two portions are disjoint and unremoved. Both endpoints of every removed interval qualify for (4). If the board lies in a removed interval, every one of the first $a$ moves in that interval, so $\Gamma_5(a)\le x$ and $\phi_x(a)=0$ by $u=0$ in (4). This includes coincident boundaries.

Now work **from $\alpha$ onwards**. For every $s>a$ let $N_s$ be the number of $G'$ moves from $\alpha$ strictly before the first departure of rank $s$. We prove
$$
 p+N_s+\Delta\ge E(s),
 \qquad \Delta=U\ \text{or}\ B_x' . \tag{9}
$$
If $a=0$ the tower is ordinary. Otherwise proceed in increasing rank. For $s-a<w_s$ we have $a\ge a_s$. Apply (4) at $\alpha$ to the first $s$ ranks, including the waiting bottom, and add the bound for $p$. This is exactly (6). For $s-a\ge w_s$ apply [the uniform descent](six-replay-tail.md#3-a-uniform-allowance-for-a-tower-with-outsiders) with allowance $p+\Delta$. The high disks start on $P$ at $\alpha$. Either a peg is missed and $E_4(s-a)\ge E(s)$, or a smaller high rank supplies (9) with **the same allowance**. The bound $\Delta\ge3$ covers the small ranks. The [Lean lemma prepared_descent](../../lean/HanoiReplayCovers.lean) performs this induction given the preparation witnesses and numerical alternatives. If (4) vanishes, the prefix and allowance alone suffice at that rank.

At $s=M$ we obtain (7) since $E(M)\ge m_0$. Capping the second deficit at $L_*$ is legitimate because $m_0\le L_*$ and the remaining cost is nonnegative. This proves the cumulative bound.

## 5. From total duration to a count

Write $Y=L-A_0-m_0$ and $Z=Y+U\ge0$. Choose integers $x_0=T<x_1<\cdots<x_h$ stopping at $x_h\ge L_*$. Define
$$
 R_0=4+\sum_{i<h}(B_{x_{i+1}-1}-U)
       \left(\frac1{x_i}-\frac1{x_{i+1}}\right)+\frac{L_*-U}{x_h}. \tag{10}
$$
On the first route, with $\rho$ now including the possible straddling interval,
$$
 \rho+3\le R_0+Z/T . \tag{11}
$$
Indeed weight each cumulative duration $D_{x_{i+1}-1}$ by the corresponding reciprocal difference and add the total duration, excluding the straddler, divided by $x_h$. Each duration $d$ in $[x_i,x_{i+1})$ contributes $d/x_i\ge1$ by telescoping. All are below $L_*$. Apply (7), using the trivial deficit $L_*$ for the last term. The weights of $Z$ sum to $1/T$. The 4 includes the possible straddler and the three tower costs.

On the second route, if all durations are at least $d_0$ with $1\le d_0\le T$, prepend the bin $[d_0,T)$. Thus
$$
 \rho+3\le R_0+(B_0^*-U)(1/d_0-1/T)+Z/d_0. \tag{12}
$$
This use of **nested sums** avoids charging a move to two different intervals or adding a fresh evacuation deficit for every interval.

## 6. Paying for the tower

On the first route choose $j=\min(b,j_*)$ for $b>0$. Subtract $A_0$ from both sides of (2). The remaining budget is $Y+(2j-b)\mu$. Since $F_4(j)\le T$, (11) suffices as soon as
$$
 U+\lceil R_0\rceil F_4(j)\le(2j-b)\mu . \tag{13}
$$
This follows by spending at most $Z$ on the $Z/T$ term.

On the second route $Y=L-m_0\ge-\min(U,\mu e)$ using $L\ge E(k)$. If $b=0$ take $d_0=j=1$. By (12) and $B_0^*\ge U$, it suffices that
$$
 B_0^*+\lceil R_0\rceil\le 2\mu . \tag{14}
$$
We will also use the second route when $d_0=49$ and $b\le2$. From (12) we have $\rho+3\le R_0+B_0^*/49+Y/49$. For $j=\min(g,3)$ we have $F_4(j)\le5$. A sufficient test, covering either sign of $Y$, is
$$
 \min(U,\mu(g-b))+F_4(j)\bigl(\lceil R_0\rceil+B_0^*/49\bigr)
 \le (2j-b)\mu . \tag{15}
$$
Indeed for $Y\ge0$ the term proportional to $Y$ costs at most $Y$, and for $Y<0$ it can be dropped from the upper bound while retaining the indicated loss in the budget.

## 7. Numerical choices and the two thresholds at level 14

At $16\le l\le60$ take $j_*=l+4$ and $x_{i+1}=2x_i$. At $l=15$ take $j_*=18$ and $x_{i+1}=x_i+\lfloor x_i/16\rfloor+1$. Use (13) for every $b\ge1$ and (14) for $b=0$.

At $l=14$ take $x_{i+1}=x_i+\lfloor x_i/48\rfloor+1$. Decide which observation to use **before** defining $e,b$.

* If any complete interval has duration below 49, take $j_*=10$, so $T=49$. In the interval ending at $\beta$ the $b$ untouched shares stay on the common pegs and must all move. Thus $\Gamma_4(b)<49$ and $b\le16$ since $\Gamma_4(17)=50$. Apply (13) up to 16 and (14) at zero.
* Otherwise take $j_*=21$ so $T=321$. Use (13) for $3\le b\le27$, and (15) for $0\le b\le2$. The assumption of this branch gives the lower bound 49 for **every** complete interval, including those before $\beta$.

| $l$ | $K$ | $T$ | $U$ | $B_0^*$ | $\lceil R_0\rceil$ | range in (13) | least slack in (13) |
|---:|---:|---:|---:|---:|---:|---:|---:|
|14|482|49|934|934|109|1–16|1005|
|14|482|321|4750|5508|80|3–27|290|
|15|589|225|3850|4190|110|1–29|72|
|16|711|289|4746|5342|169|1–31|3277|
|60|36109|18433|577514|577514|1391|1–119|144115188075276967|

For example at $l=15,\ b=29$ the budget is $7\cdot4096=28672$ and the charge is $3850+110\cdot225=28600$. At $l=14$ the second observation alone would fail (13) for $b=1$. The first test supplies precisely the missing information in that case.

The [checker](../../checks/verify-six-replay-covers.py) evaluates (5) directly at level 14. Above it, $\phi_{T-1}(P_0)\ge\mu J$ suffices. It tests all ranks in (6) and all required packet sizes in (13)–(15). For (4), merge the sorted increments of $E$ and $c\Gamma_4$, preferring $E$ on ties. If the first $m$ contain $u$ increments of the latter, cap $u$ at the last index with $\Gamma_4(u)\le x$. This simply removes an unavailable tail of that list. The checker verifies convexity and compares with direct minimization on small inputs. It uses 2,478 endpoint tables and 25,690,535 scalar rank tests. No six-peg path search is involved.

## 8. Consequences and scope

Apply the [supporting-line induction](six-replay-tail.md#6-a-single-finite-supporting-line-suffices-for-towers) at index $8=12-4$. The preceding knot is 1001, the upper knot is 1365 and the intercept is 394749. Up to 772 the line follows from $\Gamma_6(n)\ge n$. Thus (1) suffices for all towers by **six_from_covers**. A first essential failure beyond 1365 would imply (1) and hence all subsequent essential supporting lines, a contradiction. The lower endpoint 71 uses the [existing initial range](free-slots.md).

The Lean theorem **cover_split** proves the structural part of (3) on $q$ pegs with $q-1$ common pegs, giving $\Gamma_q(r)+\Gamma_{q-1}(u)$. The cumulative proof and the reciprocal weights do not prescribe a number of observation times. Extension to another peg count also requires the relevant lower-peg prices, descent and a way of preparing the top at both endpoint boards. With more occupied common pegs those costs require a new check. No general-peg theorem is claimed here.

~~~sh
lake build HanoiReplayCovers
lake env lean checks/CheckReplayCovers.lean
python -S checks/verify-six-replay-covers.py
python -S checks/verify-six-replay-tail.py
~~~

## 9. Level 13 by delaying the switch to a tower

Here $\mu=1024,\ J=25,\ P_0=235,\ K=389$. Use $c=49/10$ in (4), rounding the final value **up** since move counts are integers. The recurrence in §3 verifies $10H(n)\le49\Gamma_5(n)$ through 389. The [additional checker](../../checks/verify-six-replay-restart.py) verifies all tests below. It also checks
$$
 E(k)+\Gamma_5(k+g)\ge\mu(k+g)-C .
$$
There can be no complete interval starting after $t$. From just after $t$ through such a completion every low disk must move, since all start that portion outside. This would contradict the strict bound on $L$. An interval straddling $t$ is still possible.

### Two preliminary tests

Take (10) with $x_{i+1}=x_i+\lfloor x_i/48\rfloor+1$. Use (5) directly in both rows.

| $j_*$ | $T$ | $U$ | $B_0^*$ | $\lceil R_0\rceil$ | $b$ covered by (13) |
|---:|---:|---:|---:|---:|---:|
|10|49|899|899|91|1–14|
|17|193|2913|3196|71|4–17|

Apply the first row. It also satisfies (14). In any remaining case $b\ge15$. Thus **all** complete intervals cost at least $\Gamma_4(15)=34$. Indeed all intervals below 49 finish by the first observation and the untouched shares must move on the common pegs in each.

Take a fresh observation using the second row and redefine $b$ there. For $0\le b\le3$ use (15) with 34 replacing 49 and $j=\min(g,4)$. It remains to treat $b\ge18$ at this second observation.

### Stop copying as late as possible

Let $\gamma$ be the last endpoint completing an interval before $t$ at which at least 17 shares have still never touched $P$. Allow the initial board. It is at or later than the second observation. Order shares by first touch of $P$, putting those never touching last and breaking ties arbitrarily. Copy the last 17 through $\gamma$ for $A_0$ moves, then gather them and follow the remaining requests as one tower. This is legal because the 17 stayed on the common pegs throughout the copied prefix.

Let $N$ be the number of complete intervals after $\gamma$ ending before $t$ and $\epsilon$ indicate a straddler. The total extra cost is at most
$$
 A_0+S+fN,\qquad f=F_4(17)=193,\qquad S=A(17)+(1+\epsilon)f=329+(1+\epsilon)f .
$$
Here $A$ is the arbitrary four-peg gathering bound of §3. All $N$ intervals cost at least $f$. Let
$$
 e=g-17,\quad Y=L-A_0-\mu k+C\ge0,\quad V=(34-g)\mu .
$$
Nonnegativity uses the ordinary prefix, which is disjoint from the copied shares. The target in (2) becomes $S+fN\le V+Y$.

For $x\ge f$ count the total duration $D_x$ of the $N$ intervals with duration at most $x$. If any are counted, **at the last such endpoint** the first $e$ shares in the touch order have all touched $P$. This need not hold at $\gamma$. Apply the proof of (8)–(9) there to those $e$ shares and the ordinary disks. The copied letters are disjoint, the last removed endpoint exists, and the required order relative to the next unstarted ordinary is known there. Thus
$$
 D_x\le\max(0,Y+B'_x(e)-\mu e).
$$
Here $B'_x(e)$ means the second maximum in (6) with $J$ replaced by $e$ and the rank limit reduced to $K-17$, since $k+e\le K-17$. The maximum with zero covers the case of no removed interval.

Also the total duration of these $N$ intervals is at most $Y+H_\epsilon$, where
$$
 H_0=L_*-\mu g,\qquad H_1=\lfloor L_*/2\rfloor-\mu g.
$$
For $\epsilon=1$, the straddling interval contains a board with all $k+g$ outside and therefore costs at least $\Gamma_5(k+g)\ge(\mu(k+g)-C)/2$. Subtract this from $L-A_0$. For $\epsilon=0$ just use $k+g\le K$.

### An integer test at one value of the spare budget

Put $x_0=f$, $x_{i+1}=x_i+\lfloor x_i/240\rfloor+1$ up to $x_h\ge L_*$. The telescoping argument gives $N\le R(Y)$ with
$$
 R(y)=\sum_{i<h}\left(\frac1{x_i}-\frac1{x_{i+1}}\right)
 \max\{0,y+\min(H_\epsilon,B'_{x_{i+1}-1}(e)-\mu e)\}
 +\frac{y+H_\epsilon}{x_h}.
$$
The function is nondecreasing and $fR$ has slopes at most one. Set
$$
 q=\left\lfloor\frac{V-S}f\right\rfloor,\qquad y_*=S+f(q+1)-V.
$$
It suffices to check **$R(y_*)<q+1$**. Up to $y_*$ integrality gives $N\le q$. Above it, $fR$ cannot grow faster than the budget. The Lean lemma **integer_switch** applies to $\lfloor fR(y)\rfloor$ at integer arguments.

All 16 choices of $18\le g\le25$ and $\epsilon=0,1$ pass. In the closest case $g=25,\epsilon=0$, we have $V=9216,\ S=522,\ q=45,\ y_*=184$ and $R(184)\le45.710$. Then $522+45\cdot193=9207\le9216$. The moving observation, the tighter initial gathering and the integer step are all useful here. This completes level 13.

~~~sh
python -S checks/verify-six-replay-restart.py
~~~

## 10. Level 12 by ordering the durations

Now $\mu=512,\ J=23,\ P_0=173,\ K=309$. The [duration checker](../../checks/verify-six-replay-order.py) uses all these ranks. We give the details since this step needs both the time order of the requests and the order of their costs. The interval scan itself never changes.

### Stronger preparation and descent

Replace the two-pass option for $A(n)$ in §3 by
$$
 A(z)+F_4(z)+\max\{2^w-1,\ F_4(z)+2^{w-1}+2^{\max(0,w-2)}-2\}.
$$
Of the three non-target pegs, choose one containing neither of the largest two among the $w$ large disks (exclude just one disk if $w=1$). Gather the small disks onto it. If it had no large residents, one pass and a return suffice. Otherwise the first pass involves at most $w-1$ disks. After moving the small tower away, the two largest are already on target and can be left fixed. Hence the second pass uses at most $w-2$ disks. This gives $A(15)=177$. Recompute $A',D,H$ as in §3 with this new option.

In (4) subtract the actual gathering bound. With $r(y)=\max\{i\le K:\Gamma_5(i)\le y\}$ use
$$
 p_x(m)=\max\left(0,\min_{\substack{0\le u\le m\\\Gamma_4(u)\le x}}
 \{E(m-u)-H(r(x-\Gamma_4(u)))\}\right).
$$
The checker verifies $H$ is nondecreasing and $H(i)\ge E(i)$. Thus $p_x(a)=0$ whenever $\Gamma_5(a)\le x$ as required in (8). For increasing $m$ the least minimizing $u$ cannot decrease. For $u<v$, the difference $E(m-u)-E(m-v)$ is nondecreasing in $m$ by convexity. The other terms are independent of $m$.

There is another gain in the branch of (9) where a peg is missed. All $s-a$ high disks start on $P$ at $\alpha$. **Before the first of them leaves**, at least $p_x(a+1)$ moves of the low $a$ are required. The four-peg lower bound $E_4(s-a)$ counts only high moves. Hence, for the given $a$, the direct lower bound to use in the deficit computation is
$$
 Q_x(s,a)=\max\{p_x(s),E_4(s-a)+p_x(a+1)\}.
$$
More precisely, if $p_x(s)$ suffices apply it directly. If the second term suffices, restart the uniform descent immediately before the first high departure, adding the moves up to that board to the prefix credit. Every high rank is still on $P$ then. The missed-peg branch now suffices, and every recursive call uses the same enlarged credit. This avoids assuming that the four-peg bound holds when no peg is missed.

For $0\le e\le J$ replace $B'_x$ by
$$
 B(x,e)=\max\left(3,\max_{\substack{1\le s\le k_{\max}\\0\le a<s}}
 \{E(s)-Q_x(s,a)-p_x(a)-\min(E(a-e),p_x(a))\}\right). \tag{16}
$$
Use the analogous expression without the minimum, subtracting $E(a-e)$, for $U$. Initially use $e=J,\ k_{\max}=K$. In (16) values $a<a_s$ cannot contribute a positive deficit. The function increases weakly in $x$. Most importantly, the proof of (7) works for **any selected set** of complete intervals ending before $t$ of individual duration at most $x$. Only the last selected endpoint and the selected intervals nearest to the intermediate board enter the proof. The $e$ included shares must all have touched $P$ by that last endpoint.

### Preliminary tests

As in §9, check (5) and the exclusion of a complete interval starting after $t$. Use $x_{i+1}=x_i+\lfloor x_i/20\rfloor+1$ in (10).

| $j_*$ | $T$ | $U$ | $B_0^*$ | $\lceil R_0\rceil$ | $b$ covered by (13) |
|---:|---:|---:|---:|---:|---:|
|6|17|172|172|70|1–9|
|15|129|1144|1407|51|3–14|

The first row also covers $b=0$ by (14). Thus all intervals in a remaining case cost at least $\Gamma_4(10)=14$. In the second row use (15) with 14 replacing 49 and $j=\min(g,3)$ for $b\le2$. We may now assume at least 15 shares untouched at the second observation.

### An inequality for every subset of intervals

Repeat the delayed switch of §9 with 15 in place of 17. Thus $\gamma$ is the last pre-$t$ completion with 15 or more shares untouched, allowing the initial board. Copy the last 15 in order of first touch through $\gamma$. There are $N$ further completions before $t$, of durations at least $f=129$, and $\epsilon$ straddlers. At each of the $N$ endpoints there are at most 14 shares still untouched. Put
$$
 S=177+(1+\epsilon)f,\quad V=(30-g)\mu,\quad
 Y=L-A_0-\mu k+C,\quad H_\epsilon=\lfloor L_*/(1+\epsilon)\rfloor-\mu g .
$$
The target is again $S+fN\le V+Y$. Any nonempty subset of the $N$ intervals, with maximum duration $x$ and sum $D$, satisfies
$$
 D\le Y+B(x,g-15)-\mu(g-15),\qquad D\le Y+H_\epsilon . \tag{17}
$$
For the first bound take the first $g-15$ shares in order of touch. They are disjoint from the copied set. Use $k_{\max}=K-15$ in (16). For the second use the full-duration cap of §9.

Write $V-S=fq+r,\ 0\le r<f$. If the target fails, $N\ge q+1$. Delete the cheapest $N-q-1$ intervals. For any nonempty subset of the surviving $q+1$ take its union with the deleted intervals in (17). This keeps the maximum duration unchanged and adds at least $f(N-q-1)$ to the sum. Since $Y<f(N-q)-r$, both bounds now hold with **$y=f-r-1$ in place of $Y$**. The algebra is [drop_cheapest](../../lean/HanoiReplayCovers.lean).

Sort the survivors by duration $d_1\le d_2\le\cdots$. Given lower bounds $s$ on the preceding sum and $d$ on $d_i$, (17) forces
$$
 B(d_i,g-15)\ge s+d+\mu(g-15)-y .
$$
Start $d$ at $f$ or the preceding lower bound, whichever is larger. Find by binary search the first argument at least $d$ satisfying this test, taking $L_*$ if none smaller exists. Replace $d$ by this lower bound and repeat three times. Each update is valid separately. Then increment $s$ by $d$. Once $s>y+H_\epsilon$, that many intervals are impossible. No assertion of convergence is needed.

For $15\le g\le22$ both values of $\epsilon$ give at most $q$ survivors. For $g=23,\epsilon=1$ at most 21 survive, whereas $q=24$. At $g=22,\epsilon=0$ the upper bound and $q$ are both 29.

### The last case, $g=23,\epsilon=0$

Let $L_t$ count $G$ moves strictly before $t$. In inequality (1) of the [earlier reduction](six-replay-tail.md#2-setup-and-a-sharper-size-estimate), the omitted low prefix can be counted at $L_t$ in place of $E(k)$. All of $G$ belong to the retained $k+r$ there, and the upper prefix estimate uses disjoint disks. Since the earlier live share count is at least $g$, failure requires
$$
 0\le y=L_t-A_0-\mu k+C\le z=L_t-\mu k+C
 <(24-g)\mu-2,\qquad z\le509. \tag{18}
$$
Here $y\le Y$ and it suffices to pay $S+fN$ from $V+y$.

Assume $y\le h$, initially $h=509$. Use all $N$ intervals in duration order. At the last **chronological** endpoint of the $i$ cheapest, let $b$ shares be untouched. In each of the $i$ intervals these shares move on four pegs, so $i\Gamma_4(b)\le h$. Indeed all such share moves are disjoint from the copied prefix and from the ordinary cost $E(k)$. Define
$$
 b_i=\max\{0\le b\le14:i\Gamma_4(b)\le h\}.
$$
At least $g-b_i$ shares have touched $P$ by that endpoint. Use exactly the first $g-b_i$ of them. Some may be among the 15 copied ones, so **restore the copied letters in the lower-bound calculation**. Applying the subset proof just to the pre-$t$ path now gives
$$
 \sum_{j=1}^i d_j\le509+B(d_i,g-b_i)-\mu(g-b_i).
$$
Use $k_{\max}=K-b_i$. The total duration is at most $509+L_*-\mu g$. Run the same successive lower-bound calculation with these tests. If payment fails then $y\le306+129N-3584-1$. The three rows below therefore follow in order.

| assumed upper bound $h$ | resulting upper bound on $N$ | next upper bound on $y$ |
|---:|---:|---:|
|509|27|204|
|204|26|75|
|75|23|$-312$|

The last row contradicts $y\ge0$. Lean checks the implication **adaptive_23** given the three count bounds. This proves level 12.

~~~sh
python -S checks/verify-six-replay-order.py
python -S checks/verify-six-replay-cover-paths.py
~~~

The [separate path test](../../checks/verify-six-replay-cover-paths.py) samples 1,051 legal low paths with 3,865 complete intervals and 2,356 cumulative tests. It exercises the geometry of the delayed switch and (8)–(9) on small boards. It is independent of the numerical proof.
