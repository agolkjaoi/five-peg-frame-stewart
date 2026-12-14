# Six-peg replay at level 7

**Update.** The [later proof candidate](six-replay-five.md) combines the positive-index prices and the five-peg capacity check for all sizes. The cutoffs below describe this stage of the argument.

[日本語](../six-replay-seven.md) · [One interval](six-replay-credit.md) · [Successive slopes](six-replay-slopes.md) · [Checker](../../checks/verify-six-replay-seven.py) · [Conditional Lean conclusion](../../lean/HanoiReplaySeven.lean)

**Manuscript result.** The uncapped replay price $Q_6(l)$ holds from $l=7$. With the [initial price](six-price-zero.md), the two remaining levels are 5 and 6. A first failure of the essential-path prediction, if any, is in
$$
 \boxed{71\le n\le210}.
$$
For tower optimality alone the following one line would suffice. It remains open.
$$
 \boxed{16n\le\Gamma_6(n)+1373\qquad (108\le n\le210).}
$$
The interval refers to essential paths. There is no claim here that a first tower counterexample must have at most 210 disks.

## 1. Inputs and the part after the last departure

Use the notation of [the interval proof](six-replay-credit.md) and [the two prices](six-replay-slopes.md). The present constants are
$$
 \mu=16,\quad J=13,\quad K=69,\quad L_*=719,\quad
 (C_0,\ldots,C_4)=(1,5,25,105,385).
$$
There are $k$ ordinary disks initially on the private peg $P$ and $g$ shares initially on the four common pegs. The ordinary bottom departs for the first time at $t$. Let $L_t,L$ be the low costs strictly before $t,v$ respectively, with $v\ge t$. Define
$$
 z=L_t-16k+385,\quad y=z-A_0,\quad Y=L-16k+385-A_0,\quad V=16(2j-g),
$$
where $j$ shares are copied through the chosen switch for $A_0$ moves. With $N$ completions in the remaining requests before $t$ and $c$ straddlers, the target, in the absence of any further complete interval, is
$$
 A(j)+(N+1+c)f(j)\le V+Y,\qquad f=F_4 .\tag{1}
$$
As before, in a failure $1\le g\le13,\ k+g\le69,\ L<16(k+g)-385$. By [§3 of the slope proof](six-replay-slopes.md#3-numerical-setup), with $s_0$ the original number of small shares, failure requires $A(s_0)>16g$ and $z+16g+(s_0-g)\le221$. Define
$$
 h(g)=\min(16g-1,\ 221-16g-(a_g-g)),\qquad
 a_g=\min\{a\ge g:A(a)>16g\}.
$$
Thus $0\le y\le z\le h(g)$ and $Y\le16g-1$. At $g=10,11,12,13$ the respective caps on $z$ are $56,41,25,9$.

A complete interval entirely after $t$ is now possible in the numerical relaxation. Scan the post-$t$ requests afresh. If there are $q>0$ completions, the first costs, counting from just after $t$, at least $G(k+g)$ by the peak observation. The remaining ones each cost at least one. The checker verifies that a negative
$$
 \delta=E(k)+G(k+g)-16(k+g)+385
$$
requires $g=12,13$, satisfies $\delta\ge-14$ and obeys $\delta+\min_e(2e+\Gamma_4(g-e))\ge0$. In particular there can be no complete interval before $t$. Otherwise the shares touched by its end each enter and leave $P$ by $t$, and the others move on four pegs in it. These costs are additional to $E(k)$.

Now keep just one share from the start. Pay at most $q+3$ for its motion, including one initial move, a possible change between the two scans and the final placement. Its budget is at least $32+\delta+q-1$. This proves the price in this case. In the rest, the whole post-$t$ request set misses a common peg.

## 2. A switch at a touch, and the straddler

Here and below a share is touched once it has visited $P$. At a switch with $e$ touched and $b=g-e$ untouched, copy some of the untouched through that board. For all the lines of [the preceding paper](six-replay-slopes.md#4-two-prices-at-each-endpoint), $e$ is a valid initial credit. The $e$ entries are separate from the copies. If there is another complete interval after this board finishing before $t$, the one-step estimate gives
$$
 y\ge e+8e+G(b).
$$
Indeed take the ordinary bottom for the future departure. The $b$ omitted shares, outside at the observation, are all active by the end of the complete interval.

If instead the complete interval straddles $t$, apply the same estimate **through its end**. Use the tail in [gate_step](../../lean/HanoiReplaySlopes.lean). The departure at $t$ was subtracted in its definition, so we now have
$$
 Y\ge 1+e+8e+G(b).
$$
More generally, after any pre-$t$ endpoint with half-slope credit $Z(3)$ and $e$ touched, the straddler gives $Y\ge1+Z(3)+8e+G(g-e)$. Previous pre-$t$ bounds on $y$ are also bounds on $Y-1$ whenever there is a straddler. These statements do not assume that the straddler has the minimum duration used for earlier intervals.

### Ten to twelve shares

Set $j=g-4$. If at most three shares are touched before $t$, copy $j+1$ through the board just before $t$. The post-$t$ requests are incomplete, so $A(j+1)+f(j+1)\le V+32$ suffices. If exactly four are touched, copy $j$ through that board. The eight entry and exit letters give $y\ge8$, and $A(j)+f(j)\le V+8$.

Otherwise copy $j$ shares up to **just before the fifth share first enters**. Scan the remaining requests from there. Four are touched and all copied shares are still untouched. If there is no completion, use the same eight-letter bound. A lone straddler is paid because $A(j)+2f(j)\le V+36+G(j)$. With a pre-$t$ completion, $y\ge36+G(j)$. This is already impossible for $g=11,12$.

For $g=10$ we have $j=6,\ V=32,\ A(6)=19,\ f(6)=17$. One pre-$t$ completion and at most one straddler cost at most 70, paid by $32+42$. At the first pre-$t$ completion at least five shares have been touched. If the count is $a$, the basic credit there is at least $a+\Gamma_4(10-a)=10$. A second pre-$t$ completion therefore forces $y\ge10+8a+G(10-a)\ge55$. Two completions and one straddler cost at most 87, exactly the available $32+55$. At a second completion with $a\ge5$ touched, the basic credit is at least $20-a$. A third would require $y\ge20-a+8a+G(10-a)>56$.

### Thirteen shares

Here $z\le9$, precluding a pre-$t$ completion by the share count of §1. If there is no straddler, start with ten shares for $A(10)+f(10)=110\le112$. At most four shares can touch before $t$. If at most three do, copy ten through the board before $t$ and use the same cost on the incomplete remainder. With four touched and a straddler, copy the other nine up to that board. Their copied cost is at most one since the eight entry and exit moves and $E(k)$ are separate. All thirteen shares are active in the straddler. Counting the ordinary departure too gives $Y\ge G(13)+1-1=16$. The cost $A(9)+f(9)=90$ fits in $80+16$.

## 3. A sharper initial budget when $1\le g\le9$

Return to the maximal $m$ and the delayed switch for $j\le m$ of [the interval proof](six-replay-credit.md#4-choosing-the-switch). Here
$$
 H(a)=\begin{cases}\max(2,E(a))&a\le35,\\ E(35)+8(a-35)&a>35.\end{cases}
$$
For $m=g$ take $y\ge0$. Otherwise consider the last pre-$t$ interval of duration below $f(m+1)$. At its end there are $b\le m$ untouched shares. Set $e=g-b$, $x=f(m+1)-1-\Gamma_4(b)$ and $u=\max(0,j-b)$. Project to all ordinary disks and the $e$ shares touched by the endpoint. This interval in projection has length at most $x$. At most $u$ of these $e$ shares have copied letters. If $u>0$, the switch is no later than the interval's start, since fewer than $j$ remain untouched by its end.

Let $d$ ordinary disks have departed by this endpoint, $a=d+e$, $O(d)=E(d)+{\bf1}_{d>0}$. The prefix before this interval, omitting copied letters, costs at least
$$
 P=\begin{cases}
 \max(0,O(d)-x)&G(a)\le x,\\
 O(d)+\max(0,G(a-u)-x)&G(a)>x .
 \end{cases}
$$
The first bound uses just the ordinary prefix. In the second case the peak for $d$ must precede the interval. From the peak to the end remove the $u$ possibly copied shares and apply the activation argument to the other $a-u$ disks. The suffix from the interval start in the original projection is disjoint from all copied letters. By [the one-interval bound](six-replay-credit.md#3-what-one-interval-pays),
$$
 y\ge 16e-H(a)+P .
$$
Minimize over $0\le b\le m$ with $x\ge0$ and $0\le d<K-g$, then take the maximum with zero. Denote the result by $b_0$.

## 4. One copied share in the cost-order bound

Use $j=m=1$ when $g=5,6,7$, and $j=m=2$ when $g=7,m=2$. The first rule concerns only the cases with $m=1$. For all other choices use §5. As in [the previous cost-order argument](six-replay-credit.md#5-counting-in-cost-order), remove any nonempty subset of intervals between the switch and $t$, of total duration $D$ and maximum $x$. This time take
$$
 e=g-j+1,\qquad B_e=\max_{e\le a<K}\{H(a)-G(a-1)-E(a-e)\}.
$$
At the chronologically last selected endpoint, the first $e$ shares have touched $P$. One is among the copies. The suffix from the interval start contains no copied letter. We claim
$$
 D\le Y-16e+\max(2x+B_e,3x-5). \tag{2}
$$
Write $a=d+e$ as in §3. If the peak is inside a selected interval, $G(a)\le x$. If a selected interval precedes the peak and the peak is outside all selected intervals, both adjacent estimates use $G(a)-x$, since both lie after the switch. In both cases use $H(a)-2G(a)\le-5$ for $a\ge e\ge4$. If the peak is before all selected intervals, use $E(d)$ on the left and $G(a-1)-x$ on the right, omitting the one copied share. Allow another $x$ for the last interval in the suffix. This gives (2).

Write $V+b_0-A(j)-(1+c)f(j)=qf(j)+r$ with $0\le r<f(j)$. The checker verifies $q\ge0$. Keep the largest $q+1$ durations in a failed payment, replacing $Y$ by $y_*=b_0+f(j)-r-1$ as in the cost-order argument. In increasing order, with previous sum at least $s$, the next duration is at least
$$
 \min\left(s+16e-B_e-y_*,\
 \left\lceil(s+16e+5-y_*)/2\right\rceil\right).
$$
Use also $f(m)$ and the preceding duration bound. The lower sum exceeds $y_*+\lfloor719/(1+c)\rfloor-16g$. For example at $g=7,m=2,c=0$, the lower sum is 801 and the cap is 687.

## 5. The remaining time-order tests

Use [the level-8 recurrence and switch test](six-replay-slopes.md#4-two-prices-at-each-endpoint) at indices $0,\ldots,4$. Here are all changes.

* Write $S=A(j)+(1+c)f(j)$. In a failure, test $N$ from $\lfloor(V+b_0-S)/f(j)\rfloor+1$ through $\lfloor(V+16g-1-S)/f(j)\rfloor+1$, using a $j$ with positive first index. At the last index a longer list can be replaced by its suffix of this length.
* Use $Y\le U=\min(16g-1,S+Nf(j)-V-1)$, $y\le\min(h(g),U-c)$. Require $y\ge b_0$ and, when $c=1$, $U\ge G(g)+1$ since the straddler follows the switch and all shares move in it.
* In the alternate switch at endpoint $i$, allow $N-i+c$ steps, still capped at seven. If used, the straddler can only be the **last** step and only its departure price is used. The update of the common credit after that final step is immaterial. Add $c$ to the resulting lower bound as justified in §2.
* At the last pre-$t$ completion with $e$ shares touched and $c=1$, require $1+Z_N(3)+8e+G(g-e)\le U$. For all prefixes require $p_i\le\min(y+719-16g,U+\lfloor719/(1+c)\rfloor-16g)$, subtracting the straddler from $L-A_0$ for the second cap.

The [integer checker](../../checks/verify-six-replay-seven.py) handles the 90 triples $(g,m,c)$ with $g\le9$. Ten have inconsistent bounds, eight use (2), and 72 use the time-order test. It examines 700 suffix candidates and 9,802 scalar transitions. The calculation does not enumerate disk configurations.

## 6. Consequence

Apply [the supporting-line induction](six-replay-tail.md#6-a-single-finite-supporting-line-suffices-for-towers) at index 3. The knots are 126 and 210. The [initial price](six-price-zero.md) gives $\Gamma_6(n)\ge4n-85$ at all sizes. This implies the line $16n-1373$ up to 107. Therefore the finite inequality in the introduction suffices. A first essential failure beyond 210 would imply it and contradict the induction. The lower end 71 uses [the verified initial interval](free-slots.md).

[six_from_seven](../../lean/HanoiReplaySeven.lean) is the conditional Lean implication. The first price, the high-level reductions and the calculations linking individual paths to the tests in this note are manuscript inputs.

~~~sh
python -S checks/verify-six-replay-seven.py
lake build HanoiReplaySeven
lake env lean checks/CheckReplaySeven.lean
~~~
