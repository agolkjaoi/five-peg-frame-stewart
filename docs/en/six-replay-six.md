# Six-peg replay at level 6

**Update.** The [later manuscript](six-replay-five.md) adds the remaining level. The [Lean proof](replay-switch.md) now establishes both results at all sizes. The interval below records the earlier reduction.

[日本語](../six-replay-six.md) · [Level 7](six-replay-seven.md) · [Scalar certificate](../../checks/verify-six-replay-six.py) · [Lean implication](../../lean/HanoiReplaySix.lean)

**Manuscript theorem.** $Q_6(l)$ holds for $l\ge6$. Together with the [initial price](six-price-zero.md), only $Q_6(5)$ remains in this approach. A first failure of the six-peg essential formula, if any, satisfies
$$
 \boxed{71\le n\le126}.
$$
The remaining line $8n\le\Gamma_6(n)+365$ on this interval suffices for all tower distances. The subsequent level 5 argument proves this line. A bound on the first essential failure does not give the same bound on the first tower failure.

## 1. Erased letters and the final part of the path

Use [the original arm reduction, §2](six-replay-tail.md) and the [notation of level 7](six-replay-seven.md). All counts concern the right low group of $k$ ordinary disks initially on the private peg $P$ and $g$ shared disks on four common pegs. The first departure of ordinary disk $k$ is $t$, and the later or equal cut is $v$. Count the low moves strictly before $t,v$ as $L_t,L$. A request is an upper move before $v$ and requires its two common endpoints to be clear. The left preparation has to follow the requests and finish with the retained low shares on a specified common peg $B$. Write $E=E_5$, $G=\Gamma_5$, $f=F_4$, and use [the four-peg gathering bound](six-replay-covers.md) $A$. Here
$$
 \mu=8,\quad J=11,\quad K=46,\quad L_*=263,\quad
 (C_0,\ldots,C_3)=(1,5,25,105).
$$

Suppose $j$ low shares are kept on the left. At least $G(g-j)$ actual letters are erased there by projection onto the other shares. These letters belong to the original left word, so remain available even when a subsequent preparation is charged in full. This is the [erasure rule of the asymmetric proof](replay-triple.md#4-a-four-peg-right-arm-with-three-common-pegs). If the cost for copies up to a switch is $A_0$, put
$$
 z=L_t-8k+105,\quad y=z-A_0,\quad Y=L-8k+105-A_0,
 \qquad V(j)=8(2j-g)+G(g-j).
$$
Consequently it suffices to pay all remaining costs of the $j$ shares out of $V(j)+Y$. The zero choice may still be used without this extra credit. As before, failure requires $1\le g\le11$, $k+g\le46$, $Y<8g$ and
$$
 0\le y\le z\le h(g)=\min(8g-1,\ 93-8g-(a_g-g)),\quad
 a_g=\min\{a\ge g:A(a)>8g\}.
$$
This uses the right-only and gathering bounds exactly as at level 7. For $g=5,\ldots,11$ the caps are $39,42,34,26,19,11,4$. The ordinary lower bound $z\ge E(k)-8k+105$ forces $k\ge2$.

First scan the requests strictly after $t$ afresh, ending each interval when all four pegs have occurred and retaining the last request as the new start. Suppose there are $q\ge1$ completions. Immediately after $t$ the entire group is off $P$. Thus by the first completion every disk has moved since that board. Each subsequent interval costs at least one further low move, since the group cannot all be on $P$ by [the two-direction argument](replay-frontier.md#5-an-evacuation-in-either-time-direction). Put
$$
 \delta=E(k)+G(k+g)-8(k+g)+105.
$$
If $\delta\ge0$ we are done with $j=0$. Otherwise the checker verifies
$$
 \delta+\min_{0\le d\le g}(2d+\Gamma_4(g-d))\ge0,\qquad
 16+\delta-1+G(g-1)\ge3 .
$$
The first test excludes a pre-$t$ completion. At its end the $d$ shares having visited $P$ must enter and leave before $t$, while the others move on four pegs in this interval. These costs add to $E(k)$. By the second test keep one share from the start. It can meet the pre-$t$ requests on one peg, change for the post-$t$ list, follow its $q$ changes, and finish on $B$, costing at most $q+3$ including initial placement. With $A_0=0$ we have $V(1)+Y\ge16+\delta+q-1+G(g-1)$.

Henceforth **the union of the post-$t$ requests has size at most three**. This still allows an interval straddling $t$ in a scan started earlier.

## 2. Switching just before the ordinary bottom leaves

Call a share touched once it has entered $P$. Let $e$ be the number touched before $t$, and $b=g-e$. Use this section for
$$
 g=10,11\quad\text{or}\quad (g=5,\ e<3)\quad\text{or}\quad
 (6\le g\le9,\ e<4).
$$
Here $2e\le z$, and $b>0$. We may select **any** subset of the $b$ untouched shares after inspecting their positions at $t$, then copy them through that board. This works because the resulting projection up to $t$ uses only common pegs. Their cost is separate from the $2e$ entry and exit moves and the ordinary cost. Thus $y\ge2e$.

**No request, or $B$ is never requested after $t$.** Gather directly onto $B$. The checker verifies $\min_{1\le j\le b}(A(j)-V(j))\le2e$.

**One distinct pair containing $B$.** Now $Y\ge2e+2$. This counts the move at $t$ and a further ordinary move before the first post-$t$ request. Otherwise the ordinary disks just after $t$ occupy only two pegs. The other $k-1$ had to form a single tower before $t$, but $F_5(k-1)>8k-105+h(g)$ throughout this range.

Here is a general construction. Among the $b$ shares distinguish the smallest $x$. Of the two pegs allowed at the request, choose $U$ carrying fewer of the $b-x$ large shares, say $r$ of them. Call the other peg $Z$. Keep the $x$ and any $j-x$ larger shares off $U$, with $1\le j\le b-r$ and $j\ge x$. Gather the small ones onto $U$, gather the others onto $Z$ on three pegs, serve the whole list, gather those larger shares onto $B$ on three pegs and return the small tower. The cost is at most
$$
 A(x)+f(x)+2(2^{j-x}-1).
$$
If $2r=b-x$, every large share is already on an allowed peg. We may keep all $b$ and pay $A(x)+A(b)$ instead by gathering the small ones onto an allowed peg before service. If also $r=1$, park the small ones over the smaller of the two large shares. After service move the largest to $B$, transfer the small tower to the vacated peg, move the second largest to $B$ and return the tower. This costs $A(x)+2f(x)+2$.

The function **single** minimizes cost less $V(j)$ over these options, takes the maximum over $r$, then the minimum over $x$. It verifies that the result is at most $2e+2$. For example at $g=11,b=9$ use $x=6$. If $r=0$ keep nine and pay 50, if $r=1$ keep eight and pay 42. The respective $V$ values are 58 and 43.

**Three pegs.** Let $U$ be the missed common peg. Just after $t$, let $h$ ordinary and $m$ of the $b$ untouched shares be on $U$. If $h\ge2$, the newly departed bottom cannot be among the $h$. The $h$ made a tower transfer before $t$. The other $k-h$ ordinary disks still include the bottom and paid their evacuation. Thus use
$$
 O=\begin{cases}E(k)& h<2,\\
 \max(E(k),F_5(h)+E(k-h))& h\ge2.
 \end{cases}
$$
Discard $O+2e-8k+105>h(g)$, where $h(g)$ denotes the cap, distinct from the count $h$. All $k-h+b-m$ indicated disks outside $U$ must move **after** $t$ by the last request. Hence
$$
 Y\ge O+2e-8k+105+1+G(k-h+b-m).
$$
Compare this lower bound with
$$
 \min\left\{\min_{1\le j\le b}(A(j)+f(j)-V(j)),\
             \min_{1\le j\le m}(f(j)-V(j))\right\}.
$$
The second option uses a tower already on $U$. The two options complement each other. At $g=11,e=0,k=20,h=11,m=4$ the lower bound is 23 and the first option costs 22 net. At $m=5$ the lower bound drops to 21 but the second option costs just 15 net. The checker verifies the comparison throughout.

## 3. Switching at a specified entry

In the remaining cases put $a=0$ for $g\le4$, $a=3$ for $g=5$, and $a=4$ for $6\le g\le9$. When $a>0$ we know there is an $a$th first entry before $t$. Choose the copy set from the $g-a+1$ untouched shares **immediately before** that entry. Stop copying there. Start the estimates **immediately after** the entry. No request is lost. The $a$th share can be a copied share. All $a$ entry moves are disjoint from the copies, and so are their exits by $t$.

Start the request scan anew at this board. With $a=0$ start at the initial board. Use [the two-credit recurrence](six-replay-slopes.md#4-two-prices-at-each-endpoint). At the initial observation the common credit is at least $a$ at every slope. The $a$ entry letters are in the prefix and the ordinary estimates are separate. Thus $y\ge2a$. With a pre-$t$ completion the gate estimate gives $y\ge5a+G(g-a)$, with a straddler it gives $Y\ge1+5a+G(g-a)$. The omitted $g-a$ shares start off $P$, and each moves by the completion. When $a=0$ just add the ordinary cost and the share cost.

At $g=9$ we have $5a+G(g-a)=25>19$. No completion finishes before $t$. Keep six. A straddler costs at most $A(6)+2f(6)-V(6)=26$ net. Without it we need $A(6)+f(6)-V(6)=9$. This is available if $v>t$ or if a fifth share enters before $t$. In the remaining case copy the five untouched shares up to $t=v$ and gather them with $A(5)-V(5)\le8$.

## 4. The time-order calculation for $1\le g\le8$

Apply [the level-7 tests, §§3 and 5](six-replay-seven.md) with the following modifications. No cost-order estimate is needed.

* Choose the largest $m$ as in [the switch rule](six-replay-credit.md#4-choosing-the-switch), using only the new scan and $m\le m_0=\min(g,g-a+1)$. When the test refers to the default board use the board **before** the entry for copying. For $j\le m$ use the last pre-$t$ completion with at least $j$ untouched shares or this default. For $m=m_0$ start with $b_0=2a$. Otherwise use the maximum of $2a$ and the level-7 budget lower bound with $\mu=8$, $H(d)=\max(2,E(d))$ up to 20 and $H(d)=55+4(d-20)$ thereafter. The short interval required in that argument exists since $m+1\le m_0$ was available at the default.
* Use the new $V(j)$ in **every** payment, including alternative switches. For $N$ pre-$t$ completions after the switch and $c=0,1$ straddlers the target is $A(j)+(1+c+N)f(j)-V(j)\le Y$. Check $N=0$ first with $Y\ge b_0+c$ and also $Y\ge1+5a+G(g-a)$ when $c=1$. For $N>0$ the same suffix caps apply with $L_*=263$. In particular the upper bound on $Y$ in a failure is $\min(8g-1,A(j)+(1+c+N)f(j)-V(j)-1)$.
* At the start of the selected suffix take $a$ as a lower bound on the number touched, the prefix cost less copies and the four common credits. This also works if there were discarded earlier intervals. To see the first update explicitly, let $a'\ge a$ be the actual number touched there, $e$ the number touched at the next endpoint and $b=g-e$. For index $h=1,2,3$ the credit for future departures is at least
$$
 (1+2^{h-1})a'+\max(G(g-a'),\Gamma_4(b)+e-a').
$$
Here we use the actual $a'$ entry letters and project from that board as at level 8. For $a'=0$ the ordinary estimate suffices with the omitted share cost added. Since $G(i)=i$ for $i\le9$, the expression is nondecreasing in $a'$. The checker uses $a$. At later endpoints use the recorded touch counts. At the last endpoint with a straddler, use $1+Z_N(2)+4e+G(b)\le Y$.
* The [checker](../../checks/verify-six-replay-six.py) verifies the reserve and slope inequalities for every rank through 46. Of 50 triples $(g,m,c)$, ten have inconsistent bounds and 40 pass the time-order test with 266 suffix lengths and 1,452 scalar transitions. Section 2 uses 91,854 rows of integer counts. No configurations are enumerated.

This proves the price subject to the earlier manuscript reductions.

## 5. From the price to the finite interval

Apply [the supporting-line induction](six-replay-tail.md#6-a-single-finite-supporting-line-suffices-for-towers) at index 2. Its knots are 70 and 126. The initial price gives $4n-85\ge8n-365$ through 70 as a lower bound. Thus the displayed line on the remaining part suffices. The [conditional Lean theorem](../../lean/HanoiReplaySix.lean) proves this implication for tower transfers. A first essential failure above 126 would also give the finite premise, so the same induction would contradict that failure. For the initial interval use [the computer-assisted proof](free-slots.md).

~~~sh
python -S checks/verify-six-replay-six.py
lake build HanoiReplaySix
lake env lean checks/CheckReplaySix.lean
~~~
