# A finite reduction for six-peg essential paths

**Update.** The [later proof candidate](six-replay-five.md) combines the positive-index prices and the five-peg capacity check for all sizes. The cutoffs below describe this stage of the argument. The proof here is used for $l\ge61$.

[日本語](../six-replay-tail.md) · [Setup and two cuts](replay-packets.md) · [Outside disks](replay-frontier.md) · [Lean descent](../../lean/HanoiSixReplayTail.lean) · [Integer checker](../../checks/verify-six-replay-tail.py)

**Manuscript theorem.** At every level $l\ge61$ the uncapped two-arm price $Q_6(l)$ holds. In particular, if the six-peg instance of Grosu's essential-path conjecture fails, its first failure has at most
$$
 \boxed{S_{61}=\binom{64}{4}=635\,376\ \text{disks}.}
$$
Verifying the essential formula through that size would prove both the essential formula and six-peg Frame–Stewart optimality at every size. The intervening essential cases beginning at 71 disks are open. This is a cutoff for the first **essential** failure. A first tower failure at the very same size does not follow from an essential failure.

This argument uses the [five-peg theorems](five-exact.md), the [four-peg asymmetric manuscript](replay-corner.md#6-consequence-for-the-six-peg-reduction) and the [first-cut construction](replay-frontier.md#3-choosing-the-low-group). It assumes no six-peg price at any level. Lean verifies the descent at arbitrary peg count and its five-peg input. The extraction of the two arms, the asymmetric estimate, the marker count and their application here are manuscript arguments. The finite part of the numerical proof checks breakpoints of scalar functions, with no path search.

## 1. Why a different cut helps

Let $P$ be the right private peg. We distinguish the **last** board at which few low disks are outside $P$. The shares that have touched $P$ by then are charged as part of the initial tower in a lower bound. For those still outside, copy their movements up to that board. After that board a sequence of requests using all four common pegs forces many low disks to move. Only this expensive part of the sequence needs to be followed by a tower on the left.

The main step is §3. The price of a tower with some disks initially outside can fall short of the ordinary evacuation price. A uniform allowance for the shortfall passes through arbitrarily many ranks without addition. At each rank one can use either a peg missed by high disks or two disjoint evacuations to end the descent.

## 2. Setup and a sharper size estimate

Use the [two-arm definition](general-replay-finite.md#1-induction-on-the-slope) at $l\ge4$ with $\mu=2^{l-3}$ and $\lambda=2\mu$. Indices in Lean start at $t=l-4$ for a price. Below $t$ will denote a move index instead. Write $E_q(n)=(F_q(n)-1)/2$ for $n\ge1$, $E_q(0)=0$, and abbreviate $E=E_5$. Extend $E_q$ by zero on negative arguments. For $q=3,4,5$ this is the minimum number of moves before the first bottom departure of a tower of $n$ disks. As in [the supporting lines](six-grosu.md#1-replay-prices), $K_q(c)=\max_n(cn-\Gamma_q(n))$ for $3\le q\le5$. Write
$$
 T_s=\binom s3,\quad S_s=\binom{s+3}4,\quad
 C_q=K_q(\mu)+q-1,\quad K_3(\lambda)=2\mu(l-1)-1,\quad K_2(\lambda)=2\mu-1,
$$
$$
 C=C_5-C_4=\mu T_l-E(T_l),\qquad
 \sigma(x)=C-\mu x+E(x)\ge0.
$$
The free price on $q$ pegs is $\lambda n-C_q-K_{q-1}(\lambda)$ and the tower price is $\lambda n-C_q$.

Suppose a pair fails. Orient the smallest common exclusive $f$ to the left, with peg $I$. Use the [ordinary tower $u_1,\ldots,u_s$ on $P$ and the cuts $t,\tau$](replay-packets.md#2-choosing-the-cuts). The other right-active disks below $f$ are small shares. If one exclusive set is empty or starts on a single peg, use the free and tower prices directly. The first ordinary departure finding a smaller disk already finished is that of $u_{k+1}$ at $\tau$. If there is none set $k=s,\ \tau=t$. Here $t$ is the departure of $u_k$ or zero for $k=0$. Write $r$ for the number of small shares live at $t$ and smaller than $u_{k+1}$ when that disk exists.

**Claim.** Failure requires
$$
 \sigma(k)+\mu r < K_3(\lambda)+K_2(\lambda)=2\mu l-2. \tag{1}
$$
Keep all left-active disks at the free price. For $y$ right exclusives the right target is $\lambda y-C_5$. Keep the low $k+r$ from $t$, gaining $\mu(k+r)+E(k)$ including the unused ordinary prefix. Discard every other share from the right. As in the two-cut proof, use upper replay letters only from $\tau$ on. A barrier peg $B_0\ne P$ is avoided by all remaining upper disks from $\tau$ on. Take $B_0=I$ for $k=s$.

* For $B_0=I$, the entire remaining word uses four pegs. Its prefix before $\tau$ avoids $P$. The free price with that prefix forbidden costs $K_3(\lambda)$ over the tower price.
* For $B_0\ne I$, the upper prefix before $\tau$ uses only three pegs. Count it at the raw bound $\lambda w-K_3(\lambda)$ for the $w$ remaining exclusives with no suffix move. On the four-peg suffix the ordinary disks not yet started form a low tower on $P$, and all high disks avoid $I$. The [mixed four-peg theorem](../../lean/HanoiReplayFiveExact.lean) with empty extra set gives the tower price minus $K_2(\lambda)$. In Lean use **mixed_price** with **first_empty** and **Repay** at zero credit. Relabel the four pegs and include the unused fifth peg. With no high disk use the ordinary tower bound.

Adding gives (1). Let
$$
 J=2l-1,\qquad P_0=T_l-4l+1,\qquad K=T_{l+1}+J,\qquad L_*=\mu K-C .
$$
The increments of $E$ are $\mu$ on $[T_l,T_{l+1}]$, at most $\mu/2$ to its left and at least $2\mu$ to its right. Thus
$$
 k\ge P_0,\qquad r\le J,\qquad k+r\le K. \tag{2}
$$

Take $G,v,B$ as in [the first-cut construction](replay-frontier.md#3-choosing-the-low-group), using a possibly different barrier $B$ now. Here are exactly the facts we need.

* $G$ is an initial segment in size of the right-active disks. It consists of the first $k$ ordinary disks and $g\le r$ shares. Its shares are smaller than all other common residents outside $G$. Every member is live at $v\ge t$.
* Upper moves, those outside $G$, avoid $P$ before $v$ and avoid $B$ from $v$ on. The upper moves before $v$ use just the four common pegs.
* In the projection onto $G$, $P$ is empty immediately after move $t$ for $k>0$. Every larger share was barred by the unstarted $u_k$, and all smaller disks had to clear $P$.

Let $L$ count the $G$ moves before $v$. For any $j\le g$ keep $j$ low shares on the left and erase the others. Copy the upper prefix before $v$ as a backwards left preparation. Let $W$ be the extra cost of moving the $j$ on the four common pegs to allow those slots and end on $B$. The sufficient inequality is
$$
 \boxed{2\mu(k+g-j)+W\le\mu(k+g)+L+C .} \tag{3}
$$
Indeed the unused right upper letters pay for their own copy. A right-exclusive disk moved there gains a left activation, becoming shared if still active on the right. All prior costs remain charged even if a later left erasure is used. The right suffix and prepared left board agree on the three remaining common pegs, so apply the [asymmetric four-peg bound](replay-corner.md#6-consequence-for-the-six-peg-reduction). The actual low moves from $v$ interleave with its upper replay, yielding $\mu(k+g)+L$. The $g-j$ erased left activations have been debited in (3). Taking $j=0$ gives the necessary bound
$$
 L<\mu(k+g)-C\le L_* . \tag{4}
$$

## 3. A uniform allowance for a tower with outsiders

Set $U=3\mu/4$. Choose $V\ge J$ and for each $1\le n\le K$ a positive $W(n)$ such that
$$
 E_4(W(n))\ge E(n),\qquad
 E(n-W(n)-J)+E(n-V)+U\ge E(n). \tag{5}
$$
The second test is automatic when $E(n)\le U$.

Consider $n\le K$ disks with $e\le J$ initially outside $P$. Call the disks initially on $P$ ordinary. By a board $\beta$ the first $d$ ordinary disks have departed, no larger ordinary has moved, and all $e$ outsiders are smaller than the next ordinary disk. Put $a=d+e<n$. Suppose at most $V$ are off $P$ at $\beta$. Stop just before the first departure of the largest disk, at or after $\beta$.

**Lemma.** The length $N$ up to that stop satisfies $N+U\ge E(n)$.

**Proof.** Induct on $n$ keeping $a,d,e$ fixed. If $a=0$ the tower is ordinary. If $E(n)\le U$ there is nothing to prove. In particular we may assume $n\ge4$. The largest $n-a$ disks are called high. They start on $P$ and have not moved at $\beta$.

If $n-a\le W(n)$, use two disjoint parts. Project the prefix through $\beta$ onto the first $d$ ordinary disks. This costs at least $E(d)$ since their bottom has moved if $d>0$. At $\beta$ at least $n-V$ disks are on $P$, including the actual bottom. Their remaining evacuation costs at least $E(n-V)$. Now $d\ge n-W(n)-J$, so (5) suffices.

Otherwise let $X$ be the destination of the imminent move. For each peg occupied by a smaller disk at the stop, take its **largest visitor** over the entire prefix, counting initial residents. Choose the smallest of these maxima, disk $r$ in one-based rank, on peg $Y$. Thus $Y\ne P,X$. All disks larger than $r$ have avoided $Y$, and every occupied target has had a visitor at least as large as $r$. This choice requires no changes to the path.

If $r\le a$, the high projection including the imminent move misses $Y$. It is a tower on four pegs, so $N\ge E_4(n-a)\ge E(n)$. Otherwise $a<r<n$. Let $D$ be the prefix length before $r$ first departs. All larger disks wait on $P$ until then. The induction hypothesis gives
$$
 D\ge E(r)-U.
$$
Indeed the observation $\beta$ still precedes this departure in the projection onto the first $r$ disks, and no earlier letter is lost.

Every disk smaller than $r$ moves again after this departure. Its final peg had a visitor of rank at least $r$, initially blocked until that departure, and the disk must clear the peg for the visit or arrive after it. Include $r$'s departure itself and the final bottom move. On the upper $n-r$ disks apply [tower clipping](../../lean/HanoiTowerClip.lean) on the four pegs other than $Y$. For a tower word of length $H$ this gives an essential replay of length $h$ with $4h+F_4(n-r)\le4H+5$. Reinsert the low moves from $r$'s departure. The resulting essential path of length $Z$ satisfies
$$
 Z=N+1-D-H+h,\qquad 4Z+F_4(n-r)+4D\le4(N+1)+5.
$$
Use $4Z\ge F_5(n)+9$ and the split $F_5(n)\le2F_5(r)+F_4(n-r)$. Since $4D\ge2F_5(r)-2-4U$, this gives $2F_5(n)\le4N+2+4U$. Thus $N+U\ge E(n)$ with **the same $U$**.

In [Lean](../../lean/HanoiSixReplayTail.lean), **descent** proves the one-rank step, **at_rank** handles a rank within a larger board, and **return_tower** performs the induction given the two alternatives in its reserve hypothesis. For $q\ge4$ the proof uses the true distances $H_q,H_{q-1}$ and $4\Gamma_q(n)\ge H_q(n)+2q-1$ at the relevant ranks. The clip constant is $2q-5$ on $q-1$ pegs. **sharp_five** supplies the input for $q=5,\ n\ge4$. **observed_bound** derives the reserve from the initial and intermediate counts. **observed_five** specializes to five pegs for $a>0$ and $U\ge3$, with the two numerical tests in terms of $F_4,F_5$. In the second test the first argument is truncated at zero and the second at one. This follows from (5) since $F_5(x)=2E(x)+1$ for $x>0$ and $F_5(0)=0$.

## 4. The last board with few outsiders

In addition to (5) require
$$
\begin{gathered}
 J\le V<P_0-1,\qquad E(P_0-V)\ge\mu J,\qquad U+15K+1\le2\mu,\\
 M=\left\lfloor (L_*-1)/\Gamma_5(V)\right\rfloor+3,\qquad
 U+M\le\mu,\qquad U+M F_4(j_*)\le(2j_*-J)\mu
 \quad\text{for some }1\le j_*\le J .
\end{gathered} \tag{6}
$$
For each $1\le b\le J$, set $j=\min(b,j_*)$. Then
$$
 U+M F_4(j)\le(2j-b)\mu . \tag{7}
$$
For $b\ge j_*$ use the endpoint $J$. Up to $j_*$ use convexity of $F_4$ and the inequalities at 1 and $j_*$.

Choose the last board $\beta\le v$ with at most $V$ of $G$ outside $P$. It exists since $g\le J$. We claim $\beta<t$. At $t$ at least $k-1>V$ are outside. If $\beta>t$, read back from the tower of at least $k+g-V$ members of $G$ on $P$ at $\beta$ to the board just after move $t$, when all of $G$ were off $P$. This requires at least $E(k+g-V)$ low moves. The ordinary prefix before $t$ independently costs $E(k)$. Thus $L\ge E(k)+\mu g\ge\mu(k+g)-C$, contradicting (4).

Let $e$ of the $g$ shares in $G$ have touched $P$ by $\beta$, and let $b=g-e$ be the others. Let $d$ ordinary disks have departed by then. Every one of the $e$ is smaller than the unstarted $u_{d+1}$. Project the right low path before $t$ onto the $k$ ordinary disks and those $e$ shares. Its bottom is $u_k$. By §3 its length $N$ satisfies
$$
 N+U\ge E(k+e). \tag{8}
$$
The moves of the other $b$ shares before $\beta$ are disjoint from these $N$ letters.

### Case $b>0$

Keep $j=\min(b,j_*)$ of those $b$ shares on the left. In the backwards preparation copy their actual moves and all upper moves before $\beta$. This is a legal projection entirely on the common pegs. The former moves are paid for in $L-N$, the latter by the unused right upper letters.

Now follow only the upper slots from $\beta$ up to but excluding move $v$. Count $\rho$ complete intervals as in [the cover argument](replay-frontier.md#7-from-a-word-of-requests-to-a-left-preparation). The first upper slot cannot occur at index $\beta$, since the outside count must increase on move $\beta$. At every request there are more than $V$ low disks outside. In a complete interval each of the outsiders at its first request must move, otherwise its peg could not be used. Project onto $V$ of them. Consecutive intervals share at most an upper request, hence
$$
 \rho\,\Gamma_5(V)\le L<L_* .
$$
A single representative changes common peg at most $\rho$ times. Gather the $j$ on its starting peg for at most $2F_4(j)$ by the [gathering bound](replay-packets.md#3-a-paid-share-is-necessary), follow it as a tower and end on $B$. The extra cost is at most $(\rho+3)F_4(j)\le M F_4(j)$. An empty request word needs just a gathering.

After those copied low letters, the amount available in (3) is at least
$$
 N+C+\mu(k+g)-2\mu(k+g-j)\ge\mu(2j-b)-U\ge M F_4(j)
$$
by (8) and (7). This proves the price.

### Case $b=0$

If all members of $G$ are on $P$ at some board up to $v$, the forward or reverse [evacuation argument](replay-frontier.md#5-an-evacuation-in-either-time-direction) gives $L\ge E(k+g)$, sufficient with $j=0$. Otherwise $g\ge1$. Follow the largest member of $G$ outside $P$. Count one event whenever that member changes or moves. We will bound these events by
$$
 L-E(k+g)+U+15(k+g).
$$

Before $t$ we now have $N$ moves of all of $G$. Split them at $\beta$ and, for $d>0$, immediately after the first departure of $u_d$. In each of the at most three pieces erase loops as in [the rank count](replay-frontier.md#6-counting-changes-at-several-ranks). For each disk $i$ in increasing order, erase loops in the walk projected onto all ranks from $i$ upwards, leaving smaller moves in place. Each erasure preserves legality and both endpoint boards. Before each surviving move of $i$ its projected board at its pass is the original one. In the simple walk of that pass a surviving event by $i$ has all larger disks on $P$ and at most five possible positions for $i$. Hence at most five such events per disk per piece survive. Later deletions never create new original events to count.

The shortened path still has the first $d$ ordinary disks departed by $\beta$. For $d>0$ the retained intermediate board has $u_d$ outside $P$ and its first departure requires all smaller ordinary disks to leave. No unstarted disk acquired a move. The observation and final board are unchanged, so (8) still gives length at least $E(k+g)-U$. Consequently at most $N-E(k+g)+U$ letters were erased. From $t$ to $v$ charge one event per remaining low move. This proves the count.

Keep just the share initially marked. Use the actual marker pegs in the backwards preparation, changing peg directly between upper requests and parking on $B$ at the end. No other retained common resident is smaller. The extra cost satisfies
$$
 W\le L-E(k+g)+U+15K+1\le L-E(k+g)+2\mu .
$$
This gives (3) with $j=1$. Only the event count uses the shortened path. The actual positions are used to clear the upper requests.

This proves the price assuming (5)–(6).

### Why visiting the source once is insufficient

If we replace the observation and its allowance by the sole requirement that each disk visits $P$, the exact bound fails even with just **one** initial outsider. Take $P=0,\ X=1$. On four pegs the following are the positions of the smallest six disks in increasing order. A seventh waits on 0 throughout.

~~~text
000200 → 100200 → 120200 → 123200 → 133200 → 333200
       → 333210 → 333110 → 333112 → 333012 → 333022 → 333222
~~~

The fourth disk visits 0 at the ninth move. The bottom can now depart from 0 to 1 after 11 moves, whereas $E_4(7)=12$. On five pegs prepend four smaller disks on 0 and first transfer them to the new peg in seven moves. This gives **18 moves instead of $E_5(11)=19$**.

More generally for each $q>4$ prepend $q-1$ smaller disks, transferring them from 0 to a new peg for $2q-3$ moves. There are $\binom q2+1$ disks in total including the waiting bottom. The FS evacuation benchmark there is $q(q-2)+4$ by summing the first three cells and the next increment. The construction takes one less. This is a different starting board from an FS transfer. It supplies no counterexample to FS.

[Path checks](../../checks/verify-six-replay-paths.py) verify the construction through 12 pegs and test the observation and erasure on 5,400 sampled observations, including 2,372 with both types of outsiders. The samples are independent of the proof.

## 5. Checking the numerical assumptions

Use
$$
 E(T_s+x)=(\tbinom{s-2}2+1+x)2^{s-3}-1,\quad
 E_4(\tbinom s2+x)=(s-2+x)2^{s-2}
$$
on their respective cells for $s\ge3$ and $s\ge2$. They follow by summing the FS increments. For $v\ge4$, $\Gamma_5(v)=(E(v)+5)/2$.

**Levels 61 through 4095.** The [integer checker](../../checks/verify-six-replay-tail.py) maximizes $\lfloor((2j-J)\mu-U)/F_4(j)\rfloor$ over $1\le j\le J$ for $l<145$, and takes $j_*=J$ thereafter. With this choice take the first $V\ge J$ meeting the last test of (6), and check all the remaining constraints. At $l=61$ we get $P_0=35747,\ K=37941,\ V=980,\ j_*=78$.

For (5) start at the first $n$ with $E(n)>U$. Up to level 144 split the range through $K$ at every $T_s$. Above that level use a single range. For each resulting interval $[u,h]$ take $W$ least with $E_4(W)\ge E(h)$. It suffices to check both ends and every knot in the range from
$$
 T_s,\quad T_s+V,\quad T_s+W+J,\quad V,\quad W+J .
$$
The gap in (5) is affine between successive knots. The checker makes 270,350 evaluations over 4,035 levels. No floating point arithmetic is used for any inequality.

**All $l\ge4096$.** Put $w=\lfloor\sqrt l\rfloor$, $s_0=\lfloor9l/10\rfloor$, $p=\lfloor11l/10\rfloor$ and take
$$
 V=T_{3w},\qquad W(n)=W_0=\binom p2,\qquad j_*=J .
$$
Here $K\le T_{l+2}\le l^3,\ V\le 4.5l^{3/2}\le0.071l^2,\ W_0+J\le0.61l^2$. Directly $J\le V<P_0-1,\ P_0-V\ge T_{l-1}$. The last inequality gives $E(P_0-V)\ge\mu J$. Also $15K+1\le\mu$. The formulas give $E(T_{s_0})\le U$ and $E_4(W_0)\ge E(T_{l+2})$ using $2^{\lfloor l/10\rfloor}\ge 64l^3$. For this elementary estimate write $r=\lfloor l/10\rfloor\ge409$ and compare $2^r$ with $64(10r+9)^3$ from $r=409$ on.

For $T_s\le n<T_{s+1}$ with $E(n)>U$, we have $s\ge s_0$. Since $T_s-T_{s-2}=(s-2)^2\ge W_0+J$ and $\binom{s-4}2\ge4V$,
$$
 E(n-W_0-J)\ge E(T_{s-2})\ge V2^{s-3}\ge E(n)-E(n-V).
$$
Finally $J\le\binom{2w+3}2$ gives $F_4(J)\le(2w+2)2^{2w+2}$ and $\Gamma_5(V)\ge 2^{3w-4}$. To check the last two inequalities in (6), $2M F_4(J)/\mu$ is at most
$$
 2\left(\frac{(w+1)^6}{2^{3w-4}}+\frac3\mu\right)(2w+2)2^{2w+2}
 \le \frac{512(w+1)^7}{2^w}<1.
$$
The last bound holds at $w=64$ and decreases thereafter. In particular $M F_4(J)<\mu/2$. Since $F_4(J)\ge2$, $M\le\mu/4$ as well. This proves (5)–(6) on the entire tail.

## 6. A single finite supporting line suffices for towers

The [Lean reduction](../../lean/HanoiReplayTailSupport.lean) is independent of the geometry in §§1–5. For six pegs it gives **six_from_tail**. Assume $Q_6(l)$ for every $l\ge61$ as in the manuscript. Then the following single inequality would suffice for Frame–Stewart optimality at **every** size:
$$
 \boxed{\quad 2^{58}n\le\Gamma_6(n)+161298330180516319330301,\qquad
 559\,617\le n\le635\,376 .\quad} \tag{9}
$$
This is open. It is the supporting line on $S_{60}\le n\le S_{61}$ extended to the left. At $n\le559\,616$ it follows from $\Gamma_6(n)\ge n$. A failure of (9) would not by itself disprove Frame–Stewart.

**Proof for arbitrary peg count.** Use the [slope constants](general-replay-finite.md) at a peg count $p\ge4$. At index $t=l-4$ write $\mu=2^{t+1}$, let $K$ be the predicted intercept, $D$ the pair charge, and $S=\binom{l+p-3}{p-2}$ the upper knot of the line of slope $\mu$. Here the intercepts are defined by the FS cells independently of the true essential minimum. The exact identities are
$$
 K+D+1=\mu S,\qquad K_{\rm next}=2K+D+1=K+\mu S .
$$
Suppose all prices from index $t_0$ on hold. Assume the line at $t_0$ up to its upper knot. We show **all** lines from $t_0$ on at all sizes.

Induct on length $w$ of an essential path. At that length take a path moving the largest possible number $m$ of disks, with $m\le w$. Establishing each line for that path covers all paths of length $w$. At any index $t\ge t_0$ with $m>S$, the [fork inequality](../../lean/HanoiReplaySupport.lean) gives essential replays of lengths $x,y$ on $a,b$ disks with
$$
 x,y\le w,\quad x+y\le w+1,\qquad
 2\mu m+x+y\le w+1+\mu(a+b)+D .
$$
If $x=w$, then $a\le m$ by the choice of $m$, and $b\le y\le1$. Thus $\mu m\le\mu+D+1$, impossible since $\mu m\ge\mu+\mu S=\mu+K+D+1$ and $K>0$. The same holds for $y=w$. Both replays are shorter, so induction gives $\mu a\le x+K,\ \mu b\le y+K$. This proves the next line at $m$.

At $t=t_0$, if $m>S$ the next line implies the current one by $K_{\rm next}-K=\mu S$. For $m\le S$ use the finite premise. Now proceed up the indices at this same length. At each step with $m\le S$ the current line implies the next line, and with $m>S$ the shorter replays give it directly. This proves **support_from_tail**. In particular no endpoint exception and no cap on replay size are needed.

By [same-size clipping](free-slots.md#2-from-essential-paths-to-tower-distance-at-the-same-size), the lines give exact tower distances in all their cells. Any saving on a tower at an earlier cell would at least double at the next cell at the same offset. In the FS split the smaller tower is moved twice, and the offset still fits because cell widths do not decrease. Iterate until reaching a proved cell. This proves **fs_of_tail_lines**. For (9) take $p=6,\ t_0=57$.

## 7. What this says about a first essential failure

A first essential failure at $n>S_{61}$ would give (9) at all required smaller sizes by the supporting lines of the FS formula. The preceding induction gives the exact lower bound in the cell containing $n$. The [usual construction](general-peg-propagation.md) gives the matching upper bound. Hence the first essential failure, if any, lies in $[71,635\,376]$ using the [computer-assisted initial range](free-slots.md).

To prove the full essential conjecture, one could prove the essential formula in that interval or prove the remaining prices $Q_6(l)$ for $4\le l<61$. The first price has a computer-assisted argument, leaving $5\le l\le60$. To prove just tower optimality one can also target (9) directly. None of these finite tasks is complete. The present method gives no counterexample at level 60.

~~~sh
lake build HanoiSixReplayTail HanoiReplayTailSupport
lake env lean checks/CheckSixReplayTail.lean
python -S checks/verify-six-replay-tail.py
python -S checks/verify-six-replay-paths.py
~~~
