# Replay with a prescribed board at a cut

[日本語](../replay-boundary.md) · [Slope induction](general-replay-finite.md) · [Five pegs](five-exact.md) · [Three shares](replay-triple.md) · [Checker](../../checks/verify-replay-boundary.cpp)

**Research manuscript.** The reductions and the stationary-disk lemma below are arguments on paper. The two proposed uniform bounds (R) and (M) are open in general. Neither the six-peg conjecture nor its second replay price is settled here. The name (R) below is local to this note and is unrelated to the successive clearing cost $R_p$.

## 1. What information is missing?

For two outward arms the common pegs number $p-2$. An exclusive disk fixed on the other arm supplies one barrier. On five pegs this leaves two common pegs. On two pegs at most one disk can move, so one duplicate activation worth $\lambda$ covers their entire possible gain $\lambda-1$. The formal proof still needs an [intermediate observation for the mixed case](five-exact.md).

On six pegs the same operation leaves **three** common pegs. Their gain at slope eight is 31. There can now be a complete tower transfer inside the remaining pegs. Two activations worth 16 do not pay 31. Moreover, when the owners of the first exclusive residents alternate L,R,L, a rearrangement useful for the first barrier may destroy the starting arrangement needed for the third. The [counterexample to the earlier preparation rule](replay-layers.md#4-why-the-original-v3-is-false) shows a genuine loss for that rule. Counting owners alone does not recover the cost. L,R,L by itself is not a counterexample. The [existing manuscript](replay-triple.md#7-a-stronger-restriction-at-the-second-price) already handles small overlaps.

The following approach carries the **actual board and a set of disks still eligible for credit** across a cut. It does not prescribe how many cuts to use.

Use the slope itself in $K_q$, with $K_0=K_1=0$, $K_2(x)=x-1$, $K_q(1)=0$. For dyadic $\lambda=2\mu\ge4$ write

$$
 K_q(\lambda)=2K_q(\mu)+K_{q-1}(\lambda)+q-1,\qquad
 C_q=K_q(\mu)+q-1,\qquad A_q=C_q+K_{q-1}(\lambda).
$$

The recurrence also works at $\lambda=2$ for $q\ge3$. The replay gain $J_\mu(W)$ is the maximum of $\mu j-|X|$ over uncapped legal replays of subsequences of the unordered peg pairs of $W$, including the empty one. Set $B_\mu(W)=|W|+J_\mu(W)$. We use the [proved free bound with a forbidden prefix](general-peg-replay.md#2-a-free-arm-with-an-entire-prefix-forbidden) in its [uncapped form](../../lean/HanoiReplayFinite.lean). On $q$ pegs, under the lower-peg price hypotheses, $\lambda|\operatorname{Act}(W)|-B_\mu(W)\le A_q$, also when a prefix avoiding one peg is counted in length but excluded from replay. These hypotheses hold for $q\le5$.

## 2. A one-sided extremum

On a board $c$ with peg set $S$, let $E$ be any subset of its disks. Set

$$
 \Phi_S(c,E)=\max_{Z\ \mathrm{from}\ c}
 \{\lambda|E\cap\operatorname{Act}(Z)|-|Z|\}.
$$

The endpoint is free. An ineligible disk can help and costs one per move. The maximum exists since length above $\lambda|E|$ cannot improve on stopping. Projecting to $D\subset S$ deletes the disks initially outside $D$ and preserves ranks and eligibility of the others. Write $\Phi_D$ for this projected value when the starting board is understood.

For a path $Z:c\to c'$ on $S$, put $E'=E\setminus\operatorname{Act}(Z)$. Concatenation gives

$$
 \lambda|E\setminus E'|-|Z|+\Phi_S(c',E')\le\Phi_S(c,E). \tag{1}
$$

This holds at **every** observation time. Changing only $E$ by one disk changes the value by at most $\lambda$. For $q=|S|$, $D=S\setminus\{h\}$ consider

$$
 \lambda|E\cap\operatorname{Act}(W)|-B_\mu(W)
 \ \le\ C_q+\Phi_D(c_D,E_D). \tag{R}
$$

For fixed $W$ the hardest choice is $E=\operatorname{Act}(W)$ by monotonicity and the preceding Lipschitz bound. In particular a proof for this choice allows arbitrary already credited disks at a later cut.

The related **raw** conjecture is

$$
 \Phi_S(c,E)-\Phi_D(c_D,E_D)
 \ \le\ K_q(\lambda)-K_{q-1}(\lambda). \tag{M}
$$

If the supporting line at $\mu$ holds on $q$ pegs, then $J_\mu\le K_q(\mu)$ and (R) implies (M). The reverse argument would require a lower bound on the actual replay gain. The distinction matters.

**A separate route to FS.** At each slope, (M) telescopes over peg deletions. More economically, the supporting line on $q-1$ pegs and (M) just on $q$ give $\Phi_S\le K_q(\lambda)$. Choose all disks eligible. This proves the essential-path line, hence at all prices gives tower optimality by [propagation](general-peg-propagation.md). For six pegs at slope eight the proposed raw bound is $365-190=175$. This route would bypass $Q_6$. Its difficulty includes the case of a tower on the deleted peg, where the projected value is zero.

## 3. Only one arm needs the estimate

Take $p=q+1$ pegs. The left uses $D\cup\{g\}$, the right $D\cup\{h\}$, with $|D|=q-1$. Disks on the other private peg stay fixed and can be omitted on each arm. Let $E$ on the right consist **only** of the right-exclusive disks. Choose an optimizer $Z$ of $\Phi_D(c_D,E_D)$.

Read $Z$ backwards as a preparation for the left. It ends at exactly the correct board, including all uncredited helpers. Put back disks outside $D$ unchanged. Every credited disk moved by $Z$ is new to the left. By the forbidden-prefix bound,

$$
 \lambda|\operatorname{Act}(L)|-B_\mu(L)\le A_q-\Phi_D(c_D,E_D).
$$

Adding (R) on the right gives, for the union size $m$,

$$
 \lambda m-B_\mu(L)-B_\mu(R)
 \le A_q+C_q=K_q(\lambda)+q-1. \tag{2}
$$

Thus (R) on **either** arm suffices. For the second six-peg price these constants are $A_5=140$, $C_5=54$, total 194. If (2) fails by $e>0$, both one-sided excesses with their respective exclusive sets must be at least $e$. No order of ownership enters this argument.

There is another proof when both arms admit (R). Allocate each disk to just one arm that moves it. Reverse one optimal projected path and follow the other. The two sets of rewards are disjoint and their combined net gain is at most $K_{q-1}(\lambda)$ by the essential-path line. This gives $2C_q+K_{q-1}(\lambda)$, the same constant. One can insert an arbitrary actual path on $D$ between these two starts, assign each disk to one of the three pieces and subtract the middle length as well.

## 4. A chain of arbitrary peg sets

Let a single legal path have consecutive words $W_1,\ldots,W_s$ on peg sets $S_1,\ldots,S_s$, $s\ge2$. Put $D_i=S_i\cap S_{i+1}$. Suppose both end sets have at least one peg outside their neighbor. With (R) on the **first deletion at each end**, (M) for the other deletions and a supporting line for the last remaining set, we have

$$
\begin{aligned}
 \lambda m-\sum_i |W_i|-J_\mu(W_1)-J_\mu(W_s)
 &\le \sum_i K_{|S_i|}(\lambda)-\sum_{i<s}K_{|D_i|}(\lambda)\\
 &\quad-K_{|S_1|}(\mu)-K_{|S_s|}(\mu).
\end{aligned} \tag{3}
$$

Here $m$ is the union of all active sets. At a singleton end set take the raw version, since the replay bonus and the subtracted $K_1$ are zero.

**Proof.** Assign each active disk to one piece where it moves. Replace the last piece by a path starting at its left endpoint on $D_{s-1}$, retaining its original set of eligible disks. The first deletion costs $C_{|S_s|}$ with the replay term on the left. Further deletions cost the successive raw differences. The total charge is $K_{|S_s|}(\lambda)-K_{|D_{s-1}|}(\lambda)-K_{|S_s|}(\mu)$. Disks outside the intersection simply stay fixed during the replacement. Append the replacement to the preceding piece and combine their disjoint eligibility sets. Its raw gain is at least the sum of their gains. Continue from the right using raw deletion down to the second piece. From the left apply the end step in reverse and finish with the supporting line on the second piece. For $s=2$ reduce both ends to the intersection and use its line. Empty intersections have zero value. This also proves the raw version with both replay terms and both endpoint deductions removed.

No running-intersection assumption is needed. A peg may disappear and return. The replacement is at a free end, and its **joining board** is preserved. Replacing an internal piece from just one endpoint would be invalid. For example $123,234,341,412$ are allowed. Dropping all terms for repeated pegs or claiming a fresh replay bonus at **each** internal cut would require another proof. With the actual excess at each deletion added to the right, the same calculation is unconditional whenever the final supporting line is known.

## 5. A cut at a stationary common disk

Here is a reduction of (R) that does not assume a favorable ownership order on larger disks. Assume the tower bound on $q$ pegs and (R) for $q-1$. The same proof is local if the particular smaller instance is verified separately.

**Prefix shift.** Any initial segment avoiding $h$ may first be transferred to the projected path in (1). The remaining eligibility is updated at the new board. Its replay is a subsequence of the original. Hence a shortest failure must begin by touching $h$.

**Stationary case.** Suppose the smallest disk initially on $D$ never moves in $W$. Then (R) holds. There is no restriction on how often larger disks move. If $D$ starts empty the usual tower bound suffices.

**Proof.** Take all active disks eligible. Inactive disks starting on $h$ can be discarded. Write $f$ for the stationary disk on $I\in D$. All $s$ disks below $f$ start on $h$. Choose the largest $b\le s$ such that all first $b$ move at or after the first departure $t$ of disk $b$. Use $b=0$ and the start if $s=0$.

* For $b=s$ take $\tau$ just before $t$ and $B=I$.
* For $b<s$ take $\tau$ just before the first departure of disk $b+1$. Some disk among the first $b$ is stationary from $\tau$ onwards by maximality. Its peg $B$ differs from $h$.

Remove the first $b$ disks. Up to $\tau$ the remaining path $U$ avoids $h$ since an unmoved disk blocks it, or this part is empty. From $\tau$ on the remaining path $V$ avoids $B$. Keep the real moves of the first $b$ from $t$ on, and interleave a replay of $V$ on larger ranks. The small disks clear both endpoints at each retained upper slot. The omitted small moves before $t$ cost at least $e_q(b)=(F_q(b)-1)/2$ for $b>0$, with $e_q(0)=0$. Thus

$$
 B_\mu(W)\ge \mu b+e_q(b)+|U|+B_\mu(V),\qquad
 \mu b-e_q(b)\le C_q-C_{q-1}. \tag{4}
$$

The second inequality is the [tower calculation](general-peg-replay.md#5-removing-a-tower-on-one-arm) for $q\ge4$. At $q=3$ use $e_3(b)=2^{b-1}-1$ for positive $b$.

Use the smaller (R) on $V$ with private peg $h$ and credit only disks not yet moved in $U$. Its projected optimizer uses $D\setminus\{B\}$. In the original projection first run $U$, then this optimizer. Their boards agree because $U$ avoided $h$, and disks on $B$ can stay still throughout the optimizer. No removed low disk was initially on $D$. Equation (1) pays for all credits in $U$ plus the later gain. Adding (4) proves the assertion.

On two pegs (R) is immediate from the single possible active disk. On three pegs if the smallest common resident moves, one move of it in the projection earns $K_2(\lambda)=\lambda-1$, so the free bound suffices. Together with the stationary case this proves (R) on three pegs. At larger peg counts the same argument works when the projection earns $K_{q-1}(\lambda)$. Therefore a first failure in peg count, minimized also in length, must start with an edge incident to $h$, must move the smallest common resident and must have a nonsaturated projection, subject to the tower and free hypotheses. This is a reduction of a **stronger** problem. It does not say that every such one-arm failure supplies a pair.

## 6. A time-dependent test at the open six-peg price

This test uses the existing [four-peg residual argument](replay-triple.md#7-a-stronger-restriction-at-the-second-price), including its manuscript assumptions. It does not assume (R) or (M). Use $\lambda=8$, $\mu=4$. Orient $f$ as the first common **exclusive** disk, owned by the left. Below $f$ write $S$ for the small shares and $u_1,\ldots,u_s$ for the ordinary right-exclusive disks on $h$. Let $M$ count the right moves of $S$ and $H$ be their four-peg gathering cost onto the peg of $f$.

Use $k,t,\tau,B$ of [the earlier cut](replay-triple.md#5-reducing-the-six-peg-pair), obtained as in §5 above using only the ordinary disks. First erase $S$ on the right and gather it on the left. As in the earlier proof the upper replay starts after $\tau$. We now allow a **second observation** $v$ at any board up to $\tau$ for which all first $k$ ordinary disks move strictly after $v$. Let

* $N(v)$ count moves of these $k$ through $v$,
* $m_i(v)$ count moves of $i\in S$ strictly after $v$,
* $S_0=S$ if $k=s$, otherwise $S_0=\{i\in S:i<u_{k+1}\}$.

Then the following condition suffices for (2):

$$
 H-M\le
 \max_v\left[25-4k+N(v)+
 \sum_{\substack{i\in S_0\\m_i(v)>0}}(4-m_i(v))_+\right]. \tag{5}
$$

Indeed keep the ordinary tail and exactly those eligible shared tails with positive gain. They are all smaller than any remaining upper disk. These actual low moves fit with any chosen upper subsequence. Each chosen share contributes four in place of its retained letters. No credit for the same move is spent twice. The ordinary contribution is $4k+N(v)$ and $C_5-C_4=25$. The upper argument still uses the full gathering and the same forbidden prefix. This proves (5). One need only inspect changes in the counts and the last permissible boundary. Early cuts can recover a share already finished at $t$. Later cuts can omit more ordinary moves.

For example, in a surviving four-share case the previous manuscript gives $5\le M<H\le9$. Now $9\le k\le20$ is necessary. At the board before $t$, $N\ge e_5(k)$, and $25-4k+e_5(k)\ge4$ for $k\le8$ or $k\ge21$. At $k=9$ the slack is two, so $H-M\ge3$. At **every** permissible $v$ the extra gains in (5) must fit strictly below the shortfall. This restriction is on the ordinary ranks and last-move times, independent of the number of larger disks.

### Choosing times separately by rank

**[Lean theorem](../../lean/HanoiReplayNested.lean).** On any legal path choose a time interval $[a_i,b_i)$ per disk, using zero-based move indices. As rank increases, let the starts be nondecreasing and the ends nonincreasing. Retain exactly the moves of each disk in its interval. This is a legal replay on the number of disks still moved. One may first project out unwanted ranks, translating observation times by counting retained slots.

Start disk $i$ at its actual position just after $a_i$ moves. At any retained move of disk $j$, all smaller retained disks are still within their own windows. Their positions therefore agree with reality at that move. This proves legality and preserves the edge word as a subsequence. The declarations `trace`, `replay` and `score` check the construction through the existing replay definitions. This proof covers an unbounded number of observation times. It makes no assertion that these replays are always optimal.

For application to (5), let $T$ be the length of the right arm, $N_*$ the **total** number of moves of $u_1,\ldots,u_k$, and sort these disks and $S_0$ together. On any subset choose nested tails $[v_i,T)$ with $v_i\le\tau$. The upper slots after $\tau$ still fit. For the first $i$ candidate ranks, let $D_i(v)$ maximize replay gain with starts at most $v$. Starting with $D_0=0$ use

$$
 D_i(v)=\max\left(D_{i-1}(v),\
 \max_{\substack{0\le w\le v\\m_i(w)>0}}
 (D_{i-1}(w)+4-m_i(w))\right).
$$

Here $m_i$ also counts ordinary moves when $i$ is ordinary. A sufficient condition improving (5) is

$$
 H-M\le25-8k+N_*+D_{k+|S_0|}(\tau). \tag{6}
$$

The term $N_*+M$ counts actual letters once. The dynamic program adds only replay gain. A running maximum gives linear work per rank in the word length. The [checker](../../checks/verify-replay-nested.py) also handles two moving boundaries by a two-dimensional maximum. On a four-peg tower the legal disk sequence $1,2,3,2,1,4,5,4,6$ at weight two gives gains 3 with whole disks, 5 at the best common suffix with optional disk deletion, and 6 using separate starts. The last replay retains slots $3,4,5,7,8,9$ numbered from one.

### A new order restriction at four small shares

Write $a=|S|$, $s_1<\cdots<s_a$ for these shares. For $0\le j<k$ put $r_j=\#\{s_i<u_{j+1}\}$, $b=k-j$ and $\sigma(b)=25-4b+e_5(b)$. A sufficient condition is

$$
 H\le a+3r_j-4j+\sigma(b)
   +\min\{e_5(j+1),\,e_4(b)-e_5(b)\}. \tag{7}
$$

Here is the second size cut. Observe the board immediately **before the first departure of $u_{j+1}$**. Call the first $j$ ordinary disks and the $r_j$ shares the lower set. Replay $u_{j+1},\ldots,u_k$ from $t$ as before. This last group omits at least $e_5(b)$ moves by projection onto its original tower.

* If every lower disk moves after the observation, start their replay there. The earlier clearing of $u_{j+1}$ cost at least $e_5(j+1)$ ordinary moves. Their omission is in addition to the omissions on the last group.
* Otherwise a smaller disk is fixed from this observation on, off the private peg. The last group has made **no move yet**. Through the first departure of $u_k$ it has at most four pegs, so the omitted cost on it is at least $e_4(b)$. Start all lower disks at time zero.

Both choices respect nested starts. The $a-r_j$ other shares each supply at least one discarded letter. In addition to the omitted letters the retained disks supply $4(k+r_j)$. Subtract $8k$ and add 25 to obtain (7). In the second case the four-peg bound **replaces** the five-peg bound for that group.

For $a=4$ the earlier argument leaves $9\le k\le20$ and $H\le9$. For $j=0,1,2$ we have $b\ge7$, $e_4(b)-e_5(b)\ge 2$ in this range, and $e_5(j+1)=j$. Therefore $r_j\ge j+2$ gives a right side at least $4+3(j+2)-4j+j=10$. A failure must satisfy

$$
 \boxed{u_1<s_2,\qquad u_2<s_3,\qquad u_3<s_4.}
$$

The letters L,R,L among **exclusive** common pegs do not decide this test. It compares shared ranks with the private tower and uses the actual first departure times. The test is a manuscript corollary of the earlier four-peg residual step. The Lean result proves the nested replay operation itself.

### Adding the estimates at many observations, without (R) or (M)

Here is a general form of the two-cut argument. It uses actual tower distances, so there is no FS premise. On $q\ge4$ pegs let $\epsilon_q(x)$ be the minimum number of moves **before** the first bottom move from a tower of $x$ disks. Thus $\epsilon_q(x)=(H_q(x)-1)/2$ for $x>0$ by reflection. Here $H_q$ denotes true tower distance.

Use disjoint groups $G_1<\cdots<G_d$ ordered by size, optionally followed by a larger group $U$. Other disks can be erased. At time $c_i$ group $G_i$ consists of $k_i>0$ designated disks on one peg and $a_i$ other disks, each of the latter moving later. In the projection onto the designated disks let $t_i$ be the first departure of their bottom after $c_i$. Require every designated disk to move from that move onwards, and the next observation $c_{i+1}$ to be at or after that move (even the board immediately before it suffices). After the last such gate use any replay on $U$ confined to slots after $c_{d+1}$. Write $V$ for the corresponding upper word.

For one group omit the index, number the designated disks $u_1<\cdots<u_k$ and put $r_j=\#\{\text{other disks of this group smaller than }u_{j+1}\}$. Define

$$
 P_i=\max_{0\le j<k}\left[
 \mu(k+r_j)+a-r_j+
 \min\{\epsilon_q(j+1)+\epsilon_q(k-j),\,\epsilon_{q-1}(k-j)\}\right].
$$

Then, with $L_0$ the number of letters **outside** the groups $G_i$ (including all upper letters),

$$
 \boxed{B_\mu(W)\ge L_0+J_\mu(V)+\sum_{i=1}^d P_i.} \tag{8}
$$

Indeed, in each group observe the board just before the first departure of $u_{j+1}$ after $c_i$. If all $j+r_j$ smaller disks still move, start them there. Otherwise start them at $c_i$ and use the peg blocked forever by a finished smaller disk for the four-to-three or general $q$-to-$(q-1)$ reduction. Start the remaining designated disks just before $t_i$ in either case. All retained starts across groups are ordered by size. Letters of different groups are disjoint even when the time intervals overlap. Each group has its own maximizing $j$. All retained low disks agree with reality at every selected upper slot. This proves (8). It also works with different allowed peg counts for the group projections after their observations, provided each indicated projection really stays on its stated set of pegs.

This supplies a sufficient test for any number of gates. What is missing is a theorem selecting profitable groups and observation times for **every** hard input. In particular an arbitrary initial configuration need not contain many long towers with the required later activity.

## 7. A failed simplification and reproducible checks

One can bound $\lambda|E\cap\operatorname{Act}(W)|-B_\mu(W)$ above by summing $\lambda-\max(\mu,r_i)$ for moved eligible disks with move counts $r_i$, and subtracting the moves of ineligible disks. This keeps all moves of a chosen disk or none. Replacing the left side of (R) by this upper bound is **false**. On four pegs with $\lambda=4$ start five eligible disks on $h=0$. Play

$$
 1:0\to2,\ 2:0\to1,\ 1:2\to1,\ 3:0\to2,\
 4:0\to3,\ 3:2\to3,\ 5:0\to2 .
$$

Every disk moves at most twice, yielding ten against $C_4=9$ and zero projected value. Formula (8) explains how to recover the missing credit. Use $G_1=\{1,2\}$ at the start, $G_2=\{3,4\}$ after two moves and $U=\{5\}$ after five moves. Both pairs start as towers in projection and their bottom moves are slots 2 and 5. Take $j=0$ on each pair. Both contribute $2\cdot 2+1=5$, and the upper letter contributes two. Retaining slots $2,3,5,6,7$ gives $B_2\ge12$. This replay starts disk 1 on 2 and disk 3 on 2. The other three start on 0. No single common suffix with optional whole-disk deletion earns the same gain.

The [C++ checker](../../checks/verify-replay-boundary.cpp) solves the raw and simplified problems by dynamic programming on boards modulo simultaneous peg permutations. It tries every eligible subset and inequivalent deleted peg. In raw mode an eligible first move earns $\lambda-1$ and subsequent moves cost one. In clip mode the first earns $\lambda-\mu$, the next $\mu-1$ are free and later moves cost one. A digit per disk counts the remaining discounted moves. Discounted edges reduce the digit vector. Within a fixed vector, reversible unit-cost edges are relaxed to convergence. In both modes the projection is always raw. Larger ineligible disks can be appended to include smaller instances since they cannot help smaller disks.

~~~sh
lake build HanoiReplayNested
lake env lean checks/CheckReplayNested.lean
python -S checks/verify-replay-nested.py
c++ -O3 -std=c++17 checks/verify-replay-boundary.cpp -o boundary
./boundary 4 10 4 raw
./boundary 5 9 4 raw
./boundary 6 9 2 raw
./boundary 4 5 4 clip
~~~

The first three maxima were $15,22,5$ against bounds $15,24,5$ respectively. The last command reports $10>9$ and exits with code 1 as intended. None of these runs tests the full replay quantifier or establishes the second six-peg price.
