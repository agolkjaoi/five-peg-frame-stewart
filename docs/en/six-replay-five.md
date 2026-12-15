# A proof candidate for the six-peg Frame–Stewart conjecture

[日本語](../six-replay-five.md) · [Previous level](six-replay-six.md) · [Checker](../../checks/verify-six-replay-five.py) · [Conditional Lean conclusions](../../lean/HanoiSixReplayConclusion.lean) · [Arbitrary peg counts](replay-profile.md)

**Status.** This is a computer-assisted manuscript for review. The argument below supplies the last positive-index price $Q_6(5)$. With the preceding manuscripts and the five-peg capacity check it gives, for every $n\ge0$,
$$
 \boxed{H_6(n)=F_6(n)}
$$
and, for $n\ge15$,
$$
 \boxed{4\Gamma_6(n)=F_6(n)+11}.
$$
Here $H$ is the actual tower distance, $F$ the least cost of a Frame–Stewart plan, and $\Gamma$ the minimum length of a path moving each disk at least once with both endpoints free. Below 15 the essential minimum is $n$ by the single-move construction. The essential formula also extends back to $n=5$ where the expressions agree.

**Verification status.** The [Lean proof](replay-switch.md) establishes both results for all sizes, using a different argument at high levels. It uses `native_decide` for the [five-peg exclusion on 21 disks](free-slots.md). Independent review of the statements and the manuscript is pending.

## 1. Proof map

For a sequence of unordered peg pairs $W$, take the maximum of $|W|+\mu j-|X|$ over subsequences $X$ playable on $j$ disks, all moving. The empty choice is allowed. Call this $B_\mu(W)$. The two arms $U,V$ start from one board, omit different pegs, and together move $m$ disks. The remaining price here is
$$
 B_4(U)+B_4(V)\ge8m-194 .
$$

The following chain specifies which parts of the repository this argument uses.

1. [Free replay and the supporting lines](general-replay-finite.md) on three through five pegs are available from [the five-peg proof](five-exact.md). The [asymmetric four-peg argument](replay-corner.md#6-consequence-for-the-six-peg-reduction) allows a preparation on a five-peg left arm. It includes the [three-shared-disk proof](replay-triple.md) and its earlier special cases.
2. [The two cuts](replay-packets.md), [the initial group and the request word](replay-frontier.md), and [the arm reduction, §2](six-replay-tail.md) give the setup in §2. These steps work at every level considered here, independently of any six-peg price.
3. For $l\ge61$ use [the tail](six-replay-tail.md). For $12\le l\le60$ use [the cover estimates](six-replay-covers.md). Next use [the interval argument](six-replay-credit.md) for $9,10,11$, [successive slopes](six-replay-slopes.md) for 8, [the straddling interval](six-replay-seven.md) for 7, and [the late choice of shares](six-replay-six.md) for 6. We need the price proofs in those notes, independently of the historical cutoffs.
4. For $l=5$ use §§2–4 below. The extra finite geometric lemma concerns six retained disks on **four** pegs. The only large capacity exclusion in this route is the existing [five-peg test](free-slots.md) on 21 disks. No exhaustive search on 71–126 disks is used.

## 2. Parameters and small numbers of shares

Use [the preceding proof](six-replay-six.md) with
$$
 \mu=4,\quad J=9,\quad K=29,\quad L_*=91,\quad (C_0,C_1,C_2)=(1,5,25).
$$
The $k$ ordinary disks start on the private peg $P$, the $g$ low shares on the four common pegs. The ordinary bottom departs at $t$ and the upper requests end strictly before $v\ge t$. Count the right low moves strictly before $t$ and $v$ as $L_t,L$. The prefix copied for $j$ retained shares costs $A_0$. With $E=E_5$, $G=\Gamma_5$, $f=F_4$ and the same gathering bounds $A$, set
$$
 z=L_t-4k+25,\quad y=z-A_0,\quad Y=L-4k+25-A_0,\qquad
 V(j)=4(2j-g)+G(g-j).
$$
The charge remaining after copying must be at most $V(j)+Y$. The term $G(g-j)$ counts original letters erased on the left. A failure requires $1\le g\le9,\ k+g\le29,\ Y<4g$. Before copying we have
$$
 E(k)-4k+25\le z\le h(g)=\min(4g-1,\ 37-4g-(a_g-g)),\quad
 a_g=\min\{a\ge g:A(a)>4g\}.
$$
The nine upper bounds are $3,7,11,15,15,12,8,5,1$. In particular $k\ge2$. Also $G(i)=i$ through nine disks. For a fresh scan after $t$, use [the first section of level 6](six-replay-six.md#1-erased-letters-and-the-final-part-of-the-path). The two tests there are checked with $\delta=E(k)+G(k+g)-4(k+g)+25$. Thus at most three different common pegs occur in the post-$t$ requests.

Let $e$ shares have entered $P$ before $t$. Each has also exited, so $2e\le z$. For $g\le6$ use the following entry thresholds.
$$
 \begin{array}{c|rrrrrr}
 g&1&2&3&4&5&6\\ \hline
 a&0&0&0&1&2&4
 \end{array}
$$
If $e\ge a$, use [the switch at that entry and the time-order recurrence](six-replay-six.md#3-switching-at-a-specified-entry). Use $H(d)=\max(2,E(d))$ through 10 and $15+2(d-10)$ thereafter. The first completion gives $3a+G(g-a)$ instead of $5a+G(g-a)$. A straddler gives one more. The final straddler test at an endpoint with $u$ shares touched uses $1+Z_N(1)+2u+G(g-u)$. All payment tests use the displayed $V$. Of 34 triples $(g,m,c)$, six have an empty interval of budgets and 28 use the time-order test. This checks 99 suffix candidates and 200 transitions.

## 3. When the final list uses at most three pegs

This leaves $g\ge7$ or $e<a$. Put $b=g-e$. Any chosen subset of the $b$ shares that have yet to enter $P$ can be copied through the board just before $t$. We have $y\ge2e$. For three common pegs use [the two options at the missed peg](six-replay-six.md#2-switching-just-before-the-ordinary-bottom-leaves). The checker tests 16,078 rows of counts. With no post-$t$ requests, gathering $j\le b$ directly on $B$ for $A(j)$ suffices except at $g=9$, treated below.

Suppose there is just one distinct pair. If it misses $B$ use direct gathering for $g<9$. At $g=9$ select six of the nine and gather on $B$ at $t$ for at most 17 by §4. Since the list is nonempty, $t$ itself and another ordinary move count by the test below, leaving an allowance of $V(6)+2=17$.

For a pair containing $B$, let $r$ of the $b$ shares first enter $P$ after $t$ by the **last request**. Put
$$
 d={\bf1}_{F_5(k-1)>4k-25+h(g)},\qquad R=2e+1+d+r .
$$
The 1 is for $t$ itself. The $d$ counts a further ordinary move forced before the first request, as in the preceding proof. Two plans are available.

* Stop copying just before $t$ and use the single-pair construction of level 6. Its net cost may be paid out of $R+{\bf1}_{r>4}$. Indeed five or more first entries from the four common pegs require at least one further share move. Otherwise all these disks would move directly to $P$ once each. Two starting on the same peg cannot do so.
* Copy $j\le b-r$ shares through the last request itself. The $r$ entry moves and the $2e$ earlier moves remain disjoint from these copies. If $A(j)-V(j)\le R$ we can gather directly. Here we do not need to count any further share move.

The integer tests cover all these cases except $g=9,r=0$, included in §4. At $g=9$ the cap forces $e=0$.

## 4. Nine shares and the choice of six

Suppose all nine can be copied through the last request using only common pegs. If there is no request we can use the initial board. With no post-$t$ request use the board just before $t$ instead. In each case fix this copying horizon, independent of which six we choose.

**Small geometric lemma.** On four pegs, with one specified target, any six disks can be gathered for at most 17 moves. Among nine disks, if at least three pegs are occupied and no peg carries six or more, some six can be gathered for at most 15 moves after projecting away the other three.

The function **nine** in the [certificate](../../checks/verify-six-replay-five.py) proves the lemma by finite calculation. Encode a board by its pegs in increasing order of disk size. Breadth-first search from the corner on peg 0 visits all $4^6=4096$ boards, and 156 have distance greater than 15. For $i=7,8,9$ append a peg to each remaining word of length $i-1$ and retain a word precisely when **every** one-disk deletion is in the preceding list. This tests that every six-subset is expensive, by induction. There are 60 survivors at each new length. At length nine each occupies at most two pegs or has at least six disks on one peg. This proves the claim with arbitrary target by relabelling.

A [separate check](../../checks/verify-replay-profile.py) encodes moves by the smallest disk on either endpoint of each pair and directly tests all 250,152 nine-disk boards meeting the occupancy hypotheses.

For each low share $i$ let $q_i$ be its number of original left moves minus one, plus its right moves up to the copying horizon. All $q_i$ are nonnegative. For any erased triple $D$, the true net allowance for the other six is at least
$$
 4(12-9)+3+\sum_{i\in D}q_i=15+\sum_{i\in D}q_i .
$$
Indeed the left erasures pay the three units and their excess. The right moves of the erased shares are not copied, and the ordinary cost $E(k)$ is disjoint from all share moves. If the sum of the nine $q_i$ is at least two, erase a triple capturing two units and use 17.

Otherwise at least eight shares made exactly one move on the left and none before the copying horizon on the right. These still occupy their original pegs. No two disks moving once on an arm can have the same unordered pair, since the smaller blocks one of its endpoints throughout. There are only four pairs incident to one peg and seven incident to two specified pegs on the five-peg left arm. Thus the eight occupy at least three pegs and at most four of them occupy any one peg. Even including the ninth, at most five are on any one peg. Apply the 15-move part of the lemma, choosing the erased triple accordingly. This proves the last case.

## 5. Consequences and reproducibility

The proof route uses the following two inputs.

* **FiveCap.** A five-peg path on 21 disks with each disk moving one to three times is impossible. See the [Lean certificate and two C searches](free-slots.md). This gives $\Gamma_6(n)\ge4n-85$ at every size and avoids using the 43 additional exclusions for the initial six-peg price.
* **Positive prices.** For each index $t\ge1$ use $Q_6(t+4)$ from the manuscript chain in §1. These are inequalities on arbitrary arms, without restricting the replay size.

The [Lean file](../../lean/HanoiSixReplayConclusion.lean) takes precisely those hypotheses. From slope four onwards it doubles the supporting lines by the fork inequality. The initial slope two uses the pair bound. The sharp essential values follow on the full cells starting at 15 disks. The tower result holds for **all** sizes by the same-cell or propagation argument. The statements are **six_lines_of_positive**, **six_essential_of_positive**, **six_fs_of_positive**.

[The combined proof](../../lean/HanoiFreeConclusion.lean) supplies both hypotheses. [Level 5](../../lean/HanoiReplaySwitchLast.lean) uses two observations after the final first entry. [All positive prices](../../lean/HanoiReplaySwitchComplete.lean) follow with no schedule assumptions. See [the checks](replay-switch.md#results-and-checks) for the distinction between kernel replay and native certificate verification.

~~~sh
python -S checks/verify-six-replay-five.py
python -S checks/verify-replay-profile.py
lake build HanoiFreeConclusion
lake env lean checks/CheckFreeSlots.lean
lake env lean checks/CheckReplaySwitchRange.lean
lake env lean checks/CheckReplaySwitchFinal.lean
lake env lean checks/CheckReplaySwitchLast.lean
lake env lean checks/CheckSixReplayConclusion.lean
lake env lean checks/CheckReplaySwitchComplete.lean
~~~

For verification of the preceding levels also run the scripts in the notes linked from §1 and the capacity programs in [the reproduction instructions](free-slots.md#5-reproduction). The local tests do not verify the extraction of observations or the use of the asymmetric lemma. Those are important places for independent scrutiny.
