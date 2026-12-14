# A single disk detects the maximum clearance gain

[日本語](../replay-center.md) · [Rank induction](replay-gates.md) · [Earlier six-peg bounds](prescribed-clearance.md) · [Lean](../../lean/HanoiReplayCenter.lean) · [Checker](../../checks/verify-replay-center.py)

**Manuscript theorem.** At weight four there is a necessary and sufficient condition for maximum gain on words avoiding a given peg. It works for arbitrary peg counts, independently of FS optimality, FiveTest and finite case classifications. Lean verifies the tower bound and the accounting given the geometric certificates. The constructions of those certificates are proved below on paper.

## 1. Criterion

Use $p\ge3$ pegs, a distinguished peg $E$ and its complement $R$. A word $W$ requests sets of pegs to be simultaneously empty in order, with coincident observations permitted. Let $C_p(n;W)$ be the minimum number of moves on $n$ disks with free endpoints, with each disk required to move. Put
$$
 A_{p,4}(W)=\max_{n\ge0}(4n-C_p(n;W)).
$$

Suppose no request mentions $E$. Write $\rho_R(W)$ for the least number of moves of **one disk confined to $R$** satisfying the requests. For this test alone the disk may remain still. Use infinity for an impossible request.

$$
 \boxed{ A_{p,4}(W)=p^2-1\quad\Longleftrightarrow\quad \rho_R(W)\ge4 .} \tag{1}
$$

The left hand side is the smallest possible price in this setting. When the criterion holds,
$$
 C_p(n;W)\ge\max\{n,\ 2n-(p-1),\ 4n-(p^2-1)\}, \tag{2}
$$
with equality through $\binom p2$ disks. The lower bound in (2) still holds if $E$ occurs in requests and $\rho_R(W)\ge4$.

**One scan.** Start with all of $R$ possible. Remove forbidden pegs at each observation. On running out of possibilities charge one move and restart with all pegs allowed at the current observation. If even this set is empty, return infinity. This is optimal because extending the first stationary segment to its maximum length and trimming the following segments cannot increase their number.

Include the observation charging move two in **both** halves. The prefix costs two and the suffix costs exactly the remaining count, since this observation starts the new segment. Thus a cost of at least four gives two halves of cost at least two each. A request forbidding all of $R$ can itself serve as the cut.

## 2. Activating a tower

Any path of length $T$ on $q$ pegs starting from a tower and moving all $n$ disks satisfies
$$
 4n-T\le q^2-1. \tag{3}
$$

On $q\ge3$ pegs, disks moving just once use distinct unordered pairs since the smaller would always block one endpoint of the larger move. Hence $\Gamma_q(n)\ge2n-\binom q2$. The [same-size clipping lemma](../../lean/HanoiTowerClip.lean) gives the following bound on true transfer distance.
$$
 H_q(n)\ge4\Gamma_q(n)-2q+1\ge 8n-2q^2+1.
$$
For $n>0$ stop at the first bottom departure. Reflect the preceding part in time, exchanging source and destination, to obtain $H_q(n)\le2T-1$. The empty tower and boards with one or two pegs are immediate.

To attain (3) divide $\binom q2$ disks from the top into batches of sizes $q-1,q-2,\ldots,1$. Move each batch onto a fresh peg, leaving the completed towers untouched. At size $k$ there are $k+1$ pegs left, so the upper $k-1$ disks can each park separately and then return onto the bottom disk after its move. This costs $2k-1$ per batch and $(q-1)^2$ in total. Exactly $q-1$ disks move once, the rest twice.

Reverse the construction to gather everything on $E$ before all requests. This proves $A_{p,4}\ge p^2-1$ whenever $E$ is unmentioned. Retaining the single movers first yields the upper bounds needed for equality in (2) through $\binom p2$.

## 3. A condition on a single intermediate board

**Lemma.** Cut an essential path at a board and read both arms outwards, reversing the past. Suppose each disk away from $E$ at the cut moves on each arm, and whenever it moves just once on an arm its destination is $E$. Then the total length $L$ satisfies $4n-L\le p^2-1$.

**Proof.** Delete disks making four or more moves in total. The hypotheses persist, and $4n-L$ can only increase. Use the remaining sizes and lengths below. Every disk moving just once on an arm traverses a pair incident to $E$, including disks initially on $E$. Such pairs are distinct within an arm.

If all disks move on both arms, let $d$ move twice on arm B. Each of these moves once on A. Thus $n-d\le p-1,\ d\le p-1$ and $4n-L\le 2n-d\le3(p-1)\le p^2-1$.

Otherwise let $f$ be the smallest disk stationary on either arm. Call its stationary arm B and the other arm A. Disk $f$ starts on $E$. Split the disks as follows.

| Group | Size | At the cut | Activity |
|---|---:|---|---|
| Small | $m$ | Smaller than $f$ | Both arms |
| Tower | $u$ | At least $f$, on $E$ | A only |
| Outside | $a$ | Larger than $f$, off $E$ | Twice on B and once on A |

Indeed an outside disk cannot reach $E$ on B because of $f$. It therefore moves at least twice on B, leaving exactly one move $X\to E$ on A. These $a$ pegs $X$ are distinct.

Observe A at time $\tau$ just after the first departure of the tower bottom. Each outside disk is still on its $X$. If smaller than the bottom, it would otherwise permanently prevent that departure. If larger, it could not land on the bottom.

### Paying for the outside disks at the second observation

A smaller disk can temporarily use an outside disk as a base. To account for this, retain a subset of the small and tower disks specified below. We will have a preparation with these properties.

1. The retained $N$ disks start from one tower, and the preparation of length $T$ reaches their actual board at $\tau$ with every disk moved and $E$ empty.
2. The $q$ permitted pegs include $E$ and every $X$.

Suppose $e$ of the $a$ pegs $X$ are empty of retained disks at $\tau$. Start with $e$ extra disks below the tower and after the preparation move each to a different such peg. Applying (3) to the extended preparation gives
$$
 4N-T\le q^2-1-3e.
$$
On the remaining $a-e$ pegs a retained disk must pay a departure **after** $\tau$ before the actual $X\to E$. These distinct moves are separate from the $3a$ moves of the outside disks. Together they cover the entire outside contribution $a$, with $2e$ to spare.

### Handling the small disks

Let $d$ of them move twice on B. Then $m-d\le p-1$.

**Case $d\ge1$.** Each of these $d$ disks moves once on A, on some pair $EY$. If it moves $E\to Y$, it initially bars the whole tower and then blocks $Y$. If it moves $Y\to E$, it cannot leave $Y$ until the bottom has moved. In both cases it is smaller than **every** tower disk. Hence the tower cannot use any of these $d$ pegs through $\tau$. The pegs $Y$ are distinct and disjoint from the outside pegs $X$ by the single-move pair bound on A.

Retain only the tower, taking $N=u,\ q=p-d$. Since the small disks cost at least $2m+d$,
$$
 4n-L\le(p-d)^2-1+2m-d-2e\le p^2-1 .
$$
The slack in the last step is at least $(d-1)(2p-d-2)+2e$.

**Case $d=0$.** Here $m\le p-1$. Observe A just before the **first move of any tower disk**. At this point the small disks have spent $s$ moves and occupy $b$ pegs away from $E$.

At the cut the small disks off $E$ were on distinct pegs, since each moves once on B and their pairs are distinct. Each small disk initially on $E$ must depart before this observation. Such a departure cannot decrease the number of occupied small-disk pegs outside $E$. Every other move decreases it by at most one. Hence $b\ge m-s$.

Retain the small disks and the tower, taking $N=m+u,\ q=p$. Reconstruct the observed board from one tower on $E$. Send the small disks out in increasing size order. Each final bottom goes directly to its target. Each other disk goes to a distinct temporary peg outside $E$ and the $b$ targets, possible since $m\le p-1$. Place the temporary disks on their targets in decreasing size order. This costs $2m-b\le m+s$, paid by the small disks on B and the prefix on A. Now follow the actual projected continuation of A through $\tau$. Applying the second-observation argument gives $4n-L\le p^2-1-2e$, completing the proof.

## 4. Proof of the criterion and the six-peg consequence

When $\rho_R(W)\ge4$ use the cut from §1. A disk off $E$ there needs at least two moves on either side if it avoids $E$ on that side. This gives the lemma. A single mover in the whole path must be on $E$ at the cut, so there are at most $p-1$ of them. This proves (2) and sufficiency in (1).

If $\rho_R(W)\le3$, take one larger disk following the one-disk route on $R$. For cost zero add one move after the last request. Gather the smaller disks on $E$ as in §2 before all observations and all moves of the larger disk. Its presence never obstructs smaller moves. Thus
$$
 A_{p,4}(W)\ge p^2-1+4-\max(1,\rho_R(W))>p^2-1 .
$$

On six pegs write $R=\{A,B,C,D,E\}$ and use $F$ as spare. Three rounds of $(AB,BC,CD,DE,EA)$ give a 15-letter word with $\rho=4$, itself a walk of a larger disk. Every word satisfying the test gives $A_{6,4}=35$ and $G=85-A_{6,4}=50$.

At the [six-peg cut](prescribed-clearance.md) with $m$ upper disks and words $U,V$, if each passes the test on its own five pegs then $|U|+|V|\ge8m-294$ suffices for the slope-eight line. This is a bound on clearance costs. It does not imply a physical replay of value 50, or that all short pairs meet the test.

On **five** pegs the [eleven-letter example](replay-gates.md) has $\rho(W)=3$ and $\rho(U)=6$ after insertion. Consequently $A_{5,4}(W)\ge25$ and $A_{5,4}(U)=24$. Including the sixth letter of $W$ in both halves gives counts two and one, disproving the version of the lemma with one side weakened to one.

### Nine letters suffice for gain 50 with ordinary replay worth just 11

For $q=p-1\ge3$ and requests limited to pairs, the shortest word with $\rho\ge4$ has length
$$
 1+4\big(\lceil q/2\rceil-1\big).
$$
From the first letter to the first switch, then from each switch to the next, the inclusive interval must cover all $q$ pegs. It needs at least $\lceil q/2\rceil$ letters. Consecutive intervals overlap by one letter.

For even $q$ cycle through $q/2$ disjoint pairs and stop at this length. For odd $q$ start with $AB,BC,AB,BC,AB$ and insert a matching on the remaining $q-3$ pegs once into every gap. One disk shuttles on each separate pair. On $ABC$ start at $(C,A)$, smallest first, and play $2:AB,1:CB,1:BA,2:BC,1:AB$. Thus these words are legal larger-disk paths.

On six pegs take
$$
 W_*=(AB,DE,BC,DE,AB,DE,BC,DE,AB).
$$
Here $\rho=4$ and the ordinary subsequence gain $J_4=\max(4j-|V|)$ is exactly 11. Only one disk can move on $DE$, worth at most three. On $ABC$ only two pairs are available, so at most two singles and at most three active disks fit in five letters, worth at most eight. From $(C,C,A,D)$ in increasing size order take positions $1,2,3,5,7$ and play $3:AB,4:DE,1:CB,1:BA,2:CB$ to attain 11.

Thus $G-J_4=39$. More generally these constructions give $J_4=3q/2$ for even $q$ and $8+3(q-3)/2$ for odd $q$. The comparison concerns legal words and does not require that such shuttles occur in shortest counterexamples. The [checker](../../checks/verify-replay-gates.py) also includes a shortest example $(AC,BD,CE,AB,AD,BC,BE,CD,AC)$ with every disk moving exactly three times.

## 5. A limit of the two-sided visit condition

Let $Z_p(n)$ minimize essential length with free endpoints, requiring every disk to visit $E$ before or at some common cut and again at or after it. Visits need not be simultaneous. The lemma gives $\max_n(4n-Z_p(n))=p^2-1$. Equality with tower activation at all sizes fails.

On three pegs and six disks take $E=0$ and the central board $(0,1,1,0,0,0)$, smallest first. Read each arm outwards. Each triple records disk number, source and destination.

~~~text
101 402 112 210 120 312 101 202 112 501 120 221 101
320 112 210 120 421 101 202 112 301 120 221 101 602

212 102 310 121 220
~~~

This costs $26+5=31$. Inflate the smallest disk to a tower of height $r\ge1$, replacing its 15 moves by transfers costing $2^r-1$ each. Thus
$$
 Z_3(r+5)\le15\cdot2^r+1 < 16\cdot 2^r ,
$$
where the last expression is the exact tower activation cost. At weight 16 the six-disk example gives $16\cdot6-31=65$, exceeding the tower maximum of 64. This limits the use of $Z$ at higher weights. It does not refute a higher-weight analogue of (1).

## 6. Forcing an actual tower at arbitrary weights

For an integer $\mu\ge3$ let $T_p(n)$ be true tower activation cost and $T_p(0)=0$. Put
$$
 D_p(\mu)=\max_n(\mu n-T_p(n)),\qquad
 B(\mu)=\mu+2+\lfloor\mu/2\rfloor(\mu-3).
$$
For even weights $B(\mu)=\binom{\mu}{2}+2$. For words avoiding $E$,
$$
 \boxed{\rho_R(W)\ge B(\mu)\ \Longrightarrow\
 A_{p,\mu}(W)=D_p(\mu)\ \Longrightarrow\ \rho_R(W)\ge\mu .} \tag{4}
$$
Gathering on $E$ gives $A\ge D$. The second implication follows by adding a single larger disk as in §4. Finiteness follows from the [move-cap argument](replay-gates.md).

**First implication.** Discard disks moving at least $\mu$ times in total. If any remain, suppose that at no time are they all on $E$. We construct a one-disk route that always picks a peg in $R$ currently occupied by some retained disk. This suffices for every observation. In the one-disk test itself the other disks are removed.

As $\rho_R(W)\ge\mu$, every disk visits $E$ at some time. By default follow the smallest disk when it is off $E$. Its $r$ maximal periods on $E$ require at least $2(r-1)$ moves between them, so $r\le\lfloor\mu/2\rfloor$. During each period no other disk can enter or leave $E$. Some disk is outside throughout that period.

* An outside disk visiting $E$ both before and after the period has at most $\mu-3$ moves inside the period.
* If any period has an outside disk with no earlier visit to $E$, choose the **last** such period. Follow that disk from the start of the path through the end of this period. It must visit $E$ later, so this whole prefix costs at most $\mu-2$.
* Among the periods still to be covered, if any has an outside disk with no later visit, choose the **first** such period. Follow that disk from its beginning to the end of the path for at most $\mu-2$ moves.

The remaining periods all admit the first estimate. Moves while following the smallest disk and switches at the ends of its periods charge distinct moves of that disk. Thus
$$
 \rho_R(W)\le(\mu-1)+r(\mu-3)+2\le B(\mu)-1 ,
$$
a contradiction. At an actual tower on $E$, read toward a move of the largest disk. The whole tower must move on that side. This bounds the score by $D_p(\mu)$ even if some requests mention $E$.

**Induction.** Section 2 gives $T_p(n)\ge 2\Gamma_p(n)-p+1$ for positive sizes. A line $\Gamma_p(n)\ge(\mu/2)n-K$ at the preceding weight therefore gives $D_p(\mu)\le2K+p-1$. For six pegs, using the [computer-assisted premise](free-slots.md) giving $K=85$, one obtains $D_6(8)\le175$. The FS construction through the bottom move on 35 disks costs 105, giving $8\cdot35-105=175$.

Thus with one unused peg at weight eight, $\rho\ge30$ gives 175, and $\rho\le7$ gives strictly more. This leaves the general test for $8\le\rho\le29$ open. At weight four (4) requires eight moves for sufficiency, while the extra observation in §3 brings it down to the necessary four.

## Verification

~~~sh
lake build HanoiReplayCenter
lake env lean checks/CheckReplayCenter.lean
python -S checks/verify-replay-center.py
python -S checks/verify-replay-gates.py
~~~

[Lean](../../lean/HanoiReplayCenter.lean) proves (3) and the arithmetic for the all-shared, outside, blocked and rebuilt cases given the indicated tower preparations and cost hypotheses. The geometric extraction of those hypotheses is not formalized.

An independent check of the cut lemma covers 2,081 boards up to symmetry fixing the spare peg, through six disks on three and four pegs and five disks on five and six pegs. Each disk has three possible requirements, namely none, at least one move, or at least two moves or an incident edge. This computes two-arm minima without using the cases in §3.

The [checker](../../checks/verify-replay-center.py) fixes the central board and computes minimum costs for specified disks to traverse an edge incident to $E$ by breadth-first search. On the arm moving the largest central resident of $E$, every resident must move. Thus require an incident edge for all disks on one arm and for just the nonresidents on the other. This yields $Z_3(6),Z_3(7),Z_3(8)=31,61,121$, respectively. No finite search enters the proof of (1).
