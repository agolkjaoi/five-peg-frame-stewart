# Seven pegs through 126 disks and six increments at every peg count

[Seventh uniform increment](offset-seven.md) · [日本語](../offset-six.md) · [Lean proof](../../lean/HanoiClearPairs.lean) · [Search A](../../checks/clear-pairs.c) · [Search B](../../checks/clear-pairs-alt.c) · [Integer and Boolean checks](../../checks/verify-offset-six.py)

**The Frame–Stewart plan is optimal on seven pegs through 126 disks.** Write $H_p(n)$ for tower distance and $\Gamma_p(n)$ for the shortest path moving every disk at least once with both endpoints free. For $0\le e\le70$,

$$
 \boxed{\Gamma_7(56+e)=91+4e,\qquad H_7(56+e)=351+16e}.
$$

At 126 disks the tower takes **1,471 moves**, and moving every disk takes 371. This is a computer-assisted proof. Two exhaustive searches check a single statement `FiveTest` about five pegs and eleven disks. Lean proves the implication from that statement to both displayed equalities and optimality through 126 disks.

**Uniformly in the peg count**, put $E=\binom p2,\ T=\binom p3,\ J=E+T=\binom{p+1}3$. For $p\ge4$ and every integer $t\ge0$,

$$
 \boxed{\Gamma_p(J+t)\ge2J-E+3t+\min(t,6)}.
$$

For $p\ge5$ equality holds at $0\le t\le6$, and tower optimality extends to $J+6$ disks. For example, on eight pegs $J=84$, and 90 disks take 164 moves with free endpoints and 641 for the tower. The uniform result uses a manuscript argument, the same searches, an integer check of 83 families and five Boolean unsatisfiability certificates. It settles the cases left by the [earlier reduction](offset-five.md) without using the old integer certificates.

## 1. Pairs and the disks left over

Fix a legal path. A disk's support consists of all pegs it visits, including the initial one. For each unordered pair of pegs crossed during the path, identify its largest user. Include disks making four or more moves in this comparison.

Among the disks making one to three moves, give each a pair on which it is the largest user if one exists. Choose just one when there are several. No two disks can receive the same pair. A one-move disk always blocks one endpoint of its pair, so it receives that pair. The same holds for a disk confined to two pegs.

Consider a disk $d$ left without a pair. It moves two or three times and uses three or four pegs. In addition, it has the following **clearance property**.

> For each pair $AB$ traversed by $d$, there is a time at which $d$ and all smaller disks are simultaneously off both $A$ and $B$. The time may depend on the pair.

Indeed, take the time of a larger traversal of $AB$. For example, if $d$ goes $A\to B\to C$, the clearance of $BC$ must come before its first step and the clearance of $AB$ after its last.

**Deleting disks preserves clearance.** At the corresponding prefix of the retained moves, the remaining disks are in their original positions. The larger disk that supplied the time may itself be deleted. See [`witness`](../../lean/HanoiShortSupport.lean) and [`project` and `local_five`](../../lean/HanoiClearPairs.lean).

## 2. The five-peg test

`FiveTest` says there is no legal path on five pegs and eleven disks where each disk moves two or three times and has the clearance property. Both endpoints are free.

Take any five pegs. If at least eleven disks left without a pair have support inside them, retain eleven and renumber in size order. This would contradict `FiveTest`. The same reasoning gives the following bounds on smaller sets.

| Pegs $q$ | Upper bound $\binom q3$ | Excluded size | Expansions A | Expansions B |
|---:|---:|---:|---:|---:|
|2|0|1|1|1|
|3|1|2|4|4|
|4|4|5|408|429|
|5|10|11|1,910,640|2,127,728|

### Exhaustive search

Insert disks in increasing order of size. During each interval between the moves already placed, record the set of pegs free of these disks. Start with one interval containing all pegs. Choose two or three moves for the next disk. Enumerate the starting peg, destinations, and nondecreasing interval indices of its moves. Multiple moves in the same interval are allowed. Each move needs distinct endpoints in the corresponding set. A stationary disk can sit under smaller ones.

Split the intervals at these moves and remove the disk's current peg from each resulting set. For instance, placing $0\to1\to2$ in the initial interval on five pegs gives

$$
 \{1,2,3,4\},\quad\{0,2,3,4\},\quad\{0,1,3,4\}.
$$

The pair $01$ is available in the last interval and $12$ in the first.

**Every traversed pair must still be available in some interval.** Reject the placement if any pair fails this test. Future disks are larger and cannot affect this test for the current disk. An actual path induces such a branch. Conversely, reinsert the chosen moves into the specified intervals. All moves are legal since the smaller disks clear both endpoints, and all the required clearance times exist.

* Delete intervals with fewer than two pegs, since they permit neither moves nor clearances. For adjacent nested sets, put all moves and clearance times in their original order into the larger set. Conversely, leave the extra interval empty.
* Relabelling pegs and reversing time preserve feasibility. Cache excluded states only. An exclusion remains valid with more disks by deletion. Compare the length and the complete sequence of sets on hash hits.
* There are at most $1+3\cdot11=34$ intervals. A normalizes the sequence incrementally and stores the available pairs as a bit mask. B enumerates move times first, rebuilds intervals backwards, and tests each pair directly on the uncompressed intervals.

Neither program prunes using an assumed capacity bound. The programs and the proof that their searches are exhaustive are outside Lean.

## 3. Why the count reaches seven pegs

There are 21 ways to choose five of seven pegs. The sum of the local upper bounds is $21\cdot10=210$. Among the disks left without a pair, let $b_2,b_3$ count the two- and three-move disks respectively.

* A two-move disk visits three pegs. Choosing two more out of the remaining four counts it six times.
* A three-move disk visits at most four pegs, so it is counted at least three times.

Hence $6b_2+3b_3\le210$, giving $2b_2+b_3\le70$. Lean omits one peg at a time, counting each choice twice.

Relative to four moves per disk, a disk given a pair saves at most three moves, and there are only 21 pairs. The remaining savings are at most $2b_2+b_3$. Thus the length $L$ on $n$ disks satisfies

$$
 4n-L\le3\cdot21+70=133.
$$

For $56+e$ disks this gives $L\ge91+4e$. For $0\le e\le70$ the construction [`offset_upper`](../../lean/HanoiEssentialShadows.lean) attains the bound. The [same-size inequality](free-slots.md) $H_7(n)\ge4\Gamma_7(n)-13$ gives $351+16e$ for the tower, matching FS. Use [`optimal_through_cubic`](../../lean/HanoiEvacuationCredits.lean) through 56 disks.

On $p\ge5$ pegs the ratio between the two multiplicities is $\binom{p-3}2/(p-4)=(p-3)/2$. On seven pegs this is exactly two. On eight it becomes $5/2$, leaving the coefficient of three-move disks too small after normalization.

## 4. Counting vacant triples at arbitrary peg counts

Of the disks left without a pair, give each visiting exactly three pegs the triple of those pegs. The three-peg bound in Section 2 makes the labels distinct. **This includes three-move disks on three pegs.** Let $h$ count the vacant triples. Let $A$ count disks left without a pair that visit four pegs.

For any four- or five-set $W$, write $d(W)$ for the number of vacant triples it contains. The supports $S_i$ of the $A$ disks satisfy

$$
 \#\{i:S_i\subseteq W\}\le d(W). \tag{1}
$$

Indeed, the disks given triples already contribute $\binom{|W|}3-d(W)$ to the local cap in Section 2. In particular every $S_i$ contains a vacant triple.

### Consequences of a short path

Let $w_j$ count disks moving exactly $j$ times and let $m=E-w_1$ be the number of pairs with no one-move disk. Suppose a path on $n=J+t$ disks violates the proposed bound,

$$
 L<2J-E+3t+\min(t,6).
$$

Since $w_1+w_2\le E+T-h=J-h$, counting from three moves per disk gives

$$
 L\ge3n-w_1-(w_1+w_2)\ge2J-E+3t+m+h.
$$

Thus $m+h\le5$. If $m=0$, the [fully marked triple injection](middle-triple.md) gives $w_1+w_2+w_3\le J$, ruling out $4n-L>E+2J$. Hence $m\ge1,\ h\le4$.

Now count savings from four moves per disk. Beyond the $E-m$ one-move disks, at most $m$ disks receive a pair and each saves at most two moves. Each of the $T-h$ disks given a triple also saves at most two moves. The $A$ remaining disks save one each. Therefore

$$
 \begin{aligned}
 3E+2T &<4n-L\\
 &\le3(E-m)+2m+2(T-h)+A,\\
 A&\ge2h+m+1\ge2h+2.
 \end{aligned}
$$

Here $3E+2T=E+2J$. Equality at $A=2h+m+1$ requires all $m$ missing pairs to have two-move owners and every disk given a triple to move exactly twice. Losing even one of the counted savings would eliminate the strict inequality.

### Enumerating up to four vacant triples

Let $V$ be the union of the vacant triples, so $|V|\le12$. A support $S_i$ extending outside $V$ consists of a vacant triple $C$ and a peg $x\notin V$. For each $C$ there is at most one such disk. Two together would occupy at most five pegs containing just that one vacant triple, contrary to (1).

Use the following nonnegative integer variables.

* $X_S$ counts disks among the $A$ with support exactly the internal four-set $S\subseteq V$. Only $d(S)>0$ is relevant.
* $Y_C$ counts disks with support consisting of the vacant triple $C$ and an outside peg.

By (1), $Y_C\le1$ and $X_S\le d(S)$. If $C\subset S$, we have $X_S+Y_C\le d(S)$ by adding the actual outside peg, which creates no further vacancy. For a five-set $W\subseteq V$, impose $\sum_{S\subset W}X_S\le d(W)$.

The [integer check](../../checks/verify-offset-six.py) uses the [earlier enumeration](offset-five.md) to add one vacant triple at a time up to peg relabelling. It chooses $2h+2$ variable indices in nondecreasing order. Each choice decreases the remaining capacity of each applicable inequality by one. This visits each feasible multiset of the required size once.

| $h$ | Families | Required count | Feasible multisets |
|---:|---:|---:|---:|
|0|1|2|0|
|1|1|4|0|
|2|3|6|0|
|3|12|8|0|
|4|66|10|1|

The only possibility uses a pair $P=\{0,1\}$ and four other pegs $a,b,c,d$. Write $i,j$ for members of this last set.

* The four vacant triples are $P\cup\{i\}$.
* Each of the six choices of distinct $i,j$ gives one disk on $P\cup\{i,j\}$.
* For each $i$ there is one disk on $P\cup\{i,x_i\}$ with $x_i$ outside $V$. The $x_i$ need not be distinct.

An eleventh disk would produce a second multiset of size ten. The first ten indices are all distinct, so replace one different from the eleventh. Consequently $A=10$ and $A\ge2h+m+1$ forces $m=1$. The equality conditions apply.

## 5. Excluding the last profile

Let $Q$ be the pair without a one-move disk. **We must have $Q=P$.** Supports not containing $Q$ admit the [fully marked triple injection](middle-triple.md). Include the disks already given fully marked triples in that injection. Their only possible images are their original triples. Thus the number of the ten disks avoiding $Q$ is at most the number of vacant triples avoiding $Q$.

If $Q$ extends outside $V$, the six internal disks already exceed the four vacancies. If $Q$ consists of two of $a,b,c,d$, five internal disks avoid it. If $Q$ joins a peg of $P$ to, say, $a$, three internal and three outside disks avoid $a$, leaving only three available vacancies. This proves the claim.

The owner of $P$ moves twice. Its support determines the following five tests. Project to the indicated pegs and keep only disks known to exist. Write $Pij$ for $P\cup\{i,j\}$.

| Owner support | Retained pegs | Required four-peg supports |
|---|---|---|
| $P$ plus $a$ | $P,a,b,c$ | $Pab,Pac,Pbc$ |
| $P$ plus an outside $y=x_a$ | $P,a,x_a$ | $Pa x_a$ |
| $P$ plus an outside $y\ne x_a$ | $P,a,x_a,y$ | $Pa x_a$ |
| $P$ alone, $x_a=x_b$ | $P,a,b,x_a$ | $Pab,Pa x_a,Pb x_b$ |
| $P$ alone, $x_a\ne x_b$ | $P,a,b,x_a,x_b$ | $Pab,Pa x_a,Pb x_b$ |

In each row keep a one-move disk for every pair other than $P$ and a two-move disk visiting each nonvacant triple in the projection. Rows two and three even allow deletion of the one-move disks on $0a,1a$. The owner of $P$ traverses that pair and is larger than its other users.

The [verifier](../../checks/verify-offset-six.py) allows the itineraries, size order and event order to vary. The [Boolean encoding](../../checks/essential-profiles.py) requires smaller disks to clear both endpoints at each move and imposes the pair ownership constraints. Both directions are available on each one-move pair. An actual path gives a satisfying assignment. [Lean's LRAT checker](../../checks/CheckEssentialLRAT.lean) verifies CaDiCaL's unsatisfiability proofs in all five cases.

In particular, **at most four vacant triples imply $L\ge4n-2J-E$ at any disk count**. This contradicts the assumption in Section 4 and proves the uniform lower bound.

## 6. Tower transfers and open cases

The same-size inequality and $F_p(J)=4(2J-E)-2p+1$ give

$$
 H_p(J+t)\ge F_p(J)+12t+4\min(t,6).
$$

For $p\ge5$ the slope-sixteen interval has width $\binom{p+1}4\ge6$, so the FS upper bound agrees for $0\le t\le6$. The construction `offset_upper` supplies the matching upper bound for $\Gamma_p$. Tower optimality on three and four pegs is already known at all sizes.

The [seventh uniform increment](offset-seven.md) follows by handling five vacant triples. On seven pegs the next slope starts at 127 disks. The general conjecture for arbitrary peg and disk counts remains open.

## Reproduction

Run from the repository root. The Python script uses the standard library and calls CaDiCaL from the Lean distribution and Lean's LRAT checker. The Lean theorem `seven_through_126` takes `FiveTest` as a hypothesis. No search result is added as an axiom.

~~~sh
lake build
lake env lean checks/CheckClearPairs.lean
lake env lean --run checks/ReplayFiveKernel.lean general
leanc -O3 -o clear-pairs.exe checks/clear-pairs.c
./clear-pairs.exe
leanc -O3 -o clear-pairs-alt.exe checks/clear-pairs-alt.c
./clear-pairs-alt.exe
python -S checks/verify-offset-six.py
~~~
