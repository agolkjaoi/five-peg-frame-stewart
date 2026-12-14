# The first five essential-path increments beyond the cubic boundary

[New proof through six increments](offset-six.md) · [日本語](../offset-five.md) · [Integer verifier](../../checks/verify-offset-five.py) · [Local exclusions](../../checks/verify-offset-local.py) · [Lean counting argument](../../lean/HanoiShortSupport.lean)

Let $\Gamma_p(n)$ be the least length of a legal path moving every disk at least once, with both endpoints free. For $p\ge4$ put

$$
 E=\binom p2,\qquad J=\binom p2+\binom p3=\binom{p+1}3.
$$

**Each of the first five disks beyond $J$ increases the minimum by exactly four moves.** For every integer $t\ge0$ we have

$$
 \boxed{\Gamma_p(J+t)\ge 2J-E+3t+\min(t,5)}
$$

with equality for $0\le t\le5$.

| Pegs $p$ | $J$ | $\Gamma_p(J)$ | $\Gamma_p(J+4)$ | $\Gamma_p(J+5)$ | Tower distance $H_p(J+5)$ |
|---:|---:|---:|---:|---:|---:|
| 4 | 10 | 14 | 30 | 34 | 129 |
| 5 | 20 | 30 | 46 | 50 | 191 |
| 6 | 35 | 55 | 71 | 75 | 289 |
| 7 | 56 | 91 | 107 | 111 | 431 |

The computer-assisted proof combines general lemmas in Lean, an exhaustive C search, 16 Boolean unsatisfiability certificates and integer certificates for 283 cases. Sections 6 and 7 use further certificates to reduce the search for a sixth-increment violation to 7–14 pegs. The reduction from paths to these finite problems is the mathematical argument below. It does not require the [earlier proof of the first three increments](general-peg-short-trips.md).

## 1. What must a shorter path contain?

Fix a path of length $L$ moving all $J+t$ disks. Let $w_j$ count disks moving exactly $j$ times. A disk's **support** is the set of pegs it visits, including its starting peg.

First give the one- and two-move disks distinct pair or triple labels.

* For each traversed pair, identify the largest disk ever to cross it. Compare all disks regardless of move count. If a disk being labelled is largest on any pair it traverses, give it one such pair. A one-move disk always blocks one endpoint of its pair, so it receives that pair. Call a two-move disk given a pair its **pair owner**.
* The remaining disks follow $A\to B\to C$ on three distinct pegs. Give each its triple $ABC$. A larger traversal of $BC$ must precede its first step and a larger traversal of $AB$ must follow its second. At these four successive events a smaller disk confined to that triple must be at $A,C,A,C$, requiring at least three moves. Thus the triple labels are distinct. [Details](general-peg-short-trips.md) · [Lean](../../lean/HanoiShortTrips.lean)

A pair without a one-move disk is called missing, even if a two-move disk owns it. Distinguish three counts.

| Symbol | What it counts |
|---|---|
| $m=E-w_1$ | Missing pairs |
| $h$ | Vacant triples |
| $u$ | Missing pairs with no two-move owner |

The **defects** are the missing pairs and vacant triples. There are $r=m+h$ of them, with $u$ already included. We have $w_1+w_2=J-h-u$. The one-move disks and the disks given triple labels together account for exactly $J-r$ disks.

We count two further kinds of disks, the **two-move pair owners and all three-move disks**. Call these candidates. Their number is $m-u+w_3$.

Suppose the proposed lower bound fails. Starting with three moves per disk gives

$$
 L=2J-E+3t+m+h+u+\sum_{j\ge4}(j-3)w_j.
$$

Hence $m+h+u\le\min(t,5)-1\le4$. Counting from four moves per disk gives

$$
 4(J+t)-L\le w_1+(w_1+w_2)+(w_1+w_2+w_3).
$$

Substituting $L<2J-E+4t$ gives $w_3\ge m+2(h+u)+1$, so

$$
 \boxed{m-u+w_3\ge 2r+u+1}.
$$

This calculation is [`offset_obstruction`](../../lean/HanoiShortSupport.lean) at $k=5$. If $m=0$, [the fully marked case](middle-triple.md) gives $w_1+w_2+w_3\le J$, already a contradiction.

Thus $1\le m\le r\le4$. Keep **exactly $K=2r+1$ candidates**, including all $m-u$ pair owners. In particular when $r=4$ we have $u=0$, so every missing pair has a two-move owner. We must rule out nine candidates in the presence of just four defects.

## 2. Projections to at most five pegs

For $2\le |W|\le5$ let $d(W)$ count the defects contained in $W$. The supports $S_i$ of the retained candidates satisfy

$$
 \#\{i:S_i\subseteq W\}\le d(W). \tag{1}
$$

In fact, these pegs already carry $\binom{|W|}2+\binom{|W|}3-d(W)$ one-move disks and triple owners. Delete every disk except these and the candidates supported inside $W$. Legality and the move counts of the remaining disks are preserved. The maximum number of disks each moving one to three times on two through five pegs is respectively $1,4,10,20$, by the [exhaustive search](free-slots.md). This proves (1).

Since $2\le |S_i|\le4$, each support contains at least one defect. Only a three-move disk can use four pegs. We also use the following 16 small exclusions.

### Exact local tests

Write $P=01,\ Q=02,\ R=12,\ C=012,\ F=0123,\ G=0124$, where for instance $01$ denotes the unordered pair $\{0,1\}$. In each row require a one-move disk on each pair except the missing ones and a two-move triple owner on each triple except the vacant ones. The last two columns specify additional disks whose simultaneous presence is impossible. An arbitrary support stays within the indicated board. The last column gives a pair followed by the exact support of its two-move owner.

| Test | Pegs | Missing pairs | Vacant triples | Three-move supports | Pair owner |
|---:|---:|---|---|---|---|
|1|4|$P$|none|$F$|none|
|2|4|$P,23$|none|$F$|none|
|3|4|$P,Q,R$|$C$|$F,F$|none|
|4|5|$P,Q,R$|$C$|$F,G$|none|
|5–7|4|three edges forming a triangle, star or path|none|$F,F$|none|
|8|4|$P,Q$|none|$F$, arbitrary|none|
|9|4|$P,Q$|none|$F$|$P/$ arbitrary|
|10|5|$P,Q$|none|$F,014$|none|
|11|5|$P,Q$|none|$F$|$P/014$|
|12|4|$P,Q,R$|$C$|$F$|$P/013$|
|13|5|$P,Q,R$|$C$|$F$|$P/014$|
|14|4|$P,Q$|$013$|$F,F,F$|none|
|15–16|5|$P,Q$|$013$|$F,F$|$P/014$ or $Q/024$|

Only the listed disks are required. If the actual defects are a subset of the indicated defects, delete surplus one-move disks and triple owners to apply the row. Whenever a pair owner is specified, the retained disk must actually own the indicated pair.

The [formula generator](../../checks/essential-profiles.py) uses separate strict total orders for sizes and times. Choose a route for each disk, including its first peg, and put its moves in route order. At each move no smaller disk can occupy either endpoint. Any other disk crossing an owned pair must be smaller than its owner. This includes pairs marked by a one-move disk. Every actual path supplies an assignment. The local tests allow both directions on every single and disable the additional triangle ordering and intact-board filters. The [driver](../../checks/verify-offset-local.py) gives the generated formula and CaDiCaL's LRAT proof to [Lean's checker](../../checks/CheckEssentialLRAT.lean).

## 3. Variables independent of the peg count

Write $V$ for the union of all defects, so $|V|\le3r\le12$. Let $c(S)$ be the union of the defects contained in $S$.

For a candidate support $S$ we have $|S\setminus c(S)|\le1$. Indeed, since $S$ contains a defect, two extra pegs would require a four-set with a single pair as its only defect. Test 1 excludes this. Test 2 excludes a four-set whose only defects are two disjoint pairs.

Group the candidates by $W=S\cap V$ and $z=|S\setminus V|\in\{0,1\}$. Let $X(W,z)$ be the nonnegative integer count of that class. Here $W$ contains a defect, $2\le|W|+z\le4$ and $|W\setminus c(W)|+z\le1$. Index the classes by $i$ and write $W_i,z_i,X_i$. The variables sum to $K$.

### 3.1. One peg outside the defect union

**If $z_i=1$ then $X_i\le1$.** For $|W_i|=2$, two candidates together would use at most four pegs with only that pair as a defect, contradicting (1). For $|W_i|=3$ use the following observation.

Suppose a four-peg support consists of a triple $C$ and a peg $x$, with every defect on those four pegs contained in $C$. Test 3 allows at most one disk with this support. If supports $C\cup\{x\}$ and $C\cup\{y\}$ together still have every defect inside $C$, test 4 forbids their coexistence. This also works for $x,y$ inside $V$. The verifier bounds each such pair of variables, and bounds the whole group by one whenever all distinct pairs in the group are incompatible.

For $U\subseteq V$ of size two to five, consider classes with $W_i\subseteq U$. Sum all the internal variables ($z_i=0$) and any at most $5-|U|$ outside variables ($z_i=1$). This sum is at most $d(U)$ by (1). Adding the actual outside pegs keeps the size at most five and adds no defects. By nonnegativity it suffices to enumerate maximal selections.

For example, if $r=m=1$, the set $V$ consists of just one missing pair. Its internal and outside variables together total at most one, far short of the required three.

### 3.2. Two missing pairs sharing a peg

Let the only defects in $C$ be two missing pairs $P,Q$, so the triple itself is filled. Consider a class $i$ using all four pegs $C\cup\{x\}$ with no other defects there. Then

$$
 2X_i+\sum_{j\ne i,\ W_j\subseteq C} X_j\le2. \tag{2}
$$

* If $X_i=1$, tests 8 and 9 forbid any other candidate on the same four pegs. A different outside peg $y$ together with all of $C$ is excluded by test 4. The pair $P$ or $Q$ together with $y$ is excluded by tests 10 and 11, interchanging the pairs if necessary.
* If $X_i=0$ and the sum contains a candidate using $C$ plus one outside peg, apply the preceding argument to that candidate. Otherwise only two classes in the sum can use an outside peg, one for each of $P,Q$. Each contributes at most one disk. Together with $C$ the supports use at most five pegs, so (1) applies.

### 3.3. Fully marked supports and four-peg supports

* A candidate with no missing pair in its support must move three times. The [middle-time injection](middle-triple.md) gives it a triple in its support with all three pairs marked. Include in this injection the two-move triple owners whose triples are fully marked. Their only possible images are their own triples. Thus the candidates must receive distinct vacant triples. For any subfamily $\mathcal A$ of fully marked vacant triples, the variables whose defects are all in $\mathcal A$ therefore sum to at most $|\mathcal A|$.
* On four pegs inside $V$ with every triple filled and at most three missing pairs, the variable using all four is at most one. Delete one-move disks if necessary to leave exactly three missing pairs. A three-edge simple graph on four vertices is a triangle with an isolated vertex, a star or a path. Apply tests 5–7.

### 3.4. Pair owners when there are four defects

Only for $r=4$, every missing pair has a two-move owner. For each subfamily $\mathcal P$ of missing pairs at least $|\mathcal P|$ candidates use at most three pegs and contain some pair in $\mathcal P$, since the owners are distinct. The verifier bounds the sum over the complement by $K-|\mathcal P|$.

For a missing pair $P$, let $I_P$ count candidates supported on two or three pegs inside $V$ and containing $P$.

1. If $W_i$ is a triple containing $P$ and $z_i=1$, then $X_i\le I_P$. When $X_i=1$, tests 12 and 13 forbid the owner of $P$ from using an outside peg, whether the same or a different peg.
2. Suppose four pegs $0123$ inside $V$ have exactly the defects $P=01,Q=02,013$. Test 14 bounds the variable $X_i$ using all four by two. If it equals two, tests 15 and 16 prevent either pair owner from using a peg outside $V$. Hence $X_i\le1+I_P$ and $X_i\le1+I_Q$. Apply this after every relabelling.

Writing the complement as $K-I_P$ allows all coefficients to be nonnegative.

## 4. Checking the integer inequalities

Add missing pairs, then vacant triples, one defect at a time. At each step enumerate every choice of already used vertices of the next defect. Newly introduced vertices are interchangeable. For a matrix with defects as rows and pegs as columns, permute rows of equal size, sort the columns and retain the lexicographically least representation. This identifies exactly the families differing only in peg names.

| $r$ | $m=1$ | $m=2$ | $m=3$ | $m=4$ | Total |
|---:|---:|---:|---:|---:|---:|
|1|1| | | |1|
|2|3|2| | |5|
|3|16|11|5| |32|
|4|104|90|40|11|245|

The [verifier](../../checks/verify-offset-five.py) reconstructs all 283 cases and their inequalities. It checks every branch in the [certificate](../../checks/offset-five.json) using integer arithmetic alone. To exclude a sum of at least $K$ in this system it uses two operations.

* Take a nonnegative integer combination of rows. If every coefficient is at least $a>0$ and the right side is below $aK$, this is a contradiction. A negative right side in any row also suffices.
* Split into $X_i<b$ and $X_i\ge b$, checking both. In the first branch add $X_i\le b-1$. In the second write $X_i=b+Y_i$ and reduce the target sum by $b$.

There are 150 splits, 421 leaves certified by weighted sums and 12 leaves with a negative right side. This contradicts the assumption in Section 1 and proves the lower bound for every $t\ge0$.

## 5. Equality and tower transfers

[`offset_upper`](../../lean/HanoiEssentialShadows.lean) constructs a path costing at most $2J-E+4t$ moves for $0\le t\le\binom{p+1}4$. This width is at least five for $p\ge4$, proving equality through the fifth increment.

The [same-size bound](free-slots.md) $H_p(n)\ge4\Gamma_p(n)-2p+1$ and the identity $F_p(J)=4(2J-E)-2p+1$ give

$$
 H_p(J+t)\ge F_p(J)+12t+4\min(t,5).
$$

For $t\le5$ the Frame–Stewart construction attains equality. A [separate tower proof](general-peg-fifth-disk.md) already gives this range. The extension here concerns $\Gamma_p$ uniformly in the peg count. At $t=6$ the reduction can produce five defects, a case treated separately in Section 7.

## 6. At most four defects suffice at every disk count

For any path with $r\le4$ under this labelling, with no restriction on $n$,

$$
 m-u+w_3\le 2r+u,\qquad L\ge4n-2J-E.
$$

The four-move accounting in Section 1 gives the second conclusion from the first. If $m=0$, use the injection on fully marked triples. If $r\le3$ or $r=4,\ u=0$, a violation of the count would allow the same selection of $2r+1$ candidates as in Sections 1–4.

It remains to treat $r=4,\ u\ge1$. A violation needs at least ten candidates. Choose ten and rerun all 245 cases without the conditions of Section 3.4. We add just one restriction for one family.

If the four defects are four pairs with a common central peg, at most ten candidates can have support of size four. There are four internal possibilities, each comprising the centre and three other pegs. Each contributes at most one. There are six outside possibilities, each using the centre and two other internal pegs, again contributing at most one each. If all candidates had support of size four, there would be no pair owner, giving $u=4$ and requiring at least thirteen candidates. Thus we can include a candidate of support size at most three among the ten.

With this extension the checker verifies 528 cases with 152 splits, 668 weighted leaves and 12 leaves with a negative right side.

## 7. A violation at offset six would also occur on 7 to 14 pegs

Suppose $t=6$ and $L<2J-E+24$. Section 1 gives $r+u+\sum_{j\ge4}(j-3)w_j\le5$ and Section 6 gives $r\ge5$. Hence

$$
 r=5,\qquad u=0,\qquad w_j=0\ (j\ge4),\qquad
 w_3=6+h,\qquad m+w_3=11.
$$

Keep all eleven candidates, including every pair owner. Restrict to the union of $V$ and their supports, and call its size $q$. Keep the one-move disks and triple owners for every label on the retained pegs that is not a defect. Exactly the five original defects remain. With $J_q=\binom{q+1}3$, this leaves $J_q-5+11=J_q+6$ disks and $2J_q-\binom q2+23$ moves. The projected path still violates the line.

**Bounding $q$ by 14.** At $m=1,2,3,4,5$ there are respectively 897, 852, 458, 138 and 26 families of five defects, a total of 2,371. An outside peg can occur only in a class with $z_i=1$. Its two-peg internal part must be a missing pair. A three-peg internal part must be a vacant triple or a triple containing at least two missing pairs. This follows from $c(W_i)=W_i$.

Enumerate the subset of missing pairs used as the internal part of an occupied outside class. If a filled triple has exactly two missing pairs and either belongs to the chosen subset, (2) excludes that triple as an outside class. Count the remaining possible outside classes, including the chosen pairs, and take the maximum over subsets. Adding at most eleven such classes to $|V|$ bounds $q$ even if some outside pegs coincide. This already gives at most fourteen pegs in 2,177 families.

For the remaining 194 families use the conditions of Section 3, including Section 3.4 since $u=0$. If $q\ge15$, at least $15-|V|$ candidates use outside pegs, so

$$
 \sum_{i:z_i=0}X_i\le11+|V|-15.
$$

The [additional certificates](../../checks/offset-six-reduction.json) exclude this system in every case. Thus $q\le14$. The capacity in Section 2 excludes at most five pegs, and the [six-peg lower bound](free-slots.md) excludes six. The [subsequent clearance argument](offset-six.md) excludes all **eight peg counts from 7 to 14**.

## Reproduction

Run from the repository root. The [five-peg search notes](free-slots.md) include a second C implementation and additional checks. The last command uses only the Python standard library. Regenerating the integer certificates with `--generate` also requires NumPy and SciPy.

~~~sh
lake build
lake env lean checks/CheckMiddleTriple.lean
lake env lean --run checks/ReplayFiveKernel.lean general
leanc -O3 -o checks/recheck-offset-cap.exe checks/free-slots.c
./checks/recheck-offset-cap.exe
python checks/verify-free-slots.py
python checks/verify-offset-local.py
python -S checks/verify-offset-five.py --six
~~~
