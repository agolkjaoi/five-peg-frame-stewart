# Nine increments beyond the cubic boundary for arbitrary peg counts

[日本語](../offset-nine.md) · [One unmarked pair per support](single-gap.md) · [Eighth increment](offset-eight.md) · [Verifier](../../checks/verify-offset-nine.py)

Write $\Gamma_p$ for the minimum cost of moving every disk with free endpoints, $H_p$ for tower distance, and $F_p$ for the minimum Frame–Stewart split cost. Put $E=\binom p2,\ T=\binom p3,\ J=E+T=\binom{p+1}3$.

**Computer-assisted result.** For $p\ge4$ and every integer $t\ge0$,

$$
 \Gamma_p(J+t)\ge2J-E+3t+\min(t,9),\qquad
 H_p(J+t)\ge F_p(J)+12t+4\min(t,9).
$$

Both bounds are equalities for $p\ge5$ and $0\le t\le9$. Tower optimality thus extends through $J+9$ disks. For instance **$\Gamma_8(93)=176$ and $H_8(93)=689$**.

The new ingredients are the [assignment lemma](single-gap.md) independent of the number of vacancies, a six-vacancy enumeration and three final local exclusions. Lean checks unsatisfiability certificates. The full reduction, enumeration and earlier exhaustive searches on up to five pegs are outside Lean.

## 1. Two unmarked pairs and six vacancies

Consider a path of length $L$ moving all $n=J+t$ disks. Write $w_j$ for the number of disks making exactly $j$ moves. Use the definitions in [Section 1 of the previous note](offset-eight.md).

* Assign each disk making one to three moves a pair on which it is the largest user, if possible. Mark the pairs of one-move disks. There are $m=E-w_1$ unmarked pairs.
* Give each remaining disk visiting exactly three pegs its triple. Let $\mathcal H$ be the family of triples vacant **at this stage**, and $h=|\mathcal H|$.
* The remaining $A$ disks each make three moves on four distinct pegs. Call their visited four-sets supports. Write $D=J-w_1-w_2$ and $\delta=D-h\ge0$. When $\delta=0$ every unmarked pair and every nonvacant triple has a two-move owner.

Suppose the proposed bound on $\Gamma_p$ fails. In particular $L<4n-2J-E$. By the [eighth increment](offset-eight.md) we need $h\ge6$, and by the [assignment lemma](single-gap.md) we need $m\ge2$. The identity

$$
 L=2J-E+3t+m+h+\delta+\sum_{j\ge4}(j-3)w_j
$$

gives $m+h+\delta\le8$. Thus $m=2,\ h=6,\ \delta=0$ and no disk moves four or more times. Now $t\ge9$ and $A=t+6\ge15$. Choose any fifteen of the $A$ disks.

## 2. How many supports must contain both unmarked pairs?

Write $P,Q$ for these pairs, $U=P\cup Q$. For each vacancy $C$ use the following upper bounds on the number of charges from supports avoiding at least one of the two pairs.

| Unmarked pairs in $C$ | $c(C)$ | Reason |
|---|---:|---|
| 0 | 1 | Uniqueness at the middle mark |
| 1 | 2 | Two units by the assignment lemma |
| 2 | 0 | Such a support cannot contain $C$ |

Indeed, every support not containing $U$ has at most one unmarked pair. Its assigned triple lies inside that support. A nonvacant triple has already used its entire capacity on a two-move disk. Thus at least

$$
 b=15-\sum_{C\in\mathcal H}c(C)\ \ge\ 15-12=3
$$

of the selected supports contain $U$. Only the total capacity is needed.

## 3. Enumerating fifteen supports

Put $V=\bigcup\mathcal H$. For any four- or five-set $W$, at most $d(W)$ supports lie within $W$, counting multiplicity, where $d(W)$ counts vacancies inside $W$. This follows from the [clearance checks on up to five pegs](offset-six.md).

Use the [previous enumeration](offset-eight.md). Record an internal support by its four-set inside $V$. A support meeting the exterior must consist of a vacancy $C$ and a peg $x_C$ outside $V$. Record it by $C$. Each such outside index occurs at most once. Two occurrences together would use at most five pegs with just one vacancy.

1. If neither pair lies entirely inside $V$, all internal supports are fully marked. At most six can occur by the middle-mark injection, and there are at most six outside indices. If $U$ has two outside pegs, or has four pegs with one outside, at most one support can contain $U$.
2. Otherwise replace all outside pegs provisionally by one symbol to **upper bound** the number of supports containing $U$. Require at least $b$.
3. For two internal pairs, apply the [local exclusions of Section 2 of the previous note](offset-eight.md) on peg sets containing one pair and avoiding the other. With an external pair, use those tests only on internal pegs. Check the absence of any extra vacancy in every application.
4. For external $U$, at least $b$ outside indices must use the same peg $o$. Try every selection of $b$ such indices containing the internal pair. For any two selected indices $C,D$, the five pegs $C\cup D\cup\{o\}$ contain both supports and all internal supports on $C\cup D$. Require their combined count to be at most $d(C\cup D)$.

| Stage | Count |
|---|---:|
| Six-vacancy families up to relabelling | 4,279 |
| Multisets of fifteen indices | 109,559 |
| Multisets with a choice of pairs passing the capacity test | 434,612 |
| After the old exclusions avoiding one pair | 266 |
| After the common outside peg test | 120 internal, 20 external |

The [verifier](../../checks/verify-offset-nine.py) compares every remaining multiset, including multiplicities, with the following two descriptions.

## 4. The final two cases

In both cases relabel $P=\{0,1\}$ and $Q=\{0,2\}$. All six vacancies are of the form $Pi=P\cup\{i\}$, with $i$ called a leaf. An edge $ij$ represents a disk on $Pij$. An outside index $Pi$ gives an edge $i x_i$.

### Peg 2 is a leaf

Partition the other five leaves into parts of sizes three and two. The fifteen records are the five edges joining 2 to the other leaves, all six edges between the two parts, and four outside edges, one at 2 and one at each member of the three-element part.

Take a leaf 3 in the latter part. There are edges $23,2x_2,3x_3$. If $x_2=x_3$ there are three supports on five pegs with only two vacancies. Hence $x_2,x_3$ are distinct. Name them 4 and 5 and apply the first row of the table below.

### Peg 2 is external

The leaves form two parts of size three. There are all nine edges across the parts and all six outside edges. Here $b=3$. Adjacent leaves have distinct external pegs by the same five-peg bound. Thus the at least three leaves using peg 2 form exactly one part. Choose 3 there and 4 in the other part. Name $x_4$ peg 5. We have edges $23,34,45$.

Since $\delta=0$, the pair $P$ has a two-move owner, which traverses $P$ and is its largest user.

* If the owner returns on $P$ or its third peg is 2, use the second or third row below.
* If its third peg lies in the part of 4, choose that peg as 4. Edge $45$ allows the own-leaf exclusion of the [seventh increment](offset-seven.md). If it lies in the part of 3, choose it as 3. Use edges $34,45$ and the adjacent-leaf exclusion there. Both projections omit 2.
* If the third peg is external and different from 2, keep edge $45$ and use the external-owner exclusions of the [sixth increment](offset-six.md), covering both equality with 5 and inequality.

| New check | Vacancies | Required edges | Support of the owner of $P$ |
|---|---|---|---|
| Peg 2 a leaf | $P2,P3$ | $23,24,35$ | No requirement |
| External, return | $P3,P4$ | $23,34,45$ | $P$ |
| External, third peg 2 | $P3,P4$ | $23,34,45$ | $P2$ |

In each row use pegs 0 through 5, keeping marks on all pairs except $P,Q$ and a two-move disk on each nonvacant triple. All three formulas are unsatisfiable, establishing the bound for $\Gamma_p$.

## 5. Tower transfers and verification

The [same-size inequality](free-slots.md) $H_p(n)\ge4\Gamma_p(n)-2p+1$ and $F_p(J)=4(2J-E)-2p+1$ give the tower bound. For $p\ge5$ the next interval has width $\binom{p+1}4\ge9$. The [constructions](../../lean/HanoiEssentialShadows.lean) match the bounds through the ninth increment. Optimality through $J$ is already known. This calculation leaves the general all-size problem open.

After the [checks through the eighth increment](offset-eight.md), run at the repository root.

~~~sh
python -S checks/verify-single-gap.py
python -S checks/verify-offset-nine.py
~~~
