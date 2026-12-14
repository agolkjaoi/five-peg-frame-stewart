# Seven increments beyond the cubic boundary at arbitrary peg counts

[日本語](../offset-seven.md) · [Eighth increment](offset-eight.md) · [Clearance and the first six increments](offset-six.md) · [Enumeration and local checks](../../checks/verify-offset-seven.py)

Write $E=\binom p2,\ T=\binom p3,\ J=E+T=\binom{p+1}3$. Let $\Gamma_p$ be the shortest length for moving every disk at least once with free endpoints, $H_p$ the tower distance and $F_p$ the minimum Frame–Stewart cost.

**Computer-assisted result.** For $p\ge4$ and all integers $t\ge0$,

$$
 \Gamma_p(J+t)\ge 2J-E+3t+\min(t,7),\qquad
 H_p(J+t)\ge F_p(J)+12t+4\min(t,7).
$$

For $p\ge5$ both bounds are equalities for $0\le t\le7$, giving tower optimality through $J+7$ disks. In particular **$\Gamma_8(91)=168$ and $H_8(91)=657$**. On seven pegs the [separate result through 126 disks](offset-six.md) is stronger.

We use the [previous proof](offset-six.md) for up to four vacant triples, including its searches on at most five pegs. The new steps use the manuscript argument below, integer enumeration and local unsatisfiability certificates. Formalization of the full result in Lean remains open.

## 1. Twelve disks when five triples are vacant

Consider a path of length $L$ moving all $n=J+t$ disks. Let $w_j$ count disks moving exactly $j$ times and put $m=E-w_1$.

1. Give each disk moving one to three times a pair on which it is the largest user if such a pair exists. Include all disks in the comparison.
2. Among the remaining disks give each visiting exactly three pegs its triple. Write $h$ for the number of vacant triples. The remaining $A$ disks use four distinct pegs each and move three times.

Suppose the proposed lower bound on $\Gamma_p$ fails. In particular $4n-L>2J+E$. Sections 4 and 5 of the previous proof imply $m\ge1,\ h\ge5$. Let $D=J-w_1-w_2$. All disks moving once or twice receive a pair or a triple, so $D\ge h$. Also,

$$
 L=2J-E+3t+m+D+\sum_{j\ge4}(j-3)w_j<2J-E+3t+\min(t,7).
$$

Thus $m=1,\ D=h=5,\ t\ge7$ and no disk moves four or more times. Let $P$ be the unique pair with no one-move disk. Since $w_1+w_2=E+T-h$, **$P$ has a two-move owner and every nonvacant triple also has a two-move owner**. We have $A=t+5\ge12$. Keep just twelve of these disks, retaining all one- and two-move disks and their labels.

## 2. From 445 families to five

Let $\mathcal H$ be the family of vacant triples, $V$ its union and $d(W)$ the number of vacancies contained in $W$. By (1) of the previous proof, at most $d(W)$ of the twelve disks have their supports inside a four- or five-set $W$. Encode the twelve supports as a multiset of indices.

* For an internal four-set $S\subseteq V$ with $d(S)>0$, use the index $S$. Write $X_S$ for its multiplicity.
* For a support consisting of $C\in\mathcal H$ and a peg outside $V$, use the index $C$. Its multiplicity $Y_C$ is at most one, since two such supports together use at most five pegs and contain just one vacant triple.

For all 445 families of five vacant triples up to peg relabelling, the [verifier](../../checks/verify-offset-seven.py) enumerates all multisets of twelve indices satisfying

$$
 X_S\le d(S),\qquad Y_C\le1,\qquad
 X_S+Y_C\le d(S)\ (C\subset S),\qquad
 \sum_{S\subset W}X_S\le d(W)\ (|W|=5,\ W\subseteq V).
$$

It groups four-sets containing only one vacancy by that vacancy $C$. Two of them, $C\cup\{x\}$ and $C\cup\{y\}$, can occur together only if their union contains another vacancy. This test and the above inequalities prune the enumeration. With `--direct` the verifier compares the complete multiset lists for every family to the earlier enumeration by nondecreasing indices.

Only six families admit such a multiset, with 575 multisets in total. Now use the [fully marked triple injection](middle-triple.md). Every support not containing $P$ must be assigned a distinct vacant triple in that support that also avoids $P$. Indeed, all the nonvacant fully marked triples are already occupied by their two-move owners in the same injection.

If $P$ extends outside $V$, the internal supports all use the injection and number at most five. The outside classes also contribute at most five. Therefore enumerate only pairs $P\subseteq V$. For an outside class, the index $C$ alone determines whether the support contains $P$ and which vacancies it can use.

The following five cases admit such an assignment, with a total of 559 multisets. For example $045$ denotes the triple of pegs $0,4,5$. Counts use the fixed peg names of the verifier.

| Vacant triples | $P$ | Remaining multisets |
|---|---|---:|
| $045,145,235,245,345$ | $45$ | 1 |
| $046,156,256,356,456$ | $56$ | 13 |
| $056,156,256,356,456$ | $56$ | 455 |
| $015,267,367,467,567$ | $67$ | 4 |
| $017,267,367,467,567$ | $67$ | 86 |

## 3. Where can the pair owner go?

Abbreviate $Pi=P\cup\{i\},\ Pij=P\cup\{i,j\}$, always taking $i,j$ outside $P$. Let

$$
 I=\{i:Pi\in\mathcal H\},\qquad B=\{i\in I:Y_{Pi}=1\}.
$$

For $i\in B$ there is a disk supported on $Pi x_i$ with $x_i$ outside $V$. The set $B$ is nonempty in all 559 cases. In what follows, a set has **no extra vacancy** when every vacancy in it contains $P$.

For each of the 559 multisets, [`cover`](../../checks/verify-offset-seven.py) checks every possible support for the two-move owner of $P$. It finds the following exclusions.

1. **The owner returns on $P$.** Choose $i,j\in B$ with $X_{Pij}>0$ and no extra vacancy in $Pij$. Keep disks on $Pij,Pi x_i,Pj x_j$. According as $x_i=x_j$ or not, apply the five- or six-peg return test of the previous proof.
2. **The third peg $z$ is outside $V$.** Choose $i\in B$. Apply the previous external-owner tests, allowing both $z=x_i$ and $z\ne x_i$.
3. **$z\in V\setminus P$ and $z\notin I$.** Choose $i\in B$ with no extra vacancy in $Piz$. Since $Pz$ is filled, the only vacant triple on $P,i,z,x_i$ is $Pi$. This is again the external-owner test with distinct extra pegs.
4. **$z\in B$.** A disk is supported on $Pz x_z$, whose only vacancy is $Pz$. Apply the first new test below.
5. **$z\in I\setminus B$.** Choose $i\in B$ with $X_{Piz}>0$ and no extra vacancy in $Piz$. Apply the second new test.

| New test | Pegs | Vacant triples | Pair owner support | Three-move supports |
|---|---:|---|---|---|
| 1 | 4 | $Pz$ | $Pz$ | $Pz x_z$ |
| 2 | 5 | $Pz,Pi$ | $Pz$ | $Pzi,Pi x_i$ |

As before, require a one-move disk for each pair except $P$ and a two-move disk for each nonvacant triple. The owner of $P$ traverses it and is its largest user. [Lean's LRAT checker](../../checks/CheckEssentialLRAT.lean) verifies the unsatisfiability certificates for both [generated formulas](../../checks/essential-profiles.py). This exhausts the possibilities.

## 4. Conclusion and verification

The [same-size inequality](free-slots.md) gives the tower lower bound from the one for $\Gamma_p$. For $p\ge5$ the interval has width $\binom{p+1}4\ge7$, so the [constructive upper bounds](../../lean/HanoiEssentialShadows.lean) agree up to the seventh increment. The eighth increment allows $(m,h)=(1,6),(2,5)$ as well as $(1,5)$ with weaker constraints on the owners.

After the [previous checks](offset-six.md), run the following from the repository root. Omitting `--direct` skips only the cross-check between the two enumerations.

~~~sh
python -S checks/verify-offset-seven.py --direct
~~~
