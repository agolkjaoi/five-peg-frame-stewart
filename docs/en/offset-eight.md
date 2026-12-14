# Eight increments beyond the cubic boundary on any number of pegs

[日本語](../offset-eight.md) · [Seventh increment](offset-seven.md) · [Verifier](../../checks/verify-offset-eight.py) · [Ninth increment](offset-nine.md)

Let $\Gamma_p(n)$ be the shortest path moving every disk with free endpoints, $H_p(n)$ the distance between two complete towers and $F_p(n)$ the cost of an optimal Frame–Stewart split plan. Write $E=\binom p2,\ T=\binom p3,\ J=E+T=\binom{p+1}3$.

**Computer-assisted result.** For $p\ge4$ and integer $t\ge0$,

$$
 \Gamma_p(J+t)\ge 2J-E+3t+\min(t,8),\qquad
 H_p(J+t)\ge F_p(J)+12t+4\min(t,8).
$$

For $p\ge5$ both are equalities on $0\le t\le8$. This proves tower optimality through $J+8$ disks. For example, **on eight pegs $\Gamma_8(92)=172$ and $H_8(92)=673$**.

We also obtain $L\ge4n-2J-E$ at every size for paths with at most five vacant triples. The new local exclusions make no assumption about who owns an unmarked pair. The proof uses the previous exhaustive searches, an integer enumeration, manuscript arguments and ten additional Boolean unsatisfiability certificates. Lean checks the certificates. The formula generation and the complete mathematical reduction are outside Lean.

## 1. Counting the four-peg supports

Consider a path of length $L$ moving all $n$ disks. Let $w_j$ count disks making exactly $j$ moves. Use the assignments from [the sixth increment](offset-six.md).

1. For each disk making one to three moves choose a pair on which that disk is the largest user, if possible. Compare against all users of that pair, even those making more moves. A one-move disk always receives its pair. Mark that pair.
2. For each disk without a pair visiting exactly three pegs, use the triple of those pegs. This includes three-move disks. Let $h$ count the triples still vacant.
3. The remaining $A$ disks each make three moves and visit four pegs. The four pegs form the support.

Pair labels are distinct. For a disk without a pair, each pair it traverses is also traversed by a larger disk. At that time the disk and all smaller ones clear both endpoints. By the [clearance tests on up to five pegs](offset-six.md), triple labels are distinct and every four- or five-set $W$ satisfies

$$
 \#\{\text{supports of the }A\text{ disks contained in }W\}
 \le d(W):=\#\{\text{vacancies contained in }W\}. \tag{1}
$$

Let $m=E-w_1$ count unmarked pairs, and $D=J-w_1-w_2$. Among the $E+T-h$ pairs and filled triples, exactly $\delta=D-h\ge0$ have no owner making one or two moves. In particular at most $\delta$ filled triples have three-move owners.

At $n=J+t$, counting from three moves per disk gives

$$
 L=2J-E+3t+m+D+\sum_{j\ge4}(j-3)w_j. \tag{2}
$$

Counting from four, the numbers moving at most one, two, three times are respectively $E-m$, $J-D$, and at most $J-h+A$. Thus

$$
 4n-L\le (E-m)+(J-D)+(J-h+A).
$$

A violation of the slope-four line, $4n-L>2J+E$, requires

$$
 A\ge 2h+m+\delta+1. \tag{3}
$$

By the [fully marked injection](middle-triple.md) and [Sections 4–5 of the earlier proof](offset-six.md), this already forces $m\ge1$ and $h\ge5$. We first exclude $h=5$ at any size. For a violation of the displayed bound in the introduction, (2) also gives $m+h+\delta\le7$, leaving only $h=6,m=1,\delta=0$.

## 2. Four exclusions on at most six pegs

Fix a pair $P=\{0,1\}$. Call $i$ a leaf if $Pi=P\cup\{i\}$ is vacant. Write $ij$ for a disk with support $Pij=P\cup\{i,j\}$. Use only the pegs in a given row. The following three requirements cannot hold together in that row.

* Every pair except possibly $P$ has a one-move disk.
* Every triple except the $Pi$ for the listed leaves has a two-move disk visiting its three pegs.
* Each listed edge has a three-move disk visiting its four pegs.

| Configuration | Pegs | Leaves | Required edges |
|---|---|---|---|
| Two leaves with the same extra peg | 0–4 | 2, 3 | 23, 24, 34 |
| Two leaves with distinct extra pegs | 0–5 | 2, 3 | 23, 24, 35 |
| Triangle with an extension | 0–5 | 2, 3, 4 | 23, 24, 34, 25 |
| Five edges on four leaves | 0–5 | 2, 3, 4, 5 | 23, 24, 25, 34, 35 |

**Row two also holds with any one missing pair in place of $P$.** Swapping 0 and 1 and simultaneously swapping 2 with 3 and 4 with 5 gives seven pair orbits with representatives $01,02,04,23,24,25,45$.

The [formula generator](../../checks/essential-profiles.py) projects onto the required disks. Variables choose their itineraries, the total size order and the total order of all moves. At each move all smaller disks must be off its endpoints. A one-move disk must also be the largest user of its pair. No owner is added for the omitted pair. All directions and orders of visits are allowed. The [verifier](../../checks/verify-offset-local.py) uses CaDiCaL to produce LRAT proofs for the four rows and six additional pair choices and [Lean](../../checks/CheckEssentialLRAT.lean) to check them.

## 3. Five vacancies at arbitrary disk counts

Let $V$ be the union of the vacant triples. Each support contains a vacancy by (1). Record a support inside $V$ by its four-set. If it extends outside $V$, record its three pegs inside, necessarily a vacancy $C$. Each such outside index occurs at most once, since two such supports together use at most five pegs with only one vacancy.

Put $r=m+\delta$. If $r=1$, then $m=1,\delta=0$. By (3) choose twelve supports. The unmarked pair and all filled triples have two-move owners. These are exactly the hypotheses needed for [Sections 2–3 of the seventh increment](offset-seven.md). Disks making four or more moves can be dropped from those local tests.

If $r\ge2$, choose any thirteen supports by (3). Repeating the [previous enumeration](offset-seven.md) with target thirteen leaves only one of the 445 families.

* The five vacancies have a common pair $P$ and five distinct leaves.
* The thirteen indices are distinct, drawn from the ten edges between leaves and the five outside indices $Pi$. All 105 choices occur in the enumeration.

This holds for every selection of thirteen, so the entire list consists of distinct indices from these fifteen. At most $4-r$ indices are absent by (3).

For each absent edge remove one endpoint, and for each absent outside index remove its leaf. At least $r+1$ leaves remain with all edges among them and an outside edge $i x_i$ at every leaf. Their outside pegs $x_i$ are distinct. If two coincided, $Pijx_i$ would contain three edges $ij,i x_i,j x_i$ with just two vacancies, violating (1).

Allow one unmarked pair, choosing $P$ if unmarked. Avoid the other $m-1$ pairs and the at most $\delta$ filled triples whose owners make three moves. Each defect to avoid contains a peg outside $P$. If it is present in the retained set, remove the leaf containing that peg in its block $\{i,x_i\}$. The blocks are disjoint, so one leaf suffices per defect.

There remain at least $(r+1)-(m-1)-\delta=2$ leaves. Choose two, their two outside pegs and $P$. Row two of the table applies with at most one missing pair. If none is missing, drop one single. This excludes every case with $h=5$.

## 4. Six vacancies at the eighth increment

By (2) and Section 3, take $h=6,m=1,\delta=0$. Let $P$ be the unique unmarked pair. Choose fourteen supports by (3). Every filled triple has a two-move owner.

The [verifier](../../checks/verify-offset-eight.py) extends families one triple at a time. Sort the three vertex degrees of each triple, order the triples by those signatures and permute ties in every possible way. For each order sort the peg incidence columns and take the least resulting tuple. This gives a representative up to peg relabelling. For zero to six vacancies the family counts are $1,1,3,12,66,445,4279$.

Use the same inequalities from (1) as in [Section 2 of the previous note](offset-seven.md) to enumerate multisets of fourteen indices. If $P$ is not inside $V$, every internal support is fully marked. The injection gives at most six of these and there are at most six outside indices. Thus try every $P\subseteq V$. Each support avoiding $P$ must map injectively to a vacancy in that support avoiding $P$, since all fully marked, filled triples are already occupied in the injection.

| Step | Count |
|---|---:|
| Multisets of fourteen indices | 480,797 |
| Choices of multiset and $P$ admitting the injection | 428,819 |
| Excluded first by two leaves with outside indices, rows 1–2 | 362,152 |
| Then by a triangle, row 3 | 62,202 |
| Then by five edges on four leaves, row 4 | 3,607 |
| Finally by allowing internal nonleaves as extra pegs in rows 1–2 | 858 |

At each use of the table we check that the selected pegs contain no vacancy avoiding $P$. The first two rows account for both possibilities for equality of unknown outside pegs. In the last 858 cases it suffices to include nonleaves inside $V$ among the candidates for the extra pegs. The last four rows of counts sum to 428,819. No cases remain.

This proves the bound for $\Gamma_p$. Use the [same-size inequality](free-slots.md) $H_p(n)\ge4\Gamma_p(n)-2p+1$ and $F_p(J)=4(2J-E)-2p+1$ for the tower bound. For $p\ge5$ the next interval has width $\binom{p+1}4\ge8$, so the [constructions](../../lean/HanoiEssentialShadows.lean) match the lower bounds through eight increments.

## Reproduction

After verifying the [prerequisites of the sixth increment](offset-six.md), run from the repository root. The enumeration uses the Python standard library. Certificate generation and checking also require the project's Lean toolchain.

~~~sh
python -S checks/verify-offset-seven.py --direct
python -S checks/verify-offset-eight.py
~~~
