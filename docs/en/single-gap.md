# One unmarked pair per support

[日本語](../single-gap.md) · [Fully marked triples](middle-triple.md) · [Ninth increment](offset-nine.md) · [Verifier](../../checks/verify-single-gap.py)

Fix a legal path of length $L$ moving each of $n$ disks at least once, with free endpoints. Put $E=\binom p2,\ T=\binom p3,\ J=E+T$ on $p\ge4$ pegs. Mark the pairs traversed by disks moving exactly once. Let $m$ be the number of unmarked pairs.

**Computer-assisted theorem.** At every disk count, $m\le1$ implies $L\ge4n-2J-E+m$. More generally, with $B$ defined below,

$$
 \boxed{L\ge 4n-2J-E+m-B}.
$$

A path below $4n-2J-E$ must therefore contain at least $m+1$ exceptional disks whose four visited pegs contain **at least two unmarked pairs**. The disk itself need not traverse these pairs. The proof reduces every possible failure of the assignment to at most six pegs. Lean checks 15 local unsatisfiability certificates. The mathematical reduction and formula generation are outside Lean.

## 1. Counting saved moves

Relative to four moves per disk, a disk moving once, twice or three times saves three, two or one move respectively. All other contributions are nonpositive. A support includes the starting peg.

Give each disk moving one to three times a pair on which it is the largest user, if there is one. Choose only one such pair. Include disks moving four or more times when comparing sizes. A pair has at most one owner. A one-move disk always blocks one endpoint of its pair, so it owns that pair. Thus all pair owners together save at most $3(E-m)+2m=3E-m$ moves.

The remaining short disks visit three or four pegs. Each pair they traverse has a larger user. At the time of a larger traversal, the disk and all smaller disks clear both endpoints. Use two facts from [the middle-time argument](middle-triple.md).

* At most one remaining disk has a given triple as its exact support, counting two- and three-move disks together.
* On a fully marked triple order the pegs by the times of the opposite marks, $t_{bc}<t_{ac}<t_{ab}$. A disk **hits** the triple if it is on $b$ at $t_{ac}$, visited $a$ earlier and visits $c$ later. At most one short disk hits the triple. Every remaining disk with a fully marked support hits some triple.

Assign any disk with a hit to one such triple, including disks whose supports contain unmarked pairs. Charge its savings to the triple. Next assign each remaining disk visiting just three pegs to its own triple. Each triple so far has at most two units of savings.

All remaining disks make three moves on four distinct pegs. Count as **$B$** those with at least two unmarked pairs in their support. Set aside one unit for each of these. We will distribute the other disks amongst triples with just one unmarked pair, keeping the total at each triple at most two. This gives

$$
 4n-L\le 3E-m+2T+B=2J+E-m+B.
$$

## 2. A graph for each unmarked pair

Fix $P=\{0,1\}$ unmarked. Write $Pi=P\cup\{i\}$ and similarly for $Pij$. A vertex is a peg $i$ with marks on both $0i,1i$. Each remaining disk with support $Pij$ and only $P$ unmarked gives an edge $ij$, allowing parallel edges.

A vertex $i$ has capacity two. An earlier disk on the exact triple $Pi$ uses two units if it moves twice and one if it moves three times. Call a vertex **full** if it has no capacity left. Charge each edge to one endpoint. Different groups $P$ cannot compete for the same triple. The verifier replays local examples with two parallel edges or two distinct edges charged to a common endpoint.

## 3. A common cut

Initially ignore full vertices. Select a single cut $\tau$ between moves for the entire group, possibly before or after the whole path. For each edge, write $u,v$ for the members of $P$ in order of visit, $x,y$ for the two other pegs in order of visit, and $e_1<e_2<e_3$ for its moves. Use the following rule.

* If the word starts at $u$, require $e_1<\tau$. If it ends at $v$, require $\tau<e_3$.
* For $uvxy$ select any $z\in\{x,y\}$ with $t_{vz}<e_1<t_{uz}<e_2$. For $xyuv$ select any $z$ with $e_2<t_{vz}<e_3<t_{uz}$.
* For the other four words select $x$ when $\tau<e_2$ and $y$ when $e_2<\tau$. Apply all exclusions in the table. Excluding $x$ adds a lower bound $e_2<\tau$, and excluding $y$ adds an upper bound $\tau<e_2$.

| Exclude | Word condition | Required comparisons for exclusion |
|---|---|---|
| $x$ | starts at $u$ | $t_{ux}<t_{vx}$ |
| $x$ | starts at $x$ | $e_2<t_{vx}$ |
| $x$ | $uxvy$ | $e_3<t_{ux},\ e_3<t_{vx},\ e_2<t_{uy}$ together |
| $y$ | ends at $v$ | $t_{uy}<t_{vy}$ |
| $y$ | ends at $y$ | $t_{uy}<e_2$ |
| $y$ | $xuyv$ | $t_{uy}<e_1,\ t_{vy}<e_1,\ t_{vx}<e_2$ together |

The table defines the assignment. The last three rows reverse the first three in time.

**Why one cut exists.** A one-edge check rules out a missing choice for either special word and a lower bound at or above an upper bound on the same edge. Three checks rule out a lower bound at or above an upper bound from a different edge. The two edges may be parallel, meet at a single vertex, or be disjoint. Thus every lower bound precedes every upper bound. Cut immediately after the latest lower bound, or at the beginning if none exists.

## 4. Avoiding full vertices

An edge cannot have two full endpoints. At any vertex at most one edge has a full opposite endpoint. These statements use three checks, allowing the latter pair of edges to be parallel or distinct.

Force each edge with a full endpoint to the other endpoint, regardless of its initial choice. All ordinary edges retain their choice from Section 3.

If capacity is exceeded, call the vertex 2. Keep two incoming edges if the triple already uses one unit, three otherwise. If a forced edge is retained, name its other endpoint 3. No ordinary edge can then use 3. These are all eight possibilities up to relabelling. For example $(3,4,4)$ means one edge $23$ and two edges $24$.

| Existing charge | Forced edges | Opposite endpoints |
|---|---|---|
| 0 | 0 | $(3,3,3),(3,4,4),(3,4,5)$ |
| 0 | 1 | $(3,4,4),(3,4,5)$ |
| 1 | 0 | $(3,3),(3,4)$ |
| 1 | 1 | $(3,4)$ |

Keep the cut requirements on the forced edge without specifying its initial choice. Require the ordinary edges to allow a choice of 2. Express the existence of the common cut by requiring every active lower bound to precede every active upper bound. All eight cases are impossible, completing the assignment.

## 5. Why the local tests cover actual paths

Keep the indicated edge disks, the required disks on triples and the one-move disks marking pairs within each of the indicated four-sets, except $P$. A pair between pegs from different edges is unnecessary if no selected four-set contains it. This is what permits arbitrarily many other unmarked pairs in the original path.

The [formula generator](../../checks/essential-profiles.py) selects the words, the size order and the total move order. Smaller disks must clear both endpoints of each move. Each marking disk is the largest user of its pair. The [new checks](../../checks/verify-single-gap.py) add two requirements.

1. Exclude hits on any fully marked triple of each edge disk. Disks with such hits were removed in Section 1.
2. Consider the largest retained disk traversing $P$. A still larger disk traverses $P$ in the original path. At that time all retained disks up to and including the chosen disk clear $P$. Even after deletion the same positions occur at a cut in the retained sequence. If no retained disk traverses $P$, this condition is vacuous.

The second cut is independent of $\tau$. Represent it by a downward closed set of moves in chronological order and a downward closed set of disks in size order. Require the latter to contain all retained users of $P$ and to be off $P$ just after the chosen moves. Every actual path supplies such data. Unsatisfiability after adding the respective failure condition therefore excludes that failure.

## Reproduction

Run at the project root with the Python standard library and the project's Lean distribution. CaDiCaL produces certificates and [Lean's LRAT checker](../../checks/CheckEssentialLRAT.lean) checks them against the same formulas.

~~~sh
python -S checks/verify-single-gap.py
~~~

The two replays precede $1+3+3+8=15$ exclusions. This lemma alone needs neither a vacancy enumeration nor a five-peg exhaustive search. The case $B>m$ needs further work.
