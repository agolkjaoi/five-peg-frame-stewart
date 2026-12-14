# The cost of clearing a prescribed sequence on six pegs

[日本語](../prescribed-clearance.md) · [Checker](../../checks/verify-prescribed-clearance.py) · [FiveTest](offset-six.md) · [Replay](general-replay-finite.md)

**Computer-assisted manuscript.** A small disk can block a large move even when the two disks never cross the same pair of pegs. Keeping the order in which pairs must be free gives a stronger price for the six-peg cut. We compute that price for **every word using at most three pegs**, and attain the strongest possible price on a class of words using five pegs. The proof uses FiveTest and five new local exclusions. Lean checks the new Boolean certificates. The reduction, formula generation and FiveTest searches are outside Lean. The next six-peg cell remains open.

## 1. What does the word cost?

Let $W$ be a sequence of unordered peg pairs. On $p$ pegs let $C_p(j;W)$ be the minimum number of moves of $j$ small disks, each moving at least once, with both endpoint boards free. The pairs of $W$ must be clear of all small disks at prescribed observations in order. The times are chosen by the path and successive observations may use the same board. We count only moves of small disks. In particular $C_p(j;\varnothing)=\Gamma_p(j)$. Define

$$
 A_{p,\mu}(W)=\max_{j\ge0}\{\mu j-C_p(j;W)\},\qquad
 G(W)=85-A_{6,4}(W).
$$

Here $G$ is a gain relative to the supporting line of slope four. Each path gives the inequality $C_6(j;W)\ge4j-85+G(W)$ when minimized over paths. To maximize savings at slope four, delete disks moving at least four times. The observations survive and savings cannot decrease. The bounds below ensure a finite maximum.

Write $e(W)$ for the number of distinct pairs in $W$. For each peg take the closed interval from its first to its last use. Give unused pegs distinct dummy singleton times before the word. Write $c(W)$ for the number of intersecting interval pairs, so $c\ge e$.

A small disk moving just once from $x$ to $y$ needs the last use of $y$ before the first use of $x$ if both are used. Two single movers cannot share a pair, since the smaller would always block one endpoint. Thus there are at most $\binom p2-c$ single movers. The bound is sharp. For each disjoint pair orient it so $t_y<s_x$, where $s,t$ are first and last times. Move one disk from $x$ to $y$ in increasing lexicographic order of $(t_y,s_x,x,y)$ just after time $t_y$. Assign sizes in increasing order of $(t_y-s_x,y,-x)$. Departures precede arrivals at each peg. Departures are in increasing size order and arrivals in decreasing order. This also proves $A_{p,2}(W)=\binom p2-c$.

## 2. A bound for arbitrary words

Call a disk **clearable** if for every pair it traverses there is some time when it and all smaller disks are off both endpoints. Each pair can have a different time. Deletion preserves this property. The [clearance tests](offset-six.md) bound the number of clearable disks making two or three moves and confined to any $q=3,4,5$ pegs by $\binom q3$. The $q=5$ test is FiveTest. A clearable disk must visit at least three pegs.

On six pegs let $b_2,b_3$ be the numbers in any such family. Omit each peg and apply the five-peg test. A two-mover visits exactly three pegs and a three-mover at most four. Consequently

$$
 3b_2+2b_3\le60,\qquad d=20-b_2,\qquad
 \ell=2d-b_3,\qquad 2b_2+b_3=40-\ell,\quad \ell\ge\lceil d/2\rceil.
$$

Each two-mover occupies its own triple by the three-peg test. We call the other $d$ triples vacant, even if they carry a three-mover.

For each pair **outside** $W$ used by small disks, identify its largest user. Give each disk that can claim such a pair one of its pairs. The labelled disks save at most $2(15-e)+(15-c)$, since at most $15-e$ receive labels and at most $15-c$ move once. Every unlabelled disk is clearable. For pairs in $W$ use the observation, and for all other traversed pairs use a larger traversal. This gives

$$
 G(W)\ \ge\ 2e+c+\ell
$$

when the counts refer to a maximizing path. In particular one can replace $\ell$ by $\lceil h/2\rceil$ if $h$ triples cannot be visited by a two-move disk respecting the observations. One may test a triple simply by trying its six orders and two move times, retaining singleton intersections of observations with the triple.

**Comparison with replay.** Let $J_4(W)$ maximize $4k-|V|$ over legal replays of subsequences $V$ on $k$ active disks with freely chosen ranks and directions. Delete disks moving at least four times. Insert the replay as larger disks at the selected observations. In the replay alone give each largest user a pair when possible. Its labelled disks save at most $2e+s$ with $s\le e$ the replay's number of single movers. All remaining replay disks are clearable in the combined path. Apply the same bound of 40 to the **combined** unlabelled family. The small disks keep their original labels and clearance witnesses. Thus

$$
 \boxed{G(W)\ge J_4(W)+c(W)-s\ge J_4(W)+c(W)-e(W).}
$$

The previous estimate using just counts on peg omissions gave only $\lceil(c-e)/3\rceil$ extra. The new price bounds small-disk costs, without requiring a physical replay at the improved value.

## 3. Exact price on any three pegs

Suppose all letters are drawn from $X=AB,Y=AC,Z=BC$. Collapse consecutive repetitions and let $r$ be the resulting length. This preserves the clearance requirement. The original length is still charged for large moves.

| $r$ | 0 | 1 | 2 | 3 | 4 | $\ge5$ |
|---|---:|---:|---:|---:|---:|---:|
| $G(W)$ | 0 | 3 | 6 | 9 | 10 | 11 |
| $A_{6,4}(W)$ | 85 | 82 | 79 | 76 | 75 | 74 |
| $A_{3,4}(W)$ | 11 | 8 | 5 | 2 | 1 | 0 |

**Attainment.** On three pegs an observation forces every disk to the complementary peg. With no observations gather three disks in four moves and move a larger disk once between the two other pegs. With one observation gather the three disks on the prescribed peg. With two observations transfer two disks in three moves. With three or four observations move just one disk through the forced positions. With more use no disks.

For $q=4,5,6$ insert $\binom q2$ smaller disks, gathering them on the new peg before all observations and leaving them there. To construct this backwards, peel groups of $q-1,q-2,\ldots,2$ off a tower to distinct pegs, then move its last disk. For a group of size $i$ use $i+1$ available pegs to park the top $i-1$ separately, move the bottom and restack. The gathering costs $(q-1)^2$, so adds $q^2-1$ in savings. Total increase is 74. Any improved construction on fewer pegs would also improve the six-peg value. Thus the same table for $G$ works on three to six pegs after replacing 85 by the corresponding empty-word maximum.

For example both $XXY$ and $XYX$ have $J_4=6$. The first two distinct letters allow two single movers, and three singles are impossible. Yet

$$
 C_6(33;XXY)=53,\qquad C_6(33;XYX)=56.
$$

For the latter use two consecutive transfers of two disks on three pegs for six moves, then add the same 31 smaller disks. Each example adds $9+16+25$ gathering moves. The table gives the matching lower bounds.

## 4. Five local exclusions

A string of peg names in the right column is one required disk, with **exact support** the listed pegs, in any visiting order. A pair requires one move, a triple two, and a four-set three. A star requires three moves on the indicated triple. A plus requires at least one crossing of $BC$. No rank or time order is imposed except legality and the order of the observations. A singleton in the middle column requires only that one peg to be free.

| Test | Observations | Required disks, impossible together |
|---|---|---|
| I | $AB,AC,AB$ | ABD ACD BCD ABCD |
| II | $B,C,B$ | BD CD BCD BCD |
| III | $B,C,B,C,B$ | BCD BCD+ |
| IV | $B,C,B,C,B$ | BD CD BCD BCD* |
| V | $B,C,B,C,B$ | BD CD BE CE DE BCD BCE BDE CDE BCDE |

To apply a row retain the listed disks and intersect each observation with the indicated pegs. Deletions preserve legality. In particular deleting peg $A$ turns $X,Y,X$ into $B,C,B$. Test I does not require any single movers.

The [checker](../../checks/verify-prescribed-clearance.py) enumerates each disk's possible itineraries, chooses exactly one per disk, and introduces strict total orders on sizes and on all moves and observations. Each disk's moves and the observations must be in sequence. At every event, the preceding moves of another disk specify a stage of its itinerary. For moves, every smaller disk must be off both endpoints. For observations, every disk must be off all named pegs. These clauses include stages before the first and after the last move. An actual path would satisfy the clauses, including consecutive observations without an intervening move. CaDiCaL supplies five unsatisfiability certificates checked against these formulas by Lean.

## 5. Proving the upper bounds on savings

**A useful consequence of the omission count.** Suppose a triple $T$ is vacant. If $\ell=1$ the only possibilities are $(d,b_3)=(1,1),(2,3)$. In the second case every three-mover in the family visits four pegs and every five-set is saturated, by equality in the omission bound. Omit a peg of the other vacancy outside $T$. The remaining five-set has only vacancy $T$ and must contain a three-mover. In the first case work on all six pegs. In either case, within the selected board a three-mover must have support $T$ or $T$ plus one peg, since a filled triple or four filled triples in a four-set leave no room by the clearance tests. In the second case only the four-peg support is possible. All other triples of this support have two-movers.

For $r=0,1,2$ the bound $G\ge2e+c$ suffices. For $r\ge3$ we have $c=3$. Write $T=ABC$ and call the savings of the disks with pair labels $P$.

**All three letters present.** Then $P\le36$. This already proves $G\ge9$. At $r\ge4$ the $r$ forced positions on $T$ require at least three moves, so $T$ is vacant and $\ell\ge1$. At $r\ge5$ even three moves are impossible on $T$. A subsequence of the form $X,Y,X$ exists up to relabelling, since there are only three different letters. If $\ell=1$, the four-peg alternative above contradicts I. Hence $\ell\ge2$ and $G\ge11$.

**Two letters, $r=3$.** The word is $X,Y,X$ up to relabelling. Now $P\le38$, and equality requires all twelve possible singles and a two-move owner of $BC$. The forced positions $C,B,C$ prevent a two-mover visiting all of $T$. Thus $T$ is vacant. To save more than 76 requires $P=38$ and $\ell=1$. Test I excludes the four-peg alternative. The three-mover must be on $T$ and $d=1$. The $BC$ owner cannot stay in $T$, since both disks would have to transfer together twice and the smaller would move at least four times. The owner therefore visits $BCD$ for some outside peg $D$. But the unlabelled two-mover on $BCD$ and the singles on $BD,CD$ give II with this owner.

**Two letters, $r\ge4$.** Insert an extra disk larger than all small disks. Move it $C\to A$ at the second observation and $A\to B$ at the third. It is clearable, since the first observation clears $AB$ while it is on $C$, and the fourth clears $AC$ while it is on $B$. Small disks clear both moves. Include it in the unlabelled family for counting and recompute $d,\ell$ with it. The triple $ABC$ is now filled and the actual unlabelled savings are at most $38-\ell$. Hence
$$
 A_{6,4}(W)\le P+38-\ell,\qquad P\le38 .
$$
If $P=38$, the two-move owner of $BC$ has to visit $BCD$ for an outside $D$. The singles $BD,CD$ and II force $BCD$ vacant. This proves $A\le75$ at four runs.

At five or more runs any disk staying on $T$ needs at least four moves. We show $A\le74$. Only $P\ge37$ matters, requiring a $BC$ owner of two or three moves.

* If it moves three times, all twelve singles are necessary, and only $\ell=0$ could fail. All triples then have two-movers in the enlarged family. The owner's support is $BCD$, $ABCD$ or $BCDE$ for distinct outside pegs as needed. These give IV, I and V respectively. All disks required by these rows are actual small disks.
* If it moves twice its support is $BCD$. By III this triple is vacant even without singles. Thus $\ell\ge1$, which suffices for $P=37$. For $P=38$ all twelve singles are present. Suppose $\ell=1$ and apply the vacancy argument to $BCD$. Support $BCD$ gives IV, $ABCD$ gives I, and $BCDE$ gives V. In each case the owner itself supplies the two-mover on $BCD$ in the row. The extra disk on $ABC$ is never needed in a local exclusion.

This proves every entry.

## 6. A five-peg word with maximum gain

For a word avoiding one of the six pegs, $G(W)\le50$, since gathering 15 small disks on the unused peg costs 25. Here is a sufficient condition for equality. Take an ordered subsequence that first plays a path on $k$ disks of length $v$, ending off three pegs $A,B,C$, and then contains five runs on those three pegs. Insert the first path as larger disks in the small path. All following selected observations are clear of the inserted disks too. Therefore
$$
 G(W)\ge (4k-v)+11 .
$$
More generally the last term is the gain of any remaining subword avoided by the final board. The argument also works backwards.

For example use the following 30 letters. Spaces within lines separate letters.

~~~text
DE CD CE DE BC BD BE DE CE AB AC AD AE DE CE BE
CD BC BD CD AB AC AD CD BD
AB AC AB AC AB
~~~

The first two lines gather 10 disks on $E$ and six larger ones on $D$, so $4k-v=64-25=39$. The last line can be played on two still larger disks starting on $B,A$ in increasing size order. Thus the word is legal and $G=50$. Every superword on the same five pegs also has $G=50$. The price on small disks is exact for the first 15 sizes,
$$
 C_6(j;W)=\max(j,2j-5,4j-35)\qquad(0\le j\le15).
$$
Retain the five single movers first, then the two-movers of the 15-disk gathering. All ten pairs among the five pegs occur.

**The old gain is exactly 47 here.** The first 25 letters and the first four letters of the last line replay on 19 disks, giving $4\cdot19-29=47$. On that last line take three new disks initially on $C,A,C$ in increasing size order. Move the middle disk $A\to B$, the smallest $C\to A\to B$ and the largest $C\to A$.

For the upper bound discard disks moving at least four times. There are at most ten pair owners and ten remaining disks on five pegs. A gain of 48 requires at least 19 disks by $4k-|V|\le2k+10$. With 19 disks the length must be at most 27, and with 20 at most 30 by the word length. Both require all ten singles and at least nine two-movers on distinct triples. Every pair already has a single mover as its largest user.

For a two-mover $x\to y\to z$, the single on $yz$ precedes the first move, and the single on $xy$ follows the second. The single on $xz$ is between them. If it is larger it needs the two-mover on $y$. If smaller it can only move $z\to x$, after departure from $x$ and before arrival on $z$. Thus ordering the three singles as $P,Q,R$ requires a letter $R$ between $P,Q$ and a letter $P$ between $Q,R$. The checker tries all 23,040 choices of one occurrence of every pair. At most eight triples pass even if allowed to reuse letters. This proves $J_4=47$. Here $c=e=10$, so the three additional units also go beyond the interval correction in §2.

Here is a short independent check of the gap. In the word projected to a triple we need the subsequence $P,R,Q,P,R$, where positions 1, 3 and 5 in this subsequence are the three singles. In each row the indicated pair cannot have its first occurrence marked as a single.

| Triple | Projected word | Pair |
|---|---|---|
| ABE | BE AB AE BE AB AB AB AB | AB |
| ACE | CE CE AC AE CE AC AC AC | AC |
| BCE | CE BC BE CE CE BE BC | BC |
| BDE | DE DE BD BE DE DE BE BD BD | BD |
| CDE | DE CD CE DE DE CE DE CE CD CD CD | CD |

Indeed, before that first occurrence there is only one distinct letter, so it cannot be the marked $Q$ or $R$. After its second occurrence no other letter occurs, so it cannot be the marked $P$ either.

If ABE and ACE both qualify, the marked $AB,AC$ must be late. In the ABC projection $BC,AB,AC,BC,AB,AC,AB,AC,AB,AC,AB$, a pattern starting at the first $BC$ would need its middle mark before the second $BC$. Starting later also fails since the only remaining $BC$ is the first available mark and cannot repeat. Thus at least one of ABC, ABE, ACE fails.

If BCE, BDE, CDE all qualify, the first occurrences of $BC,BD,CD$ are unmarked. The pattern for BCD would have to start in $CD,BC,BD,CD,CD,BD$ after removing the three initial unmarked letters. The unique $BC$ would have to be the middle mark but has only one predecessor. At least one of BCD, BCE, BDE, CDE therefore fails too. The two groups share no triple.

## 7. What remains at the six-peg cut

In the [slope step](general-replay-finite.md) write $m$ for the number of disks moving on at least one upper arm, $n-m$ for the low disks moving on both sides, and $U,V$ for the upper words. The cut duplicates at most one move. Each arm pays at least $|W|+4(n-m)-85+G(W)$. Thus
$$
 |U|+|V|+G(U)+G(V)\ge8m-194
 \quad\Longrightarrow\quad w\ge8n-365 .
$$
This gives a sufficient replacement for the replay inequality at this particular step. For example, when both words satisfy the five-peg condition, it suffices to show $|U|+|V|\ge8m-294$. There is no proof here of the inequality for every pair. A price from clearing observations cannot automatically replace a physical replay used inside another construction.

## Reproduction

Run the two [FiveTest searches](offset-six.md#reproduction) and then run from the repository root with the project's Lean toolchain and Python 3.10 or newer.

~~~sh
python -S checks/verify-prescribed-clearance.py
~~~

The script also replays the single-move constructions on 67,028 words of lengths zero through four on three to six pegs, the table witnesses, the 33-disk example and the five-peg example. The arguments above handle arbitrary word length.
