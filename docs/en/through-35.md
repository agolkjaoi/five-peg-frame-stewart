# Five pegs through 35 disks

[Japanese overview](../five-peg-through-35.md) · [Original Japanese proof](../../checks/fs-through-35/five_peg_fs_through_35_ja.md) · [Certificate files](../../checks/fs-through-35/)

The five-peg tower distance $H_5(n)$ equals the Frame–Stewart construction cost $F_5(n)$ for $0\le n\le35$ by a computer-assisted argument. It uses one four-peg Boolean formula and a reduction on paper. Both the reduction and the transfer argument are open to review. The proof through 35 uses neither Bousch's four-peg metric theorem nor the earlier large searches through 26.

| Disks | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Minimum moves | 223 | 239 | 255 | 271 | 287 | 303 | 319 | 335 | 351 |

## The finite statement

On four pegs one cannot move each of eleven disks between one and three times, even with free endpoints. It suffices to check eleven, since deleting other disks preserves the move counts of those retained.

Suppose such a path exists, and take a shortest one. The largest disk moves once because we can retain any one of its moves and choose its initial position accordingly. The next largest also moves once. Retain just its last move before the largest disk moves, or, if there is none, its first move afterwards. This preserves its position at the only larger move. The disks making the first and last moves each move just once, since either end can be shortened if its disk repeats.

Reverse time if necessary to move the largest first among the two. Relabel its move as $0\to1$ and the second largest's starting peg as 2. Its destination may be 0, 1 or 3. These choices leave 29 ordered event slots, nine disks with three each and two with one each. Every slot after a disk's first is optional. Inactive slots come last. A total order fixes each smaller disk's position when a larger disk moves. Both endpoints must be clear of every smaller disk. Any shortest counterexample extends to a satisfying assignment. The **minimal** instance regenerated from the encoder has 864 variables and 12,370 clauses. Its binary DRAT proof checks as **s VERIFIED**. [Detailed encoding and tool versions](../../checks/fs-through-35/continue_sat_cap3_verified.md) · [Encoder](../../checks/fs-through-35/continue_sat_cap3_event_encoder.py)

## Why that settles the five-peg range

Let $\Gamma_p(n)$ minimize the length of paths moving all $n$ disks at least once with free endpoints. On five pegs let $c_d$ be disk $d$'s move count and $s_d$ the number of pegs it visits, including its initial peg. For each peg $P$, let $A_P$ consist of the disks moving at most three times that never use $P$. Projecting to these disks gives a four-peg path, hence $|A_P|\le10$. Since $s_d\le c_d+1$,

$$
4n-L=\sum_d(4-c_d)\le\sum_{c_d\le3}(5-s_d)=\sum_P|A_P|\le50.
$$

Also at most ten disks can move only once. For any peg pair, the smaller of two such disks would block one endpoint at the other's move. Thus $\Gamma_5(n)\ge\max(n,2n-10,4n-50)$. The Lean theorem `five_fourth_level_of_four_cap` verifies the conditional implication for $20\le n\le35$. The translation from a path to the certified formula is a manuscript argument. [Lean implication](../../lean/HanoiEssentialShadows.lean)

The earlier prefix-deletion argument gives $H_p(n)\ge4\Gamma_p(n)-2p+1$. It starts each rank group in its configuration just before its bottom first moves. Smaller groups have already reached their cuts at each retained move, preserving legality. Every disk must still move for its eventual bottom to arrive. This links the free-endpoint bound to a tower of **the same size**. [Derivation](README.md#essential-paths-at-the-same-disk-count) · [Original note](../../checks/research-2026-12-12/five_peg_research_2026-12-12_ja.md)

Together with $H_5(n)\ge2n-1$, the result is

$$
H_5(n)\ge\max(2n-1,4n-9,8n-49,16n-209).
$$

These four lines attain the FS construction on the successive intervals $[1,4]$, $[4,10]$, $[10,20]$, $[20,35]$. The empty transfer costs zero. In particular $\Gamma_5(27)=58$ and $\Gamma_5(35)=90$. The same lower bound also gives $\Gamma_5(42)\ge118$.

## A further restriction at 36 disks

This deduction combines the two arguments above with the known four-peg tower theorem. Let $E$ be the shortest evacuation length on 35 disks and $D$ the number of moves deleted by the prefix construction. Write $(r,s,h)$ for **rank-group sizes**, ending at the final bottoms in increasing order. Pad missing groups on the right with zeros. These sizes need not equal the heights of the final stacks.

Group $i$ on $q=6-i$ pegs contributes at least $\lfloor F_q(n_i)/2\rfloor$ deleted moves, by the evacuation identity. We use optimality through 35 on five pegs, Bousch on four and the elementary three-peg theorem. The FS recurrence gives

$$
F_5(r)+F_4(s)+F_3(h)\ge (F_5(36)-1)/2=191.
$$

Consequently $D\ge(191-3)/2=94$. After appending the new largest disk, the essential path has length $L=E-D+1\ge94$. This gives **$375\le H_5(36)=2E+1\le383$**.

For $E<191$ we must have $D\le97$. Enumerating the splits with this budget leaves $(20,10,5),(20,11,4),(21,10,4)$. The first is impossible. For $h=5$ the five largest evacuated disks avoid the two smaller bottoms' pegs. Immediately after the largest of the five last moves to its final peg, the four others form a tower on the third available peg. They must transfer on three pegs. The smallest of the four makes at least eight moves, by splitting at the largest disk recursively. All these moves survive prefix deletion. It contributes at least four extra moves to $L\ge94$, forcing $E\ge191$.

Thus a shorter transfer would require **$(20,11,4)$ or $(21,10,4)$**. It also requires $L\le97$. The exact slack in the peg count is

$$
L-94=\sum_P(10-|A_P|)+\sum_{c_d\le3}(c_d+1-s_d)+\sum_{c_d\ge4}(c_d-4).
$$

Every term is nonnegative. At least two of the five four-peg projections must therefore contain ten disks each, and no disk can move more than seven times in this essential path. The supplied [36-disk example](../../checks/global-routes/next_sat_cap6_36_witness.json) takes 98 moves with counts $1,2,4,6$ occurring $10,10,14,2$ times. It attains slack four, all from the two six-move disks. Establishing that every 36-disk essential path needs 98 moves would suffice for tower optimality at 36.

## Reproduction and scope

Install Python 3 and build [drat-trim at the recorded revision](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985). From the repository root run

~~~sh
python checks/verify-through-35.py --checker /path/to/drat-trim
~~~

The script checks the archived hashes, regenerates the formula with LF line endings, replays the ten-disk positive control, decompresses the proof in a temporary directory, requires a verified result, and checks the arithmetic and group sizes. The regenerated metadata includes three additional default options. The formula itself matches byte for byte. Use a binary-mode proof reader on Windows.

The attached cutoff calculation started from commit `bfa3cfd` and reported 23,657. After combining loop erasure with the [subsequent proofs at 36 and 37](five-peg-36-37.md), [38](five-peg-38.md) and [39](five-peg-snapshots.md), the current interval for a first failure is **40 through 23,652**. A separate structural report mentions an earlier result through 37, but these materials include a certificate through 35 and a free-endpoint example at 36. [Combined cutoff](cutoff.md#combining-the-four-peg-certificate-with-loop-erasure) · [Global approaches and limits](../../checks/global-routes/)
