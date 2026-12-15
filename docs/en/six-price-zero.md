# The first six-peg replay inequality

[日本語](../six-price-zero.md) · [Definitions](general-replay-finite.md) · [One-arm search](../../checks/six-price-zero.c) · [Five-peg capacity](free-slots.md)

**Computer-assisted manuscript.** For two legal arms on six pegs starting at a common board, each avoiding a different peg, let $m$ count the disks active on their union. This note gives an argument for the first price, `General.Price 3 0`,
$$
 B_2(U)+B_2(V)\ \ge\ 4m-54. \tag{1}
$$
It uses [the earlier two-shared-disk reduction](two-shared.md) as a manuscript lemma, the external capacity test `FiveCap` and the 43 exclusions below. The case of three or more shared disks is independent of that earlier two-disk lemma. This is **not** an end-to-end Lean proof. The [five-peg theorem](five-exact.md) uses none of these searches.

The [subsequent Lean proof](replay-switch.md) establishes the next price, with weight 4 and charge 194, as well as all later prices. [`six_second_only`](../../lean/HanoiReplayBand.lean) derives both exact costs through 126 disks from `FiveCap` and `SixSecond`, independently of (1). The all-size proof also bypasses (1).

## 1. Two bounds on each arm

The score of a word of unordered peg pairs is its length plus the largest $2j-|X|$ for a subsequence $X$ playable on $j$ disks, all moving. The replay may use new ranks, directions and endpoints. Write $x,y,z$ for the numbers active only on the left, only on the right, and on both. Thus $m=x+y+z$.

In a smallest failure each disk moves at most three times across both arms. Otherwise delete it, replay on the smaller board, and count the four or more deleted letters (`price_of_light`). By [`at_most_one`](replay-residue.md), $z\ge2$. Write $e_L,e_R$ for the numbers moving three times on the respective arms. These are exclusive. Omitting exactly those disks and replaying the others gives
$$
 B_L\ge2(x+z)+e_L,\quad B_R\ge2(y+z)+e_R.
$$
Failure therefore requires $2(x+y)\ge55+e_L+e_R$.

For the other bound, delete $M$ letters by projecting onto selected disks. Prepend a legal preparation of length $w$ on the four common pegs. If the resulting five-peg path moves all $u$ disks, including any virtual disks, [`prepared_arm_upto`](../../lean/HanoiReplayFinite.lean) gives
$$
 B\ge 4u-40+M-w. \tag{2}
$$
If each of the $u$ disks moves at most three times including preparation, `FiveCap` also gives $u\le20$. We use this cap only on explicitly specified preparations. Score and capacity may be estimated with different preparations.

Order the common pegs by increasing smallest exclusive resident $f_i$, putting missing thresholds last. Exclusives on one peg have the same owner since a smaller stationary disk blocks the departure of a larger one. Shared residents are smaller than $f_i$. A shared disk cannot start on a private peg. By `exclusive_peg` on each side of a failure, both owners occur. Thus at least $f_1,f_2$ exist.

On the arm opposite the owner of $f_i$, plant a tower $V_i$ immediately below $f_i$ in rank, larger than every original disk smaller than $f_i$. The fixed $f_i$ prevented larger moves touching peg $i$. Use ranks above all original disks if the threshold is missing. Construct the preparations backwards from the projected initial board. First park any retained smaller obstacles, then move the virtual towers in descending $i$ on pegs $i,\ldots,4$ through the first departure of their bottom. Reverse these moves to obtain the prefix. The towers remain fixed in the projected original moves. See [ordered projections](replay-layers.md).

| Tower | Added disks | Moves | Gain in (2) |
|---|---:|---:|---:|
| $V_1$ | 6 | 9 | 15 |
| $V_2$ | 3 | 4 | 8 |
| $V_3$ | 1 | 1 | 3 |

For $V_1$ transfer three disks on four pegs in five moves and take the first four moves of a three-peg transfer on the remaining three disks. Every virtual disk moves at most twice. The gains sum to 26, precisely $2\cdot40-54$.

Erase all shared disks on both sides for a capacity estimate. With $h_L,h_R$ virtual disks, set
$$
 d_L=20-h_L-x,\qquad d_R=20-h_R-y.
$$
Both are nonnegative. Since $h_L+h_R=10$, the first score bound implies
$$
 2(d_L+d_R)+e_L+e_R\le5. \tag{3}
$$

## 2. At least three shared disks

Assume $z\ge3$. If $f_1,f_2$ have the same owner, keep that arm intact, erase the shared disks on the other and insert $V_1,V_2$ there. The gain $23+z$ suffices. Hence take owners left, right in that order. Let $o$ own $f_3$, choosing left when missing. The capacities and gains are

| $o$ | $x+d_L$ | $y+d_R$ | left gain | right gain |
|---|---:|---:|---:|---:|
| L | 17 | 13 | 8 | 18 |
| R | 16 | 14 | 11 | 15 |

Let $A$ be the shared disks smaller than $f_1$. When $o=L$, let $B$ be the shared disks between $f_1$ and $f_2$. When $o=R$, take $B$ empty. Let $C$ contain the rest. Write $a,b,c$ for their sizes. Erasing only $A$ on the right and using $V_1$ there earns at least $15+a+4(z-a)$ over the baseline $4m-80$. Hence
$$
 4z\le10+3a,\qquad a\ge1. \tag{4}
$$

Let $S$ be the maximum number of disks from $A$ that can be retained and gathered on peg 1 using the four common pegs in backwards preparation on the left, with each selected disk moving at most three times including its original left moves. Any singleton works. Then
$$
 d_L\ge S,\qquad d_L+d_R\ge S+\mathbf 1_{b>0}+c. \tag{5}
$$

* For $o=L$, keep the selected disks and all of $C$ on the left, deleting $B$ and unselected members of $A$. The disks of $C$ exceed $f_2$ and do not obstruct $V_2$. On the right retain one member of $B$ if possible, moving it to peg 2 in at most one move on pegs 2–4 before $V_3,V_1$. Delete the other shared disks on the right. This gives $d_L\ge S+c$, $d_R\ge\mathbf 1_{b>0}$.
* For $o=R$, keep just the selected shared disks on the left before $V_3,V_2$. Keep all of $C$ on the right before $V_1$. This gives $d_R\ge c$.

A pair $i<j$ in $A$ is **blocked** if $i$ moves twice on the left, $j$ starts at $J\ne1$ and $i$ starts on 1 or $J$. Every other pair can be gathered within the cap. If $j$ is on 1, move $i$ if needed. Otherwise move $j$ first if possible. If $i$ obstructs this move, move it aside and back, which is affordable since it moves once on the left.

If $S=1$ every pair is blocked. Thus for $a\ge2$ the starts in rank order are $(I,J,J,\ldots)$ with $I=1$ or $J$ and $J\in\{2,3,4\}$. All but the last disk move once on the right. Also, any triple with no blocked pair can be gathered. If the largest starts on 1, gather the other pair. Otherwise leave the largest of the two smaller disks present on each occupied spare peg there. Move the remaining smaller disks in increasing rank to distinct free spare pegs. Each moved disk was on the source, on 1 or atop another on a spare, hence has an obstructed larger partner and must move only once on the left. It can afford two preparation moves. Move the largest to 1 and then the other two in decreasing rank. Consequently $a\ge3$ and $S\le2$ imply a blocked pair exists.

### If $a\ge3$

The labels refer to the exclusions in section 4.

* If $d_R=0$ and $d_L=1$, the first two disks of $A$ move once on the right and $e_R\le3$. Apply Q.
* If $d_R=0$ and $d_L=2$, use any blocked pair and $e_R\le1$. Apply P.
* Otherwise (3) and (5) give $d_L=d_R=1$, $S=1$ and $e_L+e_R\le1$. Use the first three members of $A$. Apply T for $o=R$. For $o=L$ use U when $I=J$ and V when $I=1$.

### If $a=1$ or $2$

There is at least one other shared disk. Thus $d_L+d_R=2$, $S=1$ and $e_L+e_R\le1$.

* If $b=0$, (5) forces $c=1$, $a=2$. For $o=L$ we have $d_R=0$ and apply P. For $o=R$ gather $A$ on the left at cost at most three, erase $C$ there and erase $A$ on the right. The erased letters pay for the gathering, so the full gain 26 suffices.
* If $b>0$, then $o=L$, $c=0$, $d_L=d_R=1$, $x=16$, $y=12$ and (4) gives $b\le2$. Erase the $M$ right letters of $A$ and gather $B$ on peg 2 in at most $2b-1$ moves before $V_3,V_1$. By (2),
$$
 B_R\ge4(y+b)-40+18+M-(2b-1),\quad B_L\ge2(x+z).
$$
Their sum proves (1) if $M\ge2a-1$. Since $M\ge a$, only $a=M=2$ remains. Use both members of $A$ and any one of $B$ in test B.

## 3. Exactly two shared disks

The [strict suffix argument](replay-detour.md) gives a later manuscript alternative to test S for this entire case, at all indices. The original finite check follows.

Here we invoke [section 2 of the two-shared-disk manuscript](two-shared.md#2-location-of-the-remaining-pair). Its free suffix bound is available in the unrestricted replay formulation by `Support.suffix` and the three through five peg prices. For a tower arm on $q$ pegs the required score $4n-K_q(0)-(q-1)$ also follows from [`tower_clip`](../../lean/HanoiTowerClip.lean). Indeed the replay moves $n$ disks and saves at least $(H_q(n)-2q+3)/4$ letters. The sharp lower-peg result and the slope-two line give the claimed bound for $n\ge q-1$ and keeping the arm suffices below that. No upper limit on replay size is needed in these applications. The reduction itself is a separate proof obligation for a fully formal result.

The reduction leaves owners L,R,L and $f_1<i<j<f_2$, with $i,j$ starting on peg 2 and on peg 3 or 4, respectively. Both move once on the left. Erase the two left letters and plant $V_2$. Gather them on peg 2 on the right in three moves before $V_3,V_1$. Thus
$$
 B_L\ge4x-30,\qquad B_R\ge4y-17.
$$
The sum is $4m-55$. Failure of (1) forces equality in both bounds, so $2(x+2)+e_L\le4x-30$. Hence $x\ge17$. But $x\le17$ by the virtual capacity. Thus $x=17$ and $e_L=0$. This is test S.

## 4. The 43 exclusions

Project the indicated arm onto all of its exclusive disks and the shared disks in that row only. A list of caps limits their move counts individually in increasing rank. The variable $y_0$ is 13 for $o=L$ and 14 for $o=R$. In all rows $J=2,3,4$ and $I=1$ or $J$ when used. A star means any of 2,3,4. S has its own start masks.

| Test | Arm | $o$ | Exclusives | Three-move limit | Starts | Caps | Cases |
|---|---|---|---:|---:|---|---|---:|
| P | R | either | $y_0$ | 1 | $A:(I,J)$ | 1,2 | 12 |
| Q | R | either | $y_0$ | 3 | $A:(I,J)$ | 1,1 | 12 |
| T | R | R | 13 | 1 | $A:(I,J,J)$ | 1,1,2 | 6 |
| U | R | L | 12 | 1 | $A:(J,J,J)$ | 1,1,2 | 3 |
| V | L | L | 16 | 1 | $A:(1,J,J)$ | 2,2,2 | 3 |
| B | R | L | 12 | 1 | $A:(I,J), B:(*)$ | 1,1,2 | 6 |
| S | L | L | 17 | 0 | between $f_1,f_2$ on $(2,3\text{ or }4)$ | 1,1 | 1 |

Use the [free-slot recursion](free-slots.md#3-exhausting-the-finite-premise). Peg 0 is private. Process disks in increasing rank. The stage counts thresholds crossed. A selected shared disk must be placed in the indicated interval. Before the first threshold only private exclusives may start. Crossing an owned threshold places the first exclusive on its peg and permits later starts there. Crossing an opponent's threshold removes its peg from every slot for all larger disks. Peg 4 is allowed as an extra start after the third threshold. The third threshold may be absent, so the search may also finish before crossing it. These relaxations preserve every actual projected path.

Insert one to three moves in nondecreasing slot order, splitting slots at moves and removing the occupied peg between moves. Decrease the three-move allowance only for a three-move exclusive. Drop unusable slots and merge adjacent nested ones. For any partition into consecutive blocks, if each block uses at most four pegs, sum the capacities 0, 1, 4, 10 for blocks using at most one, two, three, four pegs respectively. A sum below the remaining count excludes the state. Cached failures compare the entire slot word, the exact remaining count, stage, next shared disk and residual allowance. Each case has a fresh cache.

[The C program](../../checks/six-price-zero.c) first verifies a feasible control, then excludes all 43 rows after 517,935,520 state expansions. For `FiveCap` and the smaller capacities run the [two independent capacity searches](free-slots.md). The 43 further tests use one implementation. From the root with a C compiler supporting GCC builtins, run

~~~sh
cc -O3 checks/six-price-zero.c -o six-price-zero
./six-price-zero
~~~

On Windows with Lean installed use `leanc -O3 -o checks/price0.exe checks/six-price-zero.c` and run `.\checks\price0.exe`. A successful run prints `Tested 43 cases, 517935520 expansions` and exits with status zero.
