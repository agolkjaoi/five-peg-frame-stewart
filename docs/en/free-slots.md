# Six pegs through 70 disks from a five-peg test on 21 disks

[日本語](../free-slots.md) · [Lean statements](../../lean/HanoiSlotCapacity.lean) · [Search A](../../checks/free-slots.c) · [Search B](../../checks/free-slots-alt.c) · [Witnesses and small cases](../../checks/verify-free-slots.py)

**The six-peg Frame–Stewart transfer is optimal through 70 disks.** The existing Lean theorem `optimal_through_cubic` covers the first 35. For $0\le e\le35$ we obtain
$$
 \Gamma_6(35+e)=55+4e,\qquad H_6(35+e)=209+16e.
$$
Here $\Gamma$ minimizes the number of moves needed to move every disk at least once, with both endpoints free. $H$ minimizes the cost of transferring a tower. At 70 disks these costs are **195 and 769**. The [Lean argument using all positive replay prices](replay-switch.md) extends both results to every size, including the earlier [tower extension through 72](six-through-72.md).

**Verification.** [`FreeSlots.five`, `six_cell` and `six_through_70`](../../lean/HanoiFreeConclusion.lean) give the exclusion and its six-peg consequences in Lean. The five-peg certificate check uses `native_decide`. The two exhaustive C searches remain independent checks. The [all-size five-peg theorem](five-exact.md) is independent of this computation.

### How the certificate works

1. From a legal path, [trace the smallest disk](../../lean/HanoiFreeTrace.lean). Splitting the time intervals at its moves produces [a shorter problem](../../lean/HanoiFreeSlots.lean) with that disk's current peg unavailable. [Lean enumerates](../../lean/HanoiFreeChildren.lean) all starting pegs, moves and timings with one to three moves. This direction of the reduction suffices for an upper bound on the number of disks.
2. For each child Lean tries a [bound by consecutive blocks](../../lean/HanoiFreeBlocks.lean). Otherwise it checks that its slots fit, in order, in a representative one layer lower. A hint proposes the representative, a renaming of pegs and a possible time reversal. [The checker](../../lean/HanoiFreeTransport.lean) verifies the renaming and every inclusion. It also checks the root and the last layer. It never assumes that the generator found all children.
3. [`four`](../../lean/HanoiFreeFour.lean) proves the four-peg bound of 10 by kernel reduction. [`five_of_certificate`](../../lean/HanoiFreeCertificate.lean) proves the implication from that bound and a successful check of **any** input string. The [stored data](../../data/free-slots-cover.txt) give 17,777 five-peg representatives. Only [`checked_five`](../../lean/HanoiFreeFiveCheck.lean) uses native evaluation, which adds trust in Lean's compiler via `Lean.ofReduceBool`. No C executable is called by the proof.

To use the stored data, run `lake build HanoiFreeConclusion` followed by `lake env lean checks/CheckFreeSlots.lean`. The latter prints the dependencies of the logical implication and the evaluated result separately. To reproduce the certificate independently, compile [the optional generator](../../checks/free-slots-cover.c) with `cc -O3 checks/free-slots-cover.c -o cover` and run `./cover > cover.txt`.

## 1. Why test 21 disks on five pegs?

`FiveCap` states that **there is no legal path on five pegs and 21 disks in which each disk moves one to three times**, regardless of the starting board. In any five-peg path at most 20 disks have these frequencies. Otherwise keep any 21 of them, deleting all other disks and their moves. The surviving moves stay legal and their counts are unchanged.

Now consider an essential path on six pegs and let $w_j$ count disks moving exactly $j$ times. Omit each peg in turn and keep the disks moving one to three times that never visit it. A disk moving $j$ times visits at most $j+1$ pegs. The six projections thus give
$$
 V=4w_1+3w_2+2w_3\le6\cdot20=120.
$$
Two single-move disks cannot use the same unordered pair of pegs. The smaller would always obstruct one endpoint of the larger disk's move. Hence $S=w_1\le\binom62=15$. The total savings below four moves per disk satisfy
$$
 3(3w_1+2w_2+w_3)=2V+S-w_3\le255.
$$
This gives $\Gamma_6(n)\ge4n-85$. At $35+e$ disks [`offset_upper`](../../lean/HanoiEssentialShadows.lean) attains $55+4e$ throughout the interval. Section 2 gives $H_6(35+e)\ge4(55+4e)-11=209+16e$, the cost attained by the FS plan.

In general put $E_p=\binom p2,\ J_p=\binom{p+1}3$. For $p\ge5$, if at most $J_{p-1}$ disks move one to three times on $p-1$ pegs, then
$$
 (p-3)(3w_1+2w_2+w_3)
 \le 2pJ_{p-1}+(p-5)E_p=(p-3)(2J_p+E_p).
$$
Twice the omission count plus $p-5$ times the single count gives the desired coefficients for one and two moves, and an excess of $p-5$ for three. Thus $\Gamma_p(n)\ge4n-2J_p-E_p$. Under this hypothesis `fourth_cell` gives both exact costs from $J_p$ through $\binom{p+2}4$. The hypothesis for general peg counts is open.

## 2. From essential paths to tower distance at the same size

[`same_size`](../../lean/HanoiTowerClip.lean) proves unconditionally for all $p\ge3$ and all $n$ that
$$
 H_p(n)\ge4\Gamma_p(n)-2p+1.
$$
Start with any path of length $w$ from a complete tower that moves every disk. Record its unordered peg pairs. We prove by induction on the peg count that a subsequence can be played on all $n$ disks with free endpoints and reassigned directions and ranks, in $v$ moves with
$$
 4(w-v)\ge H_p(n)-(2p-3).
$$

1. Stop just after the largest disk first moves from $P$ to $X$. Immediately before it moves, all smaller disks are off both pegs. Number disks $1,\ldots,n$ from smallest to largest. For each occupied parking peg take the largest rank that has ever visited it so far. Let $r$ be the least of these maxima and $C$ a peg attaining it.
2. Delete the $s$ moves before the first departure of disk $r$. Its departure requires an evacuation of the first $r-1$ disks, so $2s+1\ge H_p(r)$. Disks of rank at least $r$ were still on $P$ throughout the deleted prefix.
3. Every disk of rank at most $r$ moves in the remaining part. If a smaller one stayed fixed there, its final peg would have had a visitor of rank at least $r$ arriving after the cut. The stationary disk would prevent that arrival.
4. The $k=n-r$ larger disks avoid $C$. Their projection starts from a tower on $p-1$ pegs. Apply induction to that word. Reinsert the chosen pairs at their original times, retaining the lower disks' actual moves after the cut. The lower disks clear both endpoints at each chosen time. No upper disk can obstruct a lower move.
5. The prefix savings and those on the upper projection give
$$
 4(w-v)\ge 2H_p(r)-2+H_{p-1}(k)-(2(p-1)-3)
          \ge H_p(n)-(2p-3).
$$
The last step uses an actual split transfer with the true distances. At three pegs the upper projection on two pegs forces $k=1$ and has price one. The cases of zero and one disk are immediate.

A shortest evacuation followed by the bottom move gives $2w\le H_p(n)+1$. Substituting $v\ge\Gamma_p(n)$ proves the inequality.

## 3. Exhausting the finite premise

Specify the smaller disks' moves first. The remaining disks have a list $W=(A_1,\ldots,A_l)$ of available peg sets in chronological order. Each slot permits any number of moves with both endpoints in its set. A stationary disk may be on an unavailable peg. Start with a single slot containing all pegs.

### Recursion

Zero remaining disks succeeds. Otherwise choose the smallest remaining disk's move count $k=1,2,3$, initial peg $x_0$, destinations $x_1,\ldots,x_k$ and slot numbers $i_1\le\cdots\le i_k$. Both endpoints of move $j$ must be distinct members of $A_{i_j}$. Several moves may occur in the same slot.

Split slots at these moves and remove the disk's current position from the set in each resulting segment. For example, moving $0\to1\to2$ in a single five-peg slot leaves the ordered slots
$$
 \{1,2,3,4\},\quad \{0,2,3,4\},\quad \{0,1,3,4\}.
$$
Recurse on the other disks. Projection of every legal path yields such a child. Conversely reinsert the smallest disk's moves into a child path. Larger disks cannot block those moves and their own moves avoid the occupied peg. This proves equivalence.

### Reductions

* A slot with fewer than two pegs permits no moves. If two adjacent slots are nested, merge their moves in order into the larger set. Conversely one may insert an empty slot.
* Renaming pegs and reversing time preserve feasibility because both endpoints are free.
* Partition the slots into consecutive blocks. If their union within a block uses $q<p$ pegs, all disks moving in that block can be projected onto those $q$ pegs. Each starts there at its first source, remains there and ends there. Their individual counts within the block are between one and three. Bound their number by the previously established capacity for $q$ pegs. If the sum of the block bounds falls below the requested count, reject. Double counting disks in different blocks is safe.
* Cache only excluded states. Exclusion also applies to higher requests for the same word by deletion. Compare lengths and all bytes on a hash hit. Overwriting a colliding entry merely costs recomputation.

The implementations share this argument. A builds the new word incrementally, refining peg classes by incidence. B enumerates tuples of move times, reconstructs slots backwards and sorts bit strings of peg incidence. Each disk adds at most three slots, so $1+3\cdot21=64$ slots suffice.

| Pegs | Witness size | Excluded size | Expansions A | Expansions B |
|---:|---:|---:|---:|---:|
|2|1|2|1|1|
|3|4|5|4|4|
|4|10|11|226|240|
|5|20|21|1,334,198|1,358,713|

For the witnesses, start with $E_p$ disks in a tower. Peel off groups of $p-1,p-2,\ldots,2$ disks to distinct destinations. With $q$ pegs move $q-1$ disks by parking the top $q-2$ on separate pegs, moving the bottom and stacking in reverse order. Move the last disk to the remaining empty peg. Reverse the whole path to gather the $E_p$ disks. Freeze that tower and repeat with larger disks on the other $p-1$ pegs. This moves each of $J_p=E_p+J_{p-1}$ disks once or twice, giving 20 disks in 30 moves on five pegs.

## 4. The earlier reduction at 71 disks

[Level 5](replay-switch.md) yields $\Gamma_6(71)=203$. The tower value $H_6(71)=801$ also follows independently. The following restrictions show how far the original counting argument went for a hypothetical path of length $d\le202$.

* Every disk moves one to seven times. Deleting one with at least eight moves would leave a path on 70 disks of length at most 194.
* Write $X=\sum_{j>4}(j-4)w_j$. Keeping every term of the count in Section 1 gives
$$
 3(d-199)=(15-S)+2(120-V)+w_3+3X.
$$
The right side is a sum of nonnegative terms at most nine in total. In particular $X\le3$. See `six_slack` and `six_first`.

**The frequency cap alone cannot work.** There is a legal 203-move path on 71 disks with $(w_1,w_2,w_4,w_6)=(15,20,34,2)$. To gather the first 36 disks, reverse the following procedure. Move groups of 15, 10, 7 and 3 disks with six, five, four and three pegs, then move one last disk. Split the seven-disk tower into four and three. Use splits of two and two going out and one and three coming back for the four-disk tower. This distributes moves across different disks. Gather the remaining groups of 20, 10, 4 and 1 on five, four, three and two pegs. The checker replays all 203 moves. The example has $X=4$, just outside the bound above.

### From 77 candidate profiles to 50

The [pair and triple count](../../lean/HanoiShortTrips.lean) bounds the number of disks moving once or twice by 35. Define nonnegative integers
$$
 x=15-w_1,\qquad h=35-w_1-w_2,\qquad a=85-3w_1-2w_2-w_3.
$$
Then $d=199+a+X$, $120-V=2a-x-h$ and $w_3=x+2h-a$, so $x+h\le2a$ and $a\le x+2h$. With $u=w_5,\ v=w_6,\ w=w_7$ we have $a+u+2v+3w\le3$. Enumerate the tuples
$$
 (w_1,\ldots,w_7)=(15-x,\ 20+x-h,\ x+2h-a,\ 36+a-x-h-u-v-w,\ u,\ v,\ w).
$$

| Length | 199 | 200 | 201 | 202 |
|---|---:|---:|---:|---:|
| Candidate profiles | 1 | 6 | 20 | 50 |

All 77 profiles satisfy $33\le w_4\le37$. Any shorter path can be extended to exactly 202 moves by moving the smallest disk at the end. The terminal board is free. If the extended path had a disk with eight or more moves, deletion would again contradict the 70-disk bound. Thus **only the 50 profiles at length 202 need to be excluded**. See `six_profiles`, `tight_count` and `six_first` for the implications and list lengths. Python also compares the lists against direct enumeration. The later lower bound of 203 rules out all 77 profiles at once.

### Further levels

In general let $T_{p,L}=\binom{L+p-3}{p-2}$ and $\lambda=2^{L-2}$. For $L\ge4$ and $T_{p,L}<n\le T_{p,L+1}$ test that paths with every frequency between one and $\lambda-1$ cost at least $(F_p(n)+2p-1)/4$. If a disk moves at least $\lambda$ times, deletion and induction pay the required increment. `optimal_of_tests` derives FS optimality from all such tests. Each level is finite and there are infinitely many levels. For $n=70+e$, `six_next` assumes the budget $195+8j$ on $70+j$ disks moving one to seven times for each $1\le j\le e\le56$. The level 5 replay price proves this lower bound on the entire interval.

## 5. Reproduction

Run from the repository root with GCC or Clang and Python 3.10 or later. On Windows one can use `leanc` in place of `cc` and append `.exe` to the executable names.

~~~sh
cc -O3 -o checks/free-slots checks/free-slots.c
cc -O3 -o checks/free-slots-alt checks/free-slots-alt.c
./checks/free-slots
./checks/free-slots-alt
python checks/verify-free-slots.py
lake build
lake env lean checks/CheckSlotCapacity.lean
lake env lean checks/CheckFreeSlots.lean
lake env lean --run checks/ReplayFiveKernel.lean general
~~~

The Python checks include the witnesses and 756 comparisons of unpruned slot recursion against labelled-board search on three pegs. `CheckSlotCapacity.lean` shows the reduction assuming `FiveCap`. `CheckFreeSlots.lean` shows the theorems after the certificate discharges that premise.
