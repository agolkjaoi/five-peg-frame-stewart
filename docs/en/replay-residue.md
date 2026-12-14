# Which pairs survive every erasure?

[日本語](../replay-residue.md) · [Replay reduction](general-replay-finite.md) · [Virtual towers](../../lean/HanoiReplayVirtual.lean) · [At most one shared disk](../../lean/HanoiReplayOwnership.lean) · [Residual tests](../../lean/HanoiReplayResidue.lean)

**Status.** The five-peg theorem implies the six-peg replay inequality unconditionally at every slope when at most one disk moves on both arms. The general version for $p\ge5$ uses the prices through the same index on one fewer peg. Sections 1–4 give Lean-checked implications, including necessary conditions for failures at larger overlaps. The [first six-peg index](six-price-zero.md) has a computer-assisted manuscript argument. Higher indices remain open.

## 1. Inserting a tower

Two paths $U,V$ on $m$ disks start at one board. The left avoids peg $P$ and the right avoids a different peg $Q$. Every disk moves on at least one arm. Call the $d=p-2$ pegs other than $P,Q$ common pegs. A shared disk moves on both arms.

Put $\mu=2^{t+1},\ \lambda=2\mu$ for $t\ge0$. The score $B_\mu$ adds to the word length the best value of $\mu j$ minus the replay length among subsequences played legally on $j$ disks, moving every disk. We seek

$$
 B_\mu(U)+B_\mu(V)+K_{p-1}(t+1)+p-2\ \ge\ \lambda m.
$$

In the [notation of the finite reduction](general-replay-finite.md), write $N_h=K_h(t+1)$ for the gain still needed when $h$ common pegs remain. Take $N_0=N_1=0,\ N_2=\lambda-1$.

Choose some active disks to retain on an arm, erasing every move of any other disk. Let $T$ be the remaining common pegs. Let $r$ be the smallest retained disk initially on $T$, or infinity if none exists.

**If every retained move touching $A\in T$ is by a disk smaller than $r$, we may insert a virtual tower on $A$.** Give its disks consecutive ranks immediately below $r$ and leave them stationary during the real path.

Construct the preparation backwards from the initial board. For $h=|T|\ge3$ move a tower of height $T_{h,t+3}=\binom{h+t}{h-2}$ through the first departure of its bottom. A Frame–Stewart construction gives a gain, measured as $\lambda$ times the added count minus the preparation length, of at least $N_h-N_{h-1}$. For two pegs use one disk and one move. Only the constructive upper bound on the transfer cost enters here.

Remove $A$ and repeat. The backwards preparations run in reverse order of selection. Later selections avoid $A$ and preserve the positions of the small disks that would obstruct the earlier tower. `Virtual.insert` and `Virtual.plant` preserve the original word and the relevant rank conditions.

## 2. Where to put one shared disk

When the active sets are disjoint, consider the smallest disk initially on the remaining common pegs. If it moves only on the left, it blocks its peg on the right and provides a site for a right virtual tower. The same applies with the arms exchanged. If the pegs are empty, any of them works. Iterate until one peg remains.

If just one disk $s$ is shared, its peg initially carries no smaller disk. A smaller disk would have had to move on both arms before $s$ could move.

1. Consider only the common pegs initially free of disks smaller than $s$. Take the peg $A$ of the smallest disk other than $s$ there, using the peg of $s$ if no such disk exists.
2. Suppose that chosen disk is left-exclusive. Keep $s$ on the left and erase it on the right. In backwards time first put $s$ on $A$ on the left. At most one preparation move is needed and at least one right letter is erased.
3. Whenever $s$ is the smallest remaining resident, $A$ admits a right tower. The right threshold depends only on disks retained there. Otherwise the argument for disjoint active sets applies.

This is `at_most_one`. The overlap restriction concerns only the input pair. The replays can have arbitrary disk counts.

## 3. A necessary condition for any failure

Choose sets $X,Y$ of active disks to retain on the respective arms, independently. One may erase a disk on both arms. Let $M$ be the number of erased moves and put

$$
 C=\lambda(|X|+|Y|-m)+M.
$$

A disk kept twice earns $\lambda$ and a disk erased entirely costs $\lambda$. Each tower insertion reduces the remaining requirement. We can stop once $C\ge N_{|T|}$.

Consequently, **for every choice with $C\ge0$**, a failing pair has a subset $T$ of common pegs with all the following properties.

- $|T|\ge2$ and $C<N_{|T|}$.
- On each arm there is a retained disk starting on $T$. Let $r$ be the smallest such disk on this arm. Every peg of $T$ hosts some retained disk of rank at least $r$ at some time on this arm, including the endpoints. This is `Sweeps`.
- The smallest disk initially on $T$ in the **original** board is shared. If stationary on one arm, it would bar a sufficiently large visitor to its peg there.

`Obstructed` encodes these necessary conditions. `Remaining h t` restricts the price on $p=h+6$ pegs to the [previous move cap and size window](general-replay-finite.md), at least two shared disks, and `Obstructed`. By `exact_of_remaining`, proving `Remaining h t` for all $h,t$ would prove Frame–Stewart optimality. The contrapositive for one tower cell is `local_failure`.

## 4. Six pegs

There are four common pegs. With $z$ shared disks and no erasures, $C=\lambda z$. Since $N_3=\lambda(t+3)-1$, for $z\ge2$ the set $T$ must consist of all four pegs, with the possibility of just three if $z\le t+2$. Each arm must have an exclusive disk starting on a common peg, by keeping only the exclusive disks on that arm.

Take the smallest exclusive disk on each common peg that has one, in increasing order $f_1,f_2,\ldots$. Exchange the arms if necessary so that $f_1$ is right-exclusive.

**First index.** Let $a$ count the shared disks smaller than $f_1$. Erase those disks on the left and keep everything on the right. The fixed disk $f_1$ excludes its peg from $T$. If the erasures cost $M$ letters, then $M\ge a$ and `packet_bound` gives
$$
 \lambda(z-a)+M<N_3.
$$
At $t=0$ this yields $4z\le10+3a$. If $f_1,f_2$ are both right-exclusive, erasing every shared disk on the left excludes both pegs. By `two_guards` the erased letters would number less than $N_2=3$. Hence for $z\ge3$ the first two exclusive disks on distinct pegs have different owners.

| $z$ | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|
| Minimum $a$ from this inequality | 0 | 1 | 2 | 4 | 5 |
| Size of $T$ before erasures | 3 or 4 | 4 | 4 | 4 | 4 |

**All indices.** Suppose $f_1$ is smaller than every shared disk. Keep any one shared disk on the left, erasing all other shared disks there. Keep the full right arm. Since $C\ge\lambda>N_2$, at least three pegs must remain. The peg of $f_1$ is excluded, fixing $T$ to the other three pegs. The `Sweeps` condition must hold on these three pegs, also with the arms exchanged. In particular, on the arm where $f_2$ is stationary, retaining a single shared disk larger than $f_2$ would prevent the required visit to its peg. Thus **every shared disk lies strictly between $f_1$ and $f_2$**. These are `single_survivor` and `second_threshold`.

These results constrain auxiliary pairs. The theorem `six_remaining` for six-peg tower sizes 36–70 still needs both `Remaining 0 0` and `Remaining 0 1`. A [separate proof](free-slots.md) covers these sizes using two exhaustive searches.

[Two shared disks on different pegs](replay-split.md) gives additional manuscript constraints on move counts and disk order for one configuration. The [strict suffix manuscript](replay-detour.md) excludes this configuration at every index.

## 5. Dynamic programming for one input pair

The [Python checker](../../checks/verify-replay-residue.py) fixes an order for removing $k$ common pegs and a choice of arm for each tower. At six pegs this gives 249 possibilities over $0\le k\le3$. This section explains the algorithm separately from the Lean proof.

On either arm process disks in increasing rank. Number removals starting at 1. Write $s_j$ for the removal time of disk $j$'s original peg, using 0 for a private peg and $k$ if its peg remains. Write $u_j$ for the first step assigning a tower on this arm at a peg touched by $j$, using $k+1$ if none exists.

Track the largest $s$ among previously retained disks as $b$, initially 0. Keeping $j$ requires $\max(b,s_j)<u_j$. Otherwise a disk of rank at most $j$ would still start in the available set when the tower is inserted. If retained, update $b$ and add $\lambda$ minus the disk's move count. Erasing the disk leaves the state unchanged. Add the fixed total path length minus $\lambda m$ to the combined score and subtract $N_{d-k}$.

No peg from a set swept by both arms can be removed while the whole set remains. Conversely, if no further removal is possible, both arms sweep the residual set. Thus for fixed erasures removing as many pegs as possible minimizes the requirement.

On 292 small sampled pairs the optimum matched direct enumeration over all retained subsets and all $T$. Erasures sufficed for 291 pairs. On the remaining pair, a one-move preparation for a single shared disk improved the margin from $-14$ to zero. The checker reconstructs and verifies every move of the selected preparations. The sample does not exhaust the formal windows.

~~~sh
lake build
lake env lean checks/CheckGeneralReplay.lean
lake env lean --run checks/ReplayFiveKernel.lean general
python checks/verify-replay-residue.py
~~~
