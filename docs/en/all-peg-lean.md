# Tower transfers and essential paths for every peg count

[日本語](../all-peg-lean.md) · [Final theorems](../../lean/HanoiAllExact.lean) · [Statements and axioms](../../checks/CheckAllExact.lean) · [Kernel replay](../../checks/ReplayAllKernel.lean)

## The two minima

Fix $p\ge3$ pegs and $n\ge0$ disks. Write $H_p(n)$ for the minimum cost of moving a tower between two prescribed distinct pegs. Write $\Gamma_p(n)$ for the minimum length of a legal path that moves every disk at least once, with both endpoints free. The Lean results are

$$
H_p(n)=F_p(n),\qquad
\Gamma_p(n)=
\begin{cases}
n & n<p-1,\\
(F_p(n)+2p-1)/4 & n\ge p-1.
\end{cases}
$$

In [HanoiAllExact](../../lean/HanoiAllExact.lean), `Hanoi.frame_stewart_exact` and `Hanoi.grosu_exact` each assert existence of a legal path attaining the cost and a lower bound on every competing path. The second theorem multiplies the large-case equality by four to avoid rounded division.

## Checking the statement

1. In [HanoiEvacuation](../../lean/HanoiEvacuation.lean), `Board n p` assigns a peg to every disk. Disk indices increase with size, so the assignment determines the order on each peg. `Legal` requires distinct source and destination pegs with all smaller disks off both. `place` changes just that disk. `LegalPath` and `run` apply these rules in order.
2. [Visits](../../lean/HanoiEssential.lean) means that a disk occurs in the move list. It may return to its original peg. The transfer theorem prescribes only the two endpoint towers.
3. [Plan](../../lean/HanoiPropagation.lean) defines costs of recursive splits, indexed by $i=p-3$. The definition of `frameStewart p n` minimizes these costs independently of tower distances. `frameStewart_recurrence` and `FrameStewartRecurrence.unique` establish the following recurrence and its uniqueness on $p\ge3$.

$$
F_3(n)=2^n-1,\qquad F_p(0)=0,\qquad
F_p(n)=\min_{1\le k\le n}\bigl(2F_p(n-k)+F_{p-1}(k)\bigr)
\quad(p\ge4,\ n>0).
$$

The last clause is expressed as an inequality for every split together with existence of a split attaining equality. The group of $k$ larger disks must be nonempty. The smaller group may be empty.

## The induction

For every legal path of length $m$ moving all $n$ disks on $a$ pegs, the proof establishes the following bound simultaneously for all $a,n$, at weights $v=2^t$.

$$
vn\le m+K_t(a),\qquad
K_0(a)=K_t(0)=0,\qquad
K_{t+1}(a+1)=K_{t+1}(a)+2K_t(a+1)+a.
$$

Here $K_t(a)$ is [cap](../../lean/HanoiAllPegWitness.lean). For $t=0$ count one move per disk. The main step, [upgrade](../../lean/HanoiIntervalUpgrade.lean), doubles the weight from $v$ to $2v$.

For instance, $K_1(5)=10,\ K_2(5)=50,\ K_3(5)=190$. For 27 disks the first four slopes $1,2,4,8$ give $m\ge\max(27,44,58,26)=58$. The slope four bound is sharp and yields $H_5(27)=4\cdot58-9=223$.

### Recording and projecting paths

[Reads](../../lean/HanoiReplayGates.lean) records the pair of pegs used by each move and allows observations of empty sets of pegs between moves. When we remove the smallest disk, we know it avoided both endpoints of each surviving move at the time of that move. [Walk](../../lean/HanoiIntervalWalk.lean) records this relation. Every remaining disk still moves at least once.

To evaluate one side of an interval, allow any preliminary word on a shared boundary set $D$. Select a subsequence of that preliminary word followed by the side word, retaining the original order. For every legal replay of length $\ell$ moving all $r$ of its disks on such a subsequence, [Limit](../../lean/HanoiAllPegWitness.lean) requires $vr-\ell\le b$. This freedom lets a new interval that fits entirely in a neighbor's shared pegs become part of its preliminary word.

### Splitting an interval or projecting a disk

An interval has a peg set $S$ with left and right boundaries $L,R\subseteq S$. At each end choose a segment avoiding a peg outside the corresponding boundary. Cut in the middle segment and read the left side forwards and the right side backwards. [Window](../../lean/HanoiIntervalWindow.lean) controls the sum of the two `Limit` bounds at **every** such cut. A cut sharing one actual move must have sum at most $u$. A cut between moves permits $u+1$. Removing a shared move can turn the first kind of cut into the second, which explains the extra unit.

Each [Bag](../../lean/HanoiIntervalBag.lean) costs $K_{t+1}(|S|)-2K_t(|S|)+u$. Add these costs and subtract $K_{t+1}(|D|)$ once for each shared boundary $D$. Denote the resulting cost by $c$. Corrections can be negative, so the proof uses integers. The rank is the sum of $3^{|S|}$ over intervals.

- **Split if possible.** The two parts must omit distinct pegs outside their respective boundaries and the two bounds must sum to at most $u+1$. [Divide.reduce](../../lean/HanoiIntervalChain.lean) replaces a width $s$ interval by two of width $s-1$. Accounting for their shared boundary of width $s-2$ makes the cost nonincreasing. Even when a neighbor absorbs a part, rank decreases since $2\cdot3^{s-1}<3^s$.
- **Otherwise project.** [Bag.project](../../lean/HanoiIntervalBag.lean) removes the smallest disk. At each boundary assign $v$ if that disk occupies a shared peg and zero otherwise. Call the two values $l,r$. The number of removed moves plus the drop in cost is at least $|l-r|$, and also at least $2v-l-r$ if the disk moved in the interval. At an internal boundary the two values coincide, so [Pays.join](../../lean/HanoiIntervalChain.lean) preserves the same bounds on concatenation. The outermost boundaries are empty and the disk moves somewhere, giving at least $2v$ over the chain.

[chain_bound](../../lean/HanoiIntervalUpgrade.lean) inducts first on disk count and then on rank to get $2vn\le m+c$. Initially take one interval on all pegs with $u=2K_t(p)$, so $c=K_{t+1}(p)$. This closes the doubling step without any peg-specific search or certificate.

### Returning to the minima

[lines and cell_bound](../../lean/HanoiAllPegWitness.lean) translate the bounds at each slope into the matching split costs. [same_size](../../lean/HanoiTowerClip.lean) gives $4\Gamma_p(n)\le H_p(n)+2p-1$. Split plans provide the upper bound on $H_p(n)$. For $n\ge p-1$ the sharp lower bound closes the chain

$$
F_p(n)+2p-1\le4\Gamma_p(n)\le H_p(n)+2p-1\le F_p(n)+2p-1.
$$

`tower` and `gamma` cover the initial levels and the empty tower as well. The argument `Upgrade` of these intermediate results is supplied by the theorem `upgrade`. The final statements require no replay inequality or lower-peg optimality hypothesis.

## Reproduction

With Lean 4.19.0, run from the root of the repository or the extracted verification archive.

~~~sh
lake build HanoiAllExact
lake env lean checks/CheckAllExact.lean
lake env lean --run checks/ReplayAllKernel.lean
~~~

The last command rechecks 879 declarations for the doubling step, recurrence, uniqueness and both minima over a fresh environment containing `Init` and `Std`. The two exactness theorems use only `propext`, `Classical.choice` and `Quot.sound`. Run `lake env lean checks/CheckAllPegWitness.lean` to inspect axioms of intermediate lemmas.

The formalization replaces the manuscript's timed records by simultaneous bounds over cuts and preliminary words on shared pegs. The kernel checks the Lean statements and their proofs. Individual claims from the original manuscript may require separate review. Independent assessment of the model and argument is welcome.
