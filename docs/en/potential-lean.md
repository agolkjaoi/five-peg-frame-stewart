# A static potential proof of weight doubling in Lean

[日本語](../potential-lean.md) · [Main proof](../../lean/HanoiPotential.lean) · [Exact minima](../../lean/HanoiPotentialExact.lean)

For all $p\ge 3$ and $n\ge 0$, the two theorems in `Hanoi.Replay.AllPegWitness.Potential` give attaining legal paths and lower bounds on every competing path.

$$
H_p(n)=F_p(n),\qquad
\Gamma_p(n)=
\begin{cases}
n & n<p-1,\\
(F_p(n)+2p-1)/4 & n\ge p-1.
\end{cases}
$$

## Read the direction of the inequalities first

Fix $v=2^t$. Assume $vn\le m+B_s$ for essential paths on each $s\le p$, where $B_s$ is `cap t s`. Write $A_s$ for `cap (t+1) s`. The word $W$ records the unordered pair of pegs used at each move. A partition $U$ specifies contiguous intervals, local peg sets, and shared boundary sets. Its correction $c(W,U)$ sums the interval prices minus their lengths and subtracts $A_{|D|}$ once per internal boundary $D$.

Take an optimal partition of $W$, breaking ties by the least $\sum_i 3^{|S_i|}$. Delete the moves of the smallest disk, retaining the boundaries and the peg sets. Empty intervals are allowed. The induced partition $U'$ of $W'$ gives

$$
\Phi(W')\ \le\ |W'|+c(W',U')
\ \le\ |W|+c(W,U)-2v
\ =\ \Phi(W)-2v.
$$

[`phi_drop`](../../lean/HanoiPotential.lean) combines `minimal` and `Solid.project` in that order. The new partition need not attain the minimum.

## How to find the two payments

1. [`optimum`](../../lean/HanoiPotentialMin.lean) gives a covered letter in every block on at least two pegs. Otherwise a gap either omits the same peg on both sides, allowing a smaller board, or omits two distinct pegs, allowing a split. Both choices lower the rank without increasing the price.
2. [`Solid.carry`](../../lean/HanoiPotentialMin.lean) shows that a peg occupied by a stationary smallest disk belongs to the left interface if and only if it belongs to the right interface. The empty exterior boundaries therefore give a free starting peg at the first active interval and a free ending peg at the last.
3. [`project_center`](../../lean/HanoiPotentialCut.lean) uses the prepared replay inequality at each covered letter. If all those letters disappear, the old double count of one deleted letter accounts for the gap in the new word.
4. [`Solid.project`](../../lean/HanoiPotential.lean) takes one payment of $v$ at each end, including when both payments occur in one interval. Induction on disk count gives $2vn\le\Phi(W)\le |W|+A_p$.

[HanoiPotentialFormula](../../lean/HanoiPotentialFormula.lean) separately verifies the interpretation of the upper-bound certificates. The maximum prepared gain is attained (`gain_attained`). For a proper block on at least two pegs, a bound must hold at every covered letter, or at one eligible gap when there are no covered letters (`block_formula`). This is the maximum over letters and the minimum over gaps. The one-peg rule is handled in `proper_price`. Allowing full interfaces gives the same attained minimum (`phi_formula`).

## Verification with Lean 4.19.0

```sh
lake build HanoiPotentialExact HanoiPotentialFormula
lake env lean checks/CheckPotential.lean
lake env lean --run checks/ReplayPotentialKernel.lean
```

The doubling proof imports the shared replay lemmas, split arithmetic and attaining constructions. It does not import the old doubling module. The final step imports the original definition and specification of $F_p$ from [HanoiAllExact](../../lean/HanoiAllExact.lean). [Kernel replay](../../checks/ReplayPotentialKernel.lean) checks the transitive proof dependencies over Init and Std and rejects the old doubling theorem, boundary-payment argument and exactness results.
