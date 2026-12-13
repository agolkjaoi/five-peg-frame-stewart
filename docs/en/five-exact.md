# Reviewing the five-peg Lean proof

[日本語](../five-exact.md) · [Main statements](../../lean/HanoiReplayFiveExact.lean) · [Mathematical manuscript](grosu-replay.md)

## What to check first

The theorem `Hanoi.Replay.five_exact` quantifies over every natural number $n$ and every pair of **distinct** pegs $a,b$ among five. It constructs a legal transfer of length $F_5(n)$ and bounds every legal transfer between the same towers from below by $F_5(n)$. In particular the lower bound imposes no order of clearing, split or limit on the number of moves of any disk.

1. [Read the rules](../../lean/HanoiEvacuation.lean). A board assigns one peg to each disk, with smaller indices denoting smaller disks. The order on a peg is forced. The move $(d,q)$ changes exactly disk $d$, requires a different destination, and forbids smaller disks on either endpoint. `LegalPath` checks these conditions on the evolving board. The two constant boards in the theorem are towers.
2. [Check the cost definition](../../checks/CheckFivePeg.lean). The [four-peg](../../lean/HanoiFourPeg.lean) and [five-peg](../../lean/HanoiFivePeg.lean) split plans define the minimum recursively. The audit proves both attainment and comparison with every split. With $F_3(n)=2^n-1$, for $p=4,5$ the recurrence is

$$
F_p(0)=0,\qquad F_p(n)=\min_{1\le k\le n}\{2F_p(n-k)+F_{p-1}(k)\}\quad(n>0).
$$

3. [Read the second statement](../../lean/HanoiReplayFiveExact.lean). An essential path moves every disk at least once. Its starting board and endpoint are free, and a disk may return to its original peg. For $n\ge4$, `five_essential_exact` proves $4\Gamma_5(n)=F_5(n)+9$, including an attaining path. The related `five_grosu` also constructs a path starting with any specified peg empty and changing the position of every disk.

## Reproduce from the repository root

~~~sh
lake build HanoiReplayFiveExact
lake env lean checks/CheckFivePeg.lean
lake env lean --run checks/ReplayFiveKernel.lean
~~~

The toolchain is [Lean 4.19.0](../../lean-toolchain). The first command builds the proof and its dependencies. For all research modules use `lake build`. The second command checks the recurrence, the 223-move transfer cost at 27 disks and the 146-move essential cost at 42 disks. It prints the definitions, theorem types and axiom lists. Expect only `propext`, `Classical.choice` and `Quot.sound` for the two main statements.

The [last command](../../checks/ReplayFiveKernel.lean) loads the built proof and sends its safe, total declarations through `Lean.Environment.replay` in a separate environment based on `Init` and `Std`. It rejects additional axioms and direct uses of `sorryAx`, and checks that the named results are present after replay. This uses the same Lean kernel. Independent scrutiny of the model, statement and exposition is welcome.

## How the proof fits together

A single bad transfer would permit a saving in an essential path at the next Frame–Stewart level. The [propagation theorem](../../lean/HanoiPropagation.lean) makes this precise. It suffices to obtain sharp lower bounds for essential paths. The formal proof supplies these for all levels at once by proving a family of linear bounds.

Write $W$ for the ordered list of unordered peg pairs in a path. A replay realizes a subsequence as an essential path. The new path may choose its own disks, directions and starting board. Suppose every essential path on $n$ disks satisfies $\mu n\le |W|+K$. Then a replay $X$ with $i$ disks gives $\mu i-|X|\le K$. We use this on each side of a cut.

| Step | Where to read |
| --- | --- |
| Cut the path into two outward paths. Their combined length exceeds the original by at most one. After projecting away a common small group, the two paths avoid distinct pegs. | [Fork](../../lean/HanoiReplayCut.lean) |
| Choose replays on both sides. Reinsert the small disks while preserving legality, sequence order and the number of omitted letters. | [Reinsertion](../../lean/HanoiReplay.lean) and [supporting lines](../../lean/HanoiReplaySupport.lean) |
| Bound the two sides together. The inequality `PairPrice 5 μ D` gives a new line with slope $2\mu$ and constant $2K+D+1$. Start at $\mu=2$, $K=10$. | [Slope induction and level arithmetic](../../lean/HanoiReplayFive.lean) |
| Prove the required two-sided inequality. Three-peg replays give [exact four-peg bounds](../../lean/HanoiReplayFourExact.lean). Counting shared disks and tracking their starting pegs reduces the five-peg problem to one four-peg path with at most two additional disks. | [Case split](../../lean/HanoiReplayFiveCases.lean), [geometry](../../lean/HanoiReplayGeometry.lean), [gathering](../../lean/HanoiReplayRecover.lean), [mixed path](../../lean/HanoiReplayMixed.lean) |
| Resolve the mixed path. With few high disks the key estimate concerns a clearing with an intermediate observation. | [General case](../../lean/HanoiReplayRegular.lean), [reduction](../../lean/HanoiReplayEarly.lean), [clearing proof](../../lean/HanoiReplayRoute.lean) |

### Why the last clearing works

At the intermediate time all disks are on two pegs $P,I$. The later clearing leaves $P,D$ empty, so one may append the edge $PD$ as a move of a new largest disk. The [hypotheses](../../lean/HanoiReplayObservation.lean) allow an additional disk $e$ that has never visited $P$ if a larger additional disk has visited it.

The [lower group](../../lean/HanoiReplayWindow.lean) starts at its bottom's departure from $P$. The upper group starts later. [Separate counts](../../lean/HanoiReplaySavings.lean) charge the lower clearing and [upper transfer](../../lean/HanoiReplayTransfer.lean) to disjoint sets of moves. If an upper disk remains stationary through the last segment, only $e$ can do so. In one case a larger three-peg transfer pays for omitting it. In the other, retain one arrival of $e$ and rank it as the smallest upper disk. Every later retained upper move avoids its peg. The [case analysis](../../lean/HanoiReplayRoute.lean) includes both overlapping and disjoint pairs of allowed pegs.

The formal chain is `observation_price → mixed_price → right_price → qFive`, followed by the [two exact theorems](../../lean/HanoiReplayFiveExact.lean). Induction uses the preceding slope at **every** disk count. This removes the replay-size cap discussed in the manuscript. The proof does not establish every stronger auxiliary claim in that draft or settle arbitrary peg counts.

## Corollary for successive clearings

Let $R_5(L)$ minimize the length of a path on $L$ disks clearing $(0,4),(0,3),(0,2),(0,1)$ at four successive times including the endpoints. The times may coincide. Every original disk has to move since each peg is empty at least once. Put four new, larger disks on peg 0 underneath the original board. At each observation send the smallest remaining new disk from 0 to the other empty peg. These four moves are legal and cannot obstruct the original disks. Thus

$$
F_5(L+4)+9=4\Gamma_5(L+4)\le4R_5(L)+16.
$$

[The Lean corollary](../../lean/HanoiReplaySuccessive.lean) proves $F_5(L+4)\le4R_5(L)+7$ for every $L$, including zero. Run `lake build HanoiReplaySuccessive` to check it.
