# Review of the seven-peg manuscript

[Manuscript and appendices](../seven/README.md) · [SHA-256 for the 66 outputs](../../output/review/seven-checks.sha256)

[日本語](../seven-proof-review.md) · [Lean file](../../checks/CheckSevenManuscript.lean) · [Previous result through 126 disks](offset-six.md)

15 December 2026. The main text is [`frame_stewart_seven_ja.md`](../seven/frame_stewart_seven_ja.md) in [`frame_stewart_seven_proofs.zip`](../../output/review/frame_stewart_seven_proofs.zip), based on commit `42f5548eb859c59157ea4616e24a90e2f2e935ce`. The archive's SHA-256 is `26b2db051e17317b33765c2c8f89d42042a63665222b7f3f51613e31fe76cad5`.

**Status**  The manuscript proposes a proof for every disk count on seven pegs. Lean checks the implications in Section 6. The two-arm inequalities from Sections 3–5 and the earlier manuscripts on higher weights remain explicit hypotheses. Reproducing the calculations does not establish that every legal path is covered.

## What follows from each input

Let $L,R$ start from a common board and avoid distinct pegs, and let $m$ count disks moving on at least one arm. $J_v$ maximizes the gain of a legal replay of an ordered subsequence of undirected peg pairs. The number of disks in the replay can exceed the number moving in the original path. The first new input is

$$
Q_7(4)\qquad 8m-|L|-|R|-J_4(L)-J_4(R)\le370.
$$

This corresponds to `PairPrice 7 4 370` in [HanoiReplaySupport](../../lean/HanoiReplaySupport.lean). Disks stationary on both arms can be deleted. Lean asks for a pair of replays attaining the required inequality, avoiding the need to construct the maxima.

| Assumptions | Consequence checked in Lean |
|---|---|
| None | $\Gamma_7(n)=n$ for $n<6$ |
| Existing `FiveTest` | $\Gamma_7(n)\ge4n-133$ for all $n$ |
| Also $Q_7(4)$ | $\Gamma_7(n)\ge8n-637$ for all $n$ and FS optimality through 252 disks |
| Also `Higher` | $H_7=F_7$ for all $n$ and $4\Gamma_7=F_7+13$ for $n\ge6$ |

One move may lie on both arms of the cut. Thus $637=2\cdot133+370+1$. For $0\le e\le126$ the new interval satisfies

$$
\Gamma_7(126+e)=371+8e,\qquad H_7(126+e)=1471+32e.
$$

This interval needs no higher weights. `Higher` collects the prices $1378,K_6(32)+5,15298,46978,138498$ at $v=8,16,32,64,128$ respectively, and a price for every dyadic $v\ge256$. The proof of the all-size implications uses all of them.

## Why the shared disks cancel

Sections 2 and 4 of [`chain10_ja.md`](../seven/chain10_ja.md) retain the deleted shared disks $G$ in a separate record $\widehat T$. Put $g=|G|$ and count their moves $\ell_G$ in the body only, excluding preparation. The corrected deduction is

$$
J^*=J_v(\widehat T)-vg+\ell_G .
$$

The argument does not assume $J^*\ge J_v(T)$ for the projected body $T$. It suffices to lift replays of the upper suffix $Y_R$.

1. **Reinsertion.** Suppose the recorded suffix covers the $g$ deleted disks and the $r$ surviving low disks, all smaller than the upper group. Keeping their actual moves adds at most $\ell_G+L_R$ letters to a replay of $Y_R$. Hence $J^*\ge vr-L_R+J_v(Y_R)$. The theorem `recorded_replay` proves the witness construction for any peg count and weight.
2. **Accounting.** Let $k$ count low disks starting on the private peg, and let $L_0,L_1$ count the low moves in the two halves. Suppose at least $L_0+L_1+\ell_G-1$ moves disappear and the cut arm gains at least $v(k+g)-L_1$ beyond the upper replay. Then the increase in net gain is at most $vk-L_0+1$. The theorem `cut_account` verifies this calculation, including a cut with no duplicated move.
3. **Remaining proof obligations.** One must still produce the cut, preserve the ordering conditions when extending the opposite preparation, and prove the bound on the shorter chain. The manuscript's first-departure bound gives $4k-L_0+1\le36$ at the first cut. The shorter chain must contribute at most $280+140-86=334$ to get $Q_7(4)$.

## A sharp bound on the discrepancy after deletion

**For every pair of integers $v\ge1$ and $g\ge1$, equality in the following upper bound is attainable on at least $2g+2$ pegs.**

$$
J_v(T)-J^*\le vg-\ell_G\le (v-1)g.
$$

The bound follows from the subword inclusion and the fact that each shared disk moves at least once in the record. The following equality construction arose during this review.

Use private pegs $z,z'$ and common pegs $x_i,y_i$ for $1\le i\le g$. Order the disks as $Z_1<G_1<Z_2<G_2<\cdots<Z_g<G_g$. All $Z_i$ start on $z$ and each $G_i$ starts on $y_i$.

* On one arm move each $G_i$ from $y_i$ to $z'$ once in decreasing index order.
* On the recorded arm, move each $Z_i$ from $z$ to $x_i$ in increasing order. Then, in decreasing order of $i$, perform the triple $G_i:y_i\to z$, $Z_i:x_i\to y_i$, $Z_i:y_i\to z$. The arrivals on $z$ are in decreasing order of size. The last first departure from the private peg is move $g$ and the earliest final move is move $g+1$.

After the initial $g$ letters, the first and last edges in each triple coincide. If a replay uses all three for distinct disks, the first disk stays on one endpoint before the last move and the last disk was already on one endpoint before the first move. The smaller of these two disks would block the other. Thus each triple contributes at most two active disks even after taking a subsequence. At most $3g$ disks can move, giving gain at most $3g(v-1)$.

After deletion of the $G_i$, the $3g$ letters can be replayed with distinct disks. Take three groups $B<A<C$, increasing in size within each group. Start $A_i$ on $z$ and $B_i,C_i$ on $y_i$. Move $A_i:z\to x_i$ in increasing order, then perform $B_i:y_i\to x_i$ and $C_i:y_i\to z$ for each $i$ in decreasing order. Hence

$$
J_v(T)=J_v(\widehat T)=3g(v-1),\qquad J^*=2g(v-1).
$$

On seven pegs at $v=4,g=2$ the replay value is 18 and the corrected deduction is 12. This rules out the shortcut $J^*\ge J_v(T)$ by six moves. It is consistent with the manuscript's reinsertion inequality.

Lean's `Example.path` and `Example.both_maxima` verify the recorded arm on its three used pegs for $g=1$, including legality and both maxima for every $v\ge1$. The general proof is given above. The [witness checker](../../checks/verify-replay-record.py) runs the two arms, projection and replay for $g=1,\ldots,64$.

## Points to clarify in the manuscript

* **Missing exclusive disk.** Section 4 should explicitly orient every such boundary to the right, following Section 3.2 of [`frame_stewart_chain_ja.md`](../seven/frame_stewart_chain_ja.md) as referenced by [`chain2_ja.md`](../seven/chain2_ja.md). Section 4 of [`frame_stewart_marked_ja.md`](../seven/frame_stewart_marked_ja.md) allows arbitrary directions. Independent choices could leave an interior source with both $f_i$ infinite, whereas Section 2 of [`pair4_ja.md`](../seven/pair4_ja.md) requires at least one finite $f_i$. With the uniform convention the left boundary points into that interval.
* **At most one shared disk.** Section 1 of [`common_towers_ja.md`](../seven/common_towers_ja.md) starts with equal widths and one private peg per arm. Section 5.1 of the main text applies the construction at widths six and four. It would help to state explicitly that preparation uses only the three common pegs, auxiliary towers lie immediately below the relevant exclusive ranks and above the protected low ranks, and each arm uses its own marked one-interval estimate. This explains the gain $24+7=31$.
* **Entry to the finite search.** Section 2 of [`interval11_ja.md`](../seven/interval11_ja.md) gives $129+140-8m'\le215$ for $m'\ge7$. Only the upper disks active on both sides of that cut remain limited to six in the difficult case. The original disk count is unrestricted. The one-move saving in Section 2 of [`dual10_ja.md`](../seven/dual10_ja.md) matters alongside the search in Section 4.

## Reproduction

Run from the repository root.

~~~sh
lake build HanoiClearPairs HanoiReplayTailSupport
lake env lean checks/CheckSevenManuscript.lean
python checks/verify-replay-record.py
~~~

The listed Lean 4.19.0 theorems depend only on a subset of `propext`, `Classical.choice` and `Quot.sound`. The explicit arguments `FiveTest`, `PairPrice` and `Higher` do not appear in the axiom list.

The archive provides four main commands to run from its unpacked directory.

~~~sh
bash check_seven.sh
bash check_bridge.sh
bash check_merge.sh
bash check_balance.sh
~~~

The corresponding commands were run individually on Windows. All 50 distinct outputs matched after newline normalization. The environment used Python 3.10.10, NumPy 2.2.6 and MSVC 2022 in C++17 mode with assertions enabled. A forced header supplied `<cstdint>` and mapped `__builtin_popcount` to `__popcnt`. In `dual10` at $j=u=6$, 24 of 122,478 terminal states exceeded four before correction. The maximum fell from five to four. The comparison through 793 disks in `seven4.py` checks the arithmetic of the FS recurrence and the support envelope.

The earlier [`marked_README_ja.md`](../seven/marked_README_ja.md), [`signed_README_ja.md`](../seven/signed_README_ja.md) and [`arm_README_ja.md`](../seven/arm_README_ja.md) comparisons were run as well. In total, **all 66** `*_checks.txt` files at the archive root matched. The three additional programs `chain_cutoff.py`, `chain_verify.py` and `chain_schedule.py` also completed successfully.

Both existing searches [A](../../checks/clear-pairs.c) and [B](../../checks/clear-pairs-alt.c) were recompiled. They excluded eleven disks making two or three moves each on five pegs with the specified clearance condition, after 1,910,640 and 2,127,728 expansions respectively. This is the computer-assisted input to `FiveTest`. Exhaustiveness of these C programs remains outside Lean.
