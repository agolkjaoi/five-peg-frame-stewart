# Reviewing the all-peg draft via replays with an initial path on shared pegs

[日本語](../all-peg-witness-review.md) · [Original archive](../../output/review/frame_stewart_all_proofs.zip) · [All-peg proof guide](all-peg-lean.md) · [Local lemma checks](../../checks/CheckAllPegWitness.lean) · [Earlier seven-peg review](seven-proof-review.md)

16 December 2026. The Japanese draft claims the Frame–Stewart tower formula for all $p\ge3$ and all disk counts, together with $\Gamma_p(n)=n$ for $n<p-1$ and $4\Gamma_p(n)=F_p(n)+2p-1$ otherwise. The English draft concludes with the tower formula. **[Weight doubling is proved in Lean](../../lean/HanoiIntervalUpgrade.lean).** The formal proof replaces the timed records below by simultaneous bounds over all admissible cuts.

## What was checked

The local proofs now live in [HanoiAllPegWitness](../../lean/HanoiAllPegWitness.lean). [Projection of one disk](../../lean/HanoiIntervalWalk.lean) and [updating the cut window](../../lean/HanoiIntervalWindow.lean) give cuts between real moves one unit of slack. A cut sharing a real move gets no slack. Thus deleting a disk moving once can turn its shared move into a gap without accumulating slack.

The file HanoiAllPegWitness.lean identifies the constants with this project's supporting lines and constructs active paths supplying the required gains independently of optimality. It proves witness thinning, gluing with all witness moves retained, preservation of starting restrictions and activity, the discard bound, and the numerical balance at a cut and a leaf. The Prepared namespace verifies the local replay updates below.

The Lean results tower and gamma take **Upgrade** as an explicit hypothesis. This is the implication from the supporting lines at one weight on all boards to those at twice that weight. The [final theorems](../../lean/HanoiAllExact.lean) apply the proved upgrade to discharge the hypothesis. Its proof uses the [single interval step](../../lean/HanoiIntervalBag.lean) and [chain reduction](../../lean/HanoiIntervalChain.lean).

## A variant without the auxiliary boards

Let $G_v(T)=v n(T)-|T|$ with $n(T)$ the number of active disks. Remove stationary disks. For $w=2v$ use $K_0=K_1=0$, $K_a(1)=0$ and
$$
 \Delta_a(w)=K_a(w)-K_{a-1}(w)=2K_a(v)+a-1\quad(a\ge2).
$$
Suppose $G_v\le K_a(v)$ on every $a$-peg board. At weight one this follows by counting moves. The constructions in Lemma 2 of the draft attain $K_a(v)$ without using optimality.

For $D\subseteq S$ and an ordered word $W$ of unordered pairs on $S$, define $J_v(S,D;W)$ as the largest gain of a legal path on $S$ consisting of

1. arbitrary moves within $D$, followed by
2. a subsequence of $W$ with freely chosen directions and disk identities.

Count **all** moves, including the prefix. Disks can wait outside $D$ and can participate in either or both parts. The parts use the same disks and meet on the same board. There is no cap on the number of replay disks. The empty path is allowed. The preceding weight bounds this integer maximum, and using the prefix alone gives
$$
 K_{|D|}(v)\le J_v(S,D;W)\le K_{|S|}(v).
$$

Keep any upper bound $b$ on this maximum and put $B=K_{|S|}(v)-b$. Initially $B=0$ is always available. In the original argument the witness $V$ starts outside $D$ on $U\supseteq S$ and clears $W$ in order. Place all replay disks above the witness disks in size. The witness can wait during the prefix and then accommodate all selected moves. Thus $G_v(V)+J_v(S,D;W)\le K_{|U|}(v)$. The original correction is obtained by taking $b=K_{|U|}(v)-G_v(V)$. The following proof can dispense with $V$ and $U$ altogether.

### Interval induction

Keep the interval system and timed shadows of the English draft, Section 2. Peg sets $S_i$ have consecutive occurrences of each peg, with incomparable adjacent sets. On each side $D$ is the intersection with the neighbor, empty at an outer end. Private pegs are $S_i\setminus D$. Each interval has a left preparation, center and right preparation. In either preparation real moves avoid a designated private peg of that side. A side reads its preparation then the center, from its own end. Its active shadow starts on private pegs, moves at slots without real moves, and clears the endpoints of every real move it reads. Each shadow uses at most one move per slot. The left latest first move and right earliest last move satisfy $\lambda\le\mu$ in forward time, using $-\infty,+\infty$ for absent shadows.

Take $W$ on each side to be the real moves and that side's own shadow moves interleaved in reading order. Let $k_L,k_R$ count the shadow disks and $c$ the slots with at least one shadow move. With $a_i=|S_i|,\ d_i=|S_i\cap S_{i+1}|$, prove
$$
 M=G_w(T)+\sum_i[v(k_L+k_R)-c+B_L+B_R]_i
 \ \le\ \mathcal K=\sum_i K_{a_i}(w)-\sum_i K_{d_i}(w).
$$
Induct lexicographically on $(\sum_i3^{a_i},n(T))$.

**No real disks.** Cut in the center or at its boundary so each retained shadow prefix contains all first moves in its reading direction. Include the common slot on both sides if needed. Each prefix is itself a replay, so $vk-l\le b$ for its length $l$. As $l_L+l_R\le c+1$, each interval of width $a\ge2$ contributes at most $2K_a(v)+1\le\Delta_a(w)$. Width one contributes at most zero. Sum using $d_i\le a_i-1$.

**Move the smallest real disk to the shadows.** Its available intervals are consecutive, since once its peg drops out the disk cannot move until the peg reappears. In the first such interval copy its moves read from the left into the left shadow, and in the last copy those read from the right into the right shadow. In each shadow it is the new largest disk. Its starting peg is private in each reading direction. The old shadow cleared every copied move, and this disk cleared all remaining real moves. Delete its real moves everywhere. When both copies are active and the time condition holds, accept. Each new side word is a subsequence of the old one, so $b$ stays valid. Removing $s$ real moves changes the real gain by $s-2v$, adds $2v$ in shadow credits and increases occupied slots by at most $s$. Thus $M$ cannot decrease.

**Failed copy.** Revert the attempt. Reverse time if needed so the left copy is inactive or starts later than the previous $\mu$. When both copies lie in the same interval their own first and last moves are already in order. Let $x$ be the left-private starting peg of this smallest disk. For central $\mu$ cut there, including the shadow slot twice. Take $y$ to be the forward landing peg of that last move of the right shadow disk. Otherwise cut after the center and take the avoided peg of the right preparation for $y$. The first half avoids $x$ and the second avoids $y$. Equality $x=y$ would strand the real disk on a peg private on both sides, contradicting activity.

Replace $S$ by $E=S\setminus\{x\}$ and $F=S\setminus\{y\}$, with all real moves central and all shadows empty. Outer intersections are unchanged. Initialize the two inner sides at $B=0$.

On each outer side the retained shadow prefix $R_0$ is active on all $k$ disks by the time condition. Take any replay for the new side. Make its disks **larger** than the shadow disks. During the replay prefix on $D$, the shadow waits on private pegs. Insert its $l$ moves among the selected real letters in the old order. It clears both endpoints at every selected real move. This gives a replay on the old side of gain higher by $vk-l$, so the following update is valid:
$$
 b'=b-(vk-l),\qquad B'=B+vk-l-\Delta_a(v).
$$
The combined replay uses the old board, where the discarded peg is available. Since $l_L+l_R\le c+1$,
$$
 M-M'\le2\Delta_a(v)+1=K_a(w)-2K_{a-1}(w)+K_{a-2}(w)=\mathcal K-\mathcal K'.
$$

**Containment.** If the left neighbor $A$ contains $E$, then $A\cap S=E$. On the disappearing outer side $D=E$, so $b\ge K_{|E|}(v)$ and $B\le0$. The inner correction is zero. Append the real moves to the right preparation of $A$. Its shadow can wait on its old private pegs throughout the extension and the same avoided peg works. In reading order the old side word $W$ becomes $P W$ where $P$ uses only the old shared set $D$ of this neighbor. Its new shared set $D'$ is contained in $D$. The key inequality is
$$
 J_v(A,D';P W)\le J_v(A,D;W).
$$
Simply count the new prefix and the selected moves from $P$ together as the old prefix. No move or disk is deleted. This explains the choice to allow initial moves within $D$.

The right side is symmetric. If both halves disappear, the outside neighbors intersect precisely in $E\cap F$ by consecutiveness. With just one absorption the new intersection is also $E\cap F$. Each disappearing term cancels against its outer intersection. Each old neighbor had a peg outside $S$ absent across $S$, and any surviving half contains the peg absent from its new neighbor. No further containment arises. The peg intervals stay consecutive and the first induction parameter decreases by at least $3^a-2\cdot3^{a-1}$. This closes the paper induction. The single central interval with zero corrections and empty shadows yields the desired doubled line.

## Consequence for the earlier two-arm prices

Reverse the left arm and concatenate with the right at the common board. The two intervals have width $p-1$ and intersection width $p-2$. Use no shadows or preparations, zero inner corrections and the ordinary maximum subsequence gains on the outer sides, where $D$ is empty. Ordinary gains are invariant under reversal. For $m$ disks active in the union this gives
$$
 2vm-|L|-|R|-J_v(L)-J_v(R)
 \le 2K_{p-1}(2v)-K_{p-2}(2v)-2K_{p-1}(v)
 =K_{p-1}(2v)+p-2 .
$$
For $p=7,v=4$ this is $2\cdot365-190-2\cdot85=370$. It is distinct from the cost $637-2\cdot365+190=97$ of splitting one seven-peg interval. The result concerns the uncapped price only.

## Reproduction

Archive SHA-256 04E78A31B91A6E2679E99F407173EE3AD2AAC18A5D9B0A27223C527C88904739. Baseline commit 976fdc2b0627d9d5a5e79c86095b049166539564. Python 3.10.10 reproduced all four supplied logs line by line after newline normalization. These cover 952 transfers, 90 grouped paths, the worked example, 33 equality cases, 3,000 random cases and 113,442 distinct lists for the specified short path tests. They do not exhaust arbitrary initial records and witnesses. Run the Lean checks after building the imports with Lean 4.19.0:

~~~text
lake build HanoiAllExact
lake env lean checks/CheckAllPegWitness.lean
lake env lean checks/CheckAllExact.lean
lake env lean --run checks/ReplayAllKernel.lean
~~~
