# Two shared disks on different pegs in the alternating six-peg case

[日本語](../replay-split.md) · [Formal constraints](replay-residue.md) · [Rank criterion](general-replay-finite.md) · [Move checker](../../checks/verify-replay-split.py)

This manuscript derives necessary conditions for failure of $Q_6$ under a specific starting configuration. The [earlier reduction to this configuration](two-shared.md) has separate manuscript arguments. We assume the configuration directly here. The new arguments have not been formalized in Lean.

Order the four common pegs by increasing smallest exclusive disk $f_i$, placing pegs without exclusive disks last. Assume $f_1,f_2,f_3$ exist and are exclusive to the left, right and left, respectively. Exactly two disks $a,b$ move on both sides, with
$$
 f_1<a<b<f_2,\qquad c(a)=2,\qquad c(b)=J\in\{3,4\}
$$
on the common starting board $c$. Write $L(j),R(j)$ for the respective move counts and $\lambda=2^{t+2}$.

Use [virtual towers](replay-residue.md) $V_1,V_3$ on the right and $V_2$ on the left, each on its numbered peg immediately below $f_i$ in rank. The usual gains sum to the exact requirement $N_4$. We track changes to this sum. All preparations are described backwards from the starting board. Reverse them to prepend them to the retained moves.

## 1. Reversing the order on the right

Erase both shared disks on the left and keep them on the right. The remaining left residents of pegs 2–4 exceed $f_2$, so the ordinary tower $V_2$ works. On the right, gathering $a,b$ on peg 2 makes room for the single disk of $V_3$ on pegs 3 and 4, followed by $V_1$ on all four pegs. In the original order, gathering takes three moves. Move $a$ aside, move $b$ to peg 2, then put $a$ on it. Thus $L(a)+L(b)\ge3$ suffices. Henceforth assume both move exactly once on the left.

On the right active disks draw arrows $j\to k$ from each moving disk $j$ to every other disk $k$ on either endpoint just before that move. The arrows follow increasing rank. Any ordering respecting them preserves legality.

**If there is no directed path from $a$ to $b$ on the right, we can make $b$ smaller than $a$.** Add the arrow $b\to a$ within the interval $[a,b]$ and topologically sort that interval. All comparisons to outside ranks are preserved. The single move of $b$ onto $a$ now suffices, leaving one of the two erased left moves in reserve.

More generally, let $D$ be a set of internal vertices meeting every directed path from $a$ to $b$ on the right. Each internal vertex is right-exclusive and starts on the private right peg. Indeed, $f_1$ is left-exclusive on peg 1, and exclusive disks on pegs 2–4 are at least $f_2$. Erasing $D$ on the right induces exactly the graph on the remaining vertices. The loss is $\sum_{j\in D}(\lambda-R(j))$. Thus a failure requires, for every such $D$,
$$
 \sum_{j\in D}(\lambda-R(j))\ge2.
$$
A direct arrow $a\to b$ admits no such $D$. Under the move cap $\lambda-1$ the test is a minimum vertex cut with positive weights.

## 2. Using the left copy of $b$ as the first moved disk on three pegs

Erase $a$ on the left and $b$ on the right. The right copy of $a$ already sits on peg 2, leaving the usual $V_3,V_1$ preparations possible.

The usual $V_2$ on the left has height $s=t+3$. Its three-peg transfer through the first bottom move costs $2^{s-1}$. Choose the roles of pegs 3 and 4 so that the first move ends at $J$. **Use the actual disk $b$ already at $J$ as the smallest disk just moved.** Add only $s-1$ disks on peg 2 and perform the remaining $2^{s-1}-1$ moves. Disk $b$ is smaller than every added disk and every left-exclusive resident of those three pegs. All added disks lie immediately below $f_2$ in rank, so the original moves remain legal.

Losing one added disk and saving one preparation move reduces the usual gain by $\lambda-1$. Adding the erased letters gives
$$
 \boxed{L(a)+R(b)\ge\lambda-1\quad\Longrightarrow\quad Q_6.}
$$
Hence failure requires $R(b)\le\lambda-3$. At the first index $t=0$ we have $\lambda=4$, so **$L(a)=L(b)=R(b)=1$**. The move cap further gives $R(a)\le2$.

## 3. A simultaneous constraint on the left

The [left rank criterion](general-replay-finite.md) erases $a$ on the left and $b$ on the right. It suffices that no directed path on the left leads from $b$ to a disk touching peg 2, including paths of length zero. Then $b$ can be placed above $V_2$ in rank while all disks touching peg 2 stay below it in rank.

Suppose a set $E$ of left-exclusive disks cuts all these paths. It may include their endpoints other than $b$. Every vertex after $b$ on such a path lies strictly between $b$ and $f_2$, so starts on peg 1 or the private left peg. If erasing $E$ costs at most $L(a)+R(b)$, all three ordinary virtual towers work and the score suffices. Consequently failure requires
$$
 \sum_{j\in E}(\lambda-L(j))>L(a)+R(b).
$$
At the first index, every left cut must cost at least three and every right cut at least two. [Test S](six-price-zero.md) excludes failure at that index by an additional external calculation. A [later manuscript](replay-detour.md) gives a strict four-peg estimate covering this configuration at every index.

The [checker](../../checks/verify-replay-split.py) tests $t=0,\ldots,6$ and $J=3,4$. The 56 examples cover a right rank reversal, a right reversal after deleting one intermediate vertex, and the three-peg construction skipping the first move. It validates the backward preparations, their reversals, the retained moves and the signed margins. These samples do not exhaust the candidates.

~~~sh
python checks/verify-replay-split.py
~~~
