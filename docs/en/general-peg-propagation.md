# One sequence of tower distances tests the general Frame–Stewart conjecture

Write $H_p(n)$ for the shortest legal transfer between two distinct pegs and $F_p(n)$ for the Frame–Stewart cost. For $m\ge1$ set

$$
 p_m=m+3,\qquad w_m=\binom{2m}{m},\qquad
 n_m=\binom{2m}{m+1}+\frac{w_m}{2}.
$$

**Theorem.** The equality $H_p(n)=F_p(n)$ for every $p\ge3$ and $n\ge0$ is equivalent to

$$
 \limsup_{m\to\infty}\frac{H_{p_m}(n_m)}{F_{p_m}(n_m)}=1.       \tag{1}
$$

Thus a relative lower bound tending to one along an unbounded subsequence of these transfers suffices for exact optimality everywhere. The proof below establishes the equivalence. Establishing the lower bound in (1) is open in this work.

## The gain in a single split

Index a cell by $i=p-3$ and its level $l$. Its first disk count and its width are

$$
 T_{i,l}=\binom{i+l}{i+1},\qquad W_{i,l}=\binom{i+l}{i}.
$$

Here $\binom{i}{i+1}=0$. A cell contains disk counts $T_{i,l}+e$ with $0\le e\le W_{i,l}$, including the right endpoint. Each additional disk within it costs $2^l$ in the FS recurrence. These formulas concern the split algorithm and require no assumption about true distances. [FS increment formula, Grosu, equation (2)](https://arxiv.org/pdf/1508.04272)

For $i,l\ge1$ the two children are $(i,l-1)$ and $(i-1,l)$. Their starts add to the parent start and their widths add to the parent width, by Pascal's identity. At the starts the FS costs add with weights $2,1$. Indeed the two lists of marginal costs for a split are the increments of $2F_p$ and $F_{p-1}$. Taking all increments strictly below $2^l$ gives precisely the two starts. Each remaining increment in either child cell contributes $2^l$ to the parent. Thus **every** choice of child offsets $s,t$ within their widths gives an optimal FS split of the parent at $s+t$.

Let $D_{i,l}(e)=F_{i+3}(T_{i,l}+e)-H_{i+3}(T_{i,l}+e)\ge0$. If the two tower sizes are $u,k$, transfer the small $u$ onto a spare peg by a shortest transfer, move the $k$ large disks on the other $p-1$ pegs by a shortest transfer, then transfer the small tower onto the destination. This gives $H_p(u+k)\le2H_p(u)+H_{p-1}(k)$. Subtracting from the FS equality gives

$$
 D_{i,l}(s+t)\ \ge\ 2D_{i,l-1}(s)+D_{i-1,l}(t).                \tag{2}
$$

The two savings occur in disjoint parts of a single legal transfer. [Lean construction of the split](../../lean/HanoiFourPeg.lean)

## Fitting many copies of a counterexample

Suppose a cell $(i_0,l_0)$ at offset $s$ has a saving $\delta>0$. Necessarily $i_0,l_0\ge1$, since three pegs and towers of at most one disk are exact. Write $w=W_{i_0,l_0}$. Start at $(i_0+a,l_0+b)$ with width $W$. Expand a node into its two children until it reaches the seed or leaves the rectangle $i\ge i_0,\ l\ge l_0$. Each leaf inside this rectangle is a copy of the seed. Its path makes $a$ decrements of the peg coordinate and $b$ decrements of the level. Every ordering of those steps occurs exactly once, so there are

$$
 B=\binom{a+b}{a}
$$

seed leaves. Each has weight $2^b$ in (2). Picture the $W$ unit increments of the root partitioned among the leaves. This partition follows from the width identity at every split. In particular $Bw\le W$.

More generally, choose $k\le B$ seed leaves to use the original saving. Their prescribed offsets occupy $ks$ slots and leave $k(w-s)$ slots unoccupied. At a root offset $e$, these prescriptions can all be met whenever

$$
 ks\le e,\qquad k(w-s)\le W-e.                                 \tag{3}
$$

Indeed choose the other $e-ks$ occupied slots from the $W-kw$ unconstrained ones. Each intermediate offset is the number of occupied slots in its subtree. All child offsets are legal and add to the required parent offset, so repeated use of (2) gives

$$
 D_{i_0+a,l_0+b}(e)\ \ge\ 2^b k\delta.                         \tag{4}
$$

In particular, at $e=\lfloor W/2\rfloor$ we may always use $k=\lfloor B/2\rfloor$, even if the original offset is at a cell endpoint. This follows from $kw\le\lfloor W/2\rfloor$.

**Finite consequence.** If one midpoint is exact, every cell with strictly smaller peg and level coordinates is exact at every offset. Indeed $a,b\ge1$ gives $B\ge2$ and $k\ge1$ in (4). For example, 27 disks on five pegs lie in $(2,4)$ at offset 7. At the midpoint of $(5,5)$ there are eight pegs and 336 disks. Here $a=3,b=1,B=4$, so

$$
 6593-H_8(336)\ \ge\ 4\big(223-H_5(27)\big).
$$

In this example 6593 and 223 are calculated split costs. The inequality gives a conditional implication without requiring either true distance as an input.

**One extra peg.** A fixed counterexample on $p$ pegs at level $l_0$ also has a consequence at fixed peg count $p+1$. At level $L=l_0+b$, there are $B=b+1$ copies. For $p\ge4$ their total width $(b+1)w$ is $o(W)$, since the root width is $\binom{L+p-2}{p-2}$. Thus *all* copies fit at the midpoint for sufficiently large $L$. Writing $N_L$ for that midpoint on $p+1$ pegs, (4) gives

$$
 F_{p+1}(N_L)-H_{p+1}(N_L)\ \ge\
 (L-l_0+1)2^{L-l_0}\delta .
$$

In particular, proving $\liminf_{L\to\infty}(F_6(N_L)-H_6(N_L))/(L2^L)=0$ would settle five pegs at every disk count. This route permits a nonzero error on six pegs. A bound only of order $O(L2^L)$ is compatible with a five-peg counterexample. The same argument with $a$ additional pegs gives the factor $\binom{a+b}{a}2^b$ for any fixed $a$.

## A persistent relative gap on the diagonal

At the root $(m,m)$ we have $W=w_m$, $e=w_m/2$ and $B=\binom{2m-i_0-l_0}{m-i_0}$. The central binomial coefficient $w_m=2\binom{2m-1}{m-1}$ is even. For fixed $i_0,l_0$,

$$
 \frac B{w_m}=
 \frac{m!}{(m-i_0)!}\frac{m!}{(m-l_0)!}
 \frac{(2m-i_0-l_0)!}{(2m)!}\ \longrightarrow\ 2^{-i_0-l_0}.
$$

The FS cost on this sequence has an explicit leading term. Summing the increments through the start of level $m$ gives

$$
 \frac{F_{p_m}(n_m)}{2^m w_m}
 =\frac12+\sum_{h=1}^m 2^{-h}\frac{\binom{2m-h}{m}}{\binom{2m}{m}}
 \ \longrightarrow\ \frac12+\sum_{h\ge1}4^{-h}=\frac56.
$$

For fixed $h$ the binomial ratio is $\prod_{r=0}^{h-1}(m-r)/(2m-r)$, which tends to $2^{-h}$ and is bounded by $2^{-h}$. The geometric tail justifies passing to the limit. Combining this with (4) gives

$$
 \liminf_{m\to\infty}
 \frac{F_{p_m}(n_m)-H_{p_m}(n_m)}{F_{p_m}(n_m)}
 \ \ge\ \frac35\,2^{-i_0-2l_0}\delta\ >0.                      \tag{5}
$$

Thus any one failure contradicts (1). Conversely, exact optimality makes every ratio in (1) equal to one. Equivalently the outstanding lower bound asks for $\limsup_m H_{p_m}(n_m)/(2^m w_m)\ge5/6$. The fixed-peg estimates allow their constants to depend on $p$ and do not give this bound along $p=m+3$. [Fixed-peg estimates](general-peg-essential.md)

The Lean development proves that the cell costs minimize the split recurrence, then proves (2), (4), their midpoint specialization, and the finite consequence for legal tower transfers. It defines the cells by their Pascal recursions. The identification with the binomial formulas and the limiting argument above are given here. [Lean statements and proofs](../../lean/HanoiPropagation.lean)

## How an essential-path lower bound would settle tower optimality

Let $\Gamma_p(N)$ be the shortest path with free endpoints on which every disk moves. Choose positive integers $u_q$ for $3\le q\le p$, and put $N=1+\sum_{q=3}^p u_q$. Grosu's upper construction can use the **true evacuation costs** of the groups. This yields

$$
 \Gamma_p(N)\le p-1+\sum_{q=3}^p e_q(u_q-1)
              =\frac{p+\sum_{q=3}^p H_q(u_q)}2.                 \tag{7}
$$

Here is the construction with all peg labels specified. Number the pegs from $0$ to $p-1$. The largest $p-1$ disks are markers, one on each of pegs $0,\ldots,p-2$, with the largest on $p-2$ and sizes decreasing toward peg $0$. The other disks form groups of sizes $u_q-1$, with every disk of group $q$ smaller than every disk of group $q-1$. For each $q$, take a shortest evacuation from peg $q-1$ that also clears $q-2$ on the first $q$ pegs. Put group $q$ in its endpoint configuration on $0,\ldots,q-3$; the prescribed groups stack in size order.

For $q=p,p-1,\ldots,3$, move the marker on $q-2$ to $q-1$ and gather group $q$ on top of it by reversing its evacuation. At the marker move, the groups still waiting are on $0,\ldots,q-3$, and the groups already gathered are on pegs numbered at least $q$. The reversed evacuation moves only group $q$ and can use all of its first $q$ pegs. Finally move the marker on $0$ to $1$. Every group disk changes peg at least once and every marker moves once. This proves (7), also when some groups are empty. [Grosu's four-peg construction and general upper bound, end of Section 3](https://arxiv.org/pdf/1508.04272)

Choose all $u_q$ in cells of the same level $l\ge1$, at any offsets in those cells. Then

$$
 F_p(N)=1+2\sum_{q=3}^p F_q(u_q).
$$

For the identity, expand the standard FS split repeatedly down the large-tower branch. The small tower at each step has one of the sizes $u_q$. The last three-peg tower has size $u_3+1$ and cost $1+2F_3(u_3)$. The split at each step attains its FS value: the hockey-stick identity gives $1+\sum_{q=3}^{p}T_{q-3,l}=T_{p-3,l+1}$, while $\sum_{q=3}^{p}W_{q-3,l}=W_{p-3,l+1}$. Thus the starts and arbitrary sums of offsets match the optimal splits used in (2). Combining this equality with (7) gives the finite inequality

$$
 4\Gamma_p(N)\ \le\ F_p(N)+2p-1
          -2\sum_{q=3}^p\big(F_q(u_q)-H_q(u_q)\big).           \tag{8}
$$

It follows that a proof of Grosu's sharp lower bound $4\Gamma_p(N)\ge F_p(N)+2p-1$ for every $N\ge p-1$ at **one fixed** $p$ would imply tower optimality for **all** peg counts $3,\ldots,p$. To test any particular $u_q\ge1$, choose a level $l\ge1$ containing it and use the starts of that level for the other groups. All gaps in (8) are nonnegative.

For example, take $p=5$ and $(u_5,u_4,u_3)=(27,10,4)$ at level 4. Then $N=42$, $F_5(42)=575$ and

$$
 \Gamma_5(42)\le\frac{H_5(27)+69}{2}.
$$

Consequently a lower bound of **146 moves** for essential paths on 42 disks would prove **223 moves** for the 27-disk five-peg transfer. The conditional implication is verified in Lean. The lower bound 146 remains open. The [same-size transfer proof](through-35.md) now gives 223 moves independently. [Lean construction and conditional theorem](../../lean/HanoiPropagation.lean)

### What the essential-path argument proves unconditionally

Let $E=\binom p2$ and $J=\binom{p+1}3$. Then

$$
 \Gamma_p(N)=N\quad(0\le N\le E),\qquad
 \Gamma_p(N)=2N-E\quad(E\le N\le J).                            \tag{10}
$$

Each disk that moves exactly once uses a different unordered pair of pegs. Indeed, if two used the same pair, the smaller would occupy one of those pegs at the larger disk's move. Thus there are at most $E$ such disks, and $\Gamma_p(N)\ge\max(N,2N-E)$. For $N\le p-1$, place the disks on separate pegs and move them each one peg to the right, in decreasing peg order, starting next to the empty peg. For $p-1\le N\le J$, (8) gives the matching upper bound: $F_p(N)+2p-1$ equals $4N$ up to $E$, then $4(2N-E)$ up to $J$. Every offset in these two levels is a sum of admissible group offsets, by the width identity.

Inserting (10) into (8) recovers $H_p(n)=F_p(n)$ through **$\binom p2$ disks for every $p\ge3$**. For $n\ge1$ choose it as the top group, set all other groups at their level starts, and use the next essential-path level. For $n=0$ the cost is zero. Lean verifies the bound on singly moved disks without assuming tower optimality, the matching essential-path constructions from $p-1$ through $J$, and the full tower result through $E$. [Single-move pair bound](../../lean/HanoiGrosu.lean) · [Exact levels and tower theorem](../../lean/HanoiPropagation.lean)

Counting the moves before and after the final bottoms arrive gives a stronger tower bound, $H_p(n)\ge 8n-2p^2+1$. It extends the Lean result to $n\le J$ for every $p$ and yields an additional necessary condition for a first failure beyond $J$. [Evacuation proof and peg compression](general-peg-evacuation.md)

For the 42-disk target, the pair bound gives $\Gamma_5(26)\ge42$, while Grosu's four-peg formula gives $\Gamma_4(16)=(161+7)/4=42$. The Chen–Shen splitting inequality at $42=26+16$ gives $\Gamma_5(42)\ge2\min(42,42)=84$. Projecting onto four-peg subsets gives $\Gamma_5(31)\ge66$. At most 31 disks can move three times or fewer, so the next eleven disks cost at least 44 moves. Keeping track of the missing labels in each projection strengthens 110 to **$114\le\Gamma_5(42)\le146$**, with the upper bound from construction (7). [Counting and projection proofs](general-peg-short-trips.md) · [Grosu, Theorem 5 and Lemma 11](https://arxiv.org/pdf/1508.04272)

### A sufficient asymptotic essential-path bound

There is also a single-sequence sufficient condition for the general conjecture:

$$
 \limsup_m\frac{4\Gamma_{m+3}(n_m)}{F_{m+3}(n_m)}=1
 \quad\Longrightarrow\quad H_p(n)=F_p(n)\text{ for every }p,n. \tag{9}
$$

For $m\ge2$ use (8) with $l=m-1$. Choose $u_{m+3}$ at the midpoint of $(m,m-1)$, whose width is $w_m/2$. Distribute the remaining offset up to $w_m/2$ among the other groups: their widths sum to exactly $w_m/2$. The resulting $N$ is $n_m$. A fixed counterexample gives, by (4), a saving of order at least $2^m w_m$ at this child midpoint for all sufficiently large $m$. Indeed $b=m-1-l_0$ and $B/w_m\to2^{-i_0-l_0-1}$. Its negative contribution in (8) remains a positive fraction of $F_{m+3}(n_m)$, while $(2p-1)/F_{m+3}(n_m)\to0$. This contradicts the premise of (9). Neither (8) nor (9) establishes the essential-path lower bound itself.

## An unconditional lower bound on the test sequence

There is a lower bound uniform in the number of pegs that uses just the pile sizes at each evacuation. Put $r=p-2\ge2$. Let $e_p(n-1)$ be the cost of clearing the starting peg and another peg with the smallest $n-1$ disks. Cutting a transfer at the first and last move of the largest disk gives $H_p(n)\ge 2e_p(n-1)+1$. Conversely, after a shortest evacuation, move the largest disk and reverse the evacuation with the start and target pegs exchanged. Hence equality holds. In a shortest evacuation, group disks by their final peg. The moves of each group project to a full tower transfer, and every move belongs to one group. Consequently

$$
 H_p(n)\ge 1+2\min_{n_1+\cdots+n_r=n-1}\sum_{j=1}^r H_p(n_j)
 \qquad(n\ge1).                                                 \tag{6}
$$

Iterating (6) represents its lower bound as the minimum cost of a rooted tree of $n$ vertices with at most $r$ children per vertex. A vertex at depth $h$ costs $2^h$. This follows by induction: a nonempty node contributes one and doubles the total cost of its child trees. There are at most $r^h$ vertices at depth $h$. The minimum is attained in this relaxation by filling each depth before beginning the next, since such a tree exists and uses every cheapest slot first.

Writing $S_h=(r^h-1)/(r-1)$ for the number of slots strictly above depth $h$, we therefore have, whenever $S_h\le n$,

$$
 H_p(n)\ \ge\ 2^h(n-S_h).
$$

On the test sequence take $r=m+1$ and $h=\lfloor\log_r n_m\rfloor$. Then $S_h\le n_m/m$, and $\log_2 n_m=2m+O(\log m)$ by the central binomial estimate. This proves

$$
 H_{m+3}(n_m)\ \ge\
 n_m\,2^{(2-o(1))m/\log_2 m}.
$$

There is a precise limitation to (6). The filled tree has height at most $\lceil\log_r n_m\rceil+1$, so its cost is at most $2^{\lceil\log_r n_m\rceil+1}n_m$. The logarithm of its cost per disk is asymptotic to $2m/\log_2 m$. In contrast, (1) requires a cost per disk of $(5/9-o(1))2^m$ along some subsequence, because $n_m/w_m\to3/2$. A proof via evacuation must recover information lost when disks ending on different pegs are allowed to perform independent transfers. [Evacuation identity and projection lemmas](../../lean/HanoiRoundTrip.lean)

**A regime where the relative lower bound does reach one.** Keep the midpoint of level $l$ but let the peg coordinate $i=p-3$ grow much faster than $l$. Suppose $l\ge1$ and $l!/i\to0$, allowing $l$ to grow. With $W=\binom{i+l}{l}$ and $n=T_{i,l}+\lfloor W/2\rfloor$, we have $n\ge W/3$ for $i\ge1$. Meanwhile $S_l\le(i+1)^l/i$ and $W\ge(i+1)^l/l!$. Therefore $S_l/n\le3l!/i$. Since every marginal cost through $n$ is at most $2^l$, (6) gives the explicit estimate

$$
 1-\frac{3l!}{i}\ \le\ \frac{H_{i+3}(n)}{F_{i+3}(n)}\ \le\ 1.
$$

This estimate also holds when $S_l>n$, since the left side is then nonpositive. It supplies an unconditional family with both peg count and level unbounded. It does not imply (1): on this family $l/i\to0$, and for a fixed positive seed level $l_0$ the fraction $B/W$ in (4) tends to zero. In the balanced family $i=l=m$ that fraction has the positive limit used in (5).
