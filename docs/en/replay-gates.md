# Rank induction on ordered sets of empty pegs

[日本語](../replay-gates.md) · [Lean](../../lean/HanoiReplayGates.lean) · [Statement audit](../../checks/CheckReplayGates.lean) · [Example checker](../../checks/verify-replay-gates.py) · [Inserting virtual towers at interior times](replay-interrupt.md)

**Status.** Lean proves exact splitting at every rank, an equivalence between an essential-path line and one-disk inequalities, and a strict price drop for a specific insertion. The locality bounds and examples below are mathematical arguments with small reproducible checks. The missing step for FS is a certificate **with the required initial value**. The equivalence alone supplies no improvement of a numerical line.

## 1. A problem closed under arbitrary rank cuts

Fix a peg set $P$. A request $W=(S_1,\ldots,S_k)$ specifies simultaneous emptiness of each set $S_i\subseteq P$ at some nondecreasing sequence of times. Observations can coincide. All disks must move at least once, the endpoints are free and the cost counts only moves. Use $\mathcal C_P(n;W)$ for the minimum, allowing infinity. With no observations this is $\Gamma_p(n)$.

A path on the **larger** disks that realizes $W$ also emits a new word $U$. Retain every observation in its old place. Insert the two-element set of endpoints of each move at the instant of that move. Denote the possible outputs of a path on $b$ larger disks, moving each and spending $v$ moves, by $W\xrightarrow{b,v}U$.

Then for any $a,b\ge0$,

$$
 \boxed{\mathcal C_P(a+b;W)
   =\min_{W\xrightarrow{b,v}U}\{v+\mathcal C_P(a;U)\}.} \tag{1}
$$

For a fixed number of moves this is an equivalence of feasibility, including cases with no path. Project an actual path onto its larger disks. The smaller disks clear both endpoints of each projected move and meet every original observation. Conversely, pause a realizing smaller-disk path at the successive observations of $U$. At each emitted pair make exactly the corresponding larger move. At an original observation both groups clear the requested set. The board at every join is determined, even if the observed sets are repeated. Legality of the small moves is independent of larger disks.

The Lean relation `Reads c xs W U` records the merged order. `merge` and `splitAt` prove both directions, preserving endpoints, exact lengths and which disks move. `convolution` is the feasibility version of (1). Thus different groups may have completely overlapping time intervals. Induction uses their **size order**.

## 2. An exact one-disk criterion

At positive integer weight $\mu$, set

$$
 \mathcal A_{P,\mu}(W)=\max_{n\ge0}(\mu n-\mathcal C_P(n;W)).
$$

Zero disks are allowed. A disk with at least $\mu$ moves may be deleted, preserving all observations and weakly improving the objective. The maximum is finite even without FS. If every disk moves at most $m$ times, their number is bounded by $N_1=0$, $N_q=1+(m+1)N_{q-1}$. Indeed the smallest disk splits the other moves into at most $m+1$ pieces on one fewer peg. Count the active disks in each piece, even if counted elsewhere. This is just a finiteness argument.

Equation (1) gives the recursion

$$
 \mathcal A(W)
 =\max\bigl(\{0\}\cup\{\mu-v+\mathcal A(U):
           W\xrightarrow{1,v} U,\ 1\le v<\mu\}\bigr). \tag{2}
$$

For the upper bound take an optimum with no heavy disk and split off its largest disk. The lower bound is gluing. More generally the gluing inequality holds for every $v$.

**Certificate theorem.** For natural numbers $\mu,K$ the following two assertions are equivalent.

* Every essential path of length $t$ on $n$ disks satisfies $\mu n\le t+K$.
* There is a nonnegative integer function $F$ on all requests with $F(\varnothing)\le K$ and
  $$
   \boxed{F(W)-F(U)\ge\mu-v\quad
             \text{whenever }W\xrightarrow{1,v}U.} \tag{3}
  $$

Summing (3) while inserting disks from largest to smallest proves sufficiency. Conversely $\mathcal A$ is the pointwise least possible certificate. The [Lean proof](../../lean/HanoiReplayGates.lean) takes the least natural bound for each word, so it does not even require an explicit finiteness estimate. See `least_price` and `support_iff`. For a function nonincreasing under additional observations only $1\le v<\mu$ requires checking. In particular, for weight four there are three insertion lengths. At an attaining path any sharp certificate has equality at every insertion because all slacks and the last price are nonnegative.

For the six-peg slope-eight line the target in (3) is $F(\varnothing)\le365$. This would handle that line directly. Alternatively one can strengthen the slope-four gate cost used in [the cut for slope eight](prescribed-clearance.md). The weight in that approach is **four**. These are separate applications. Obtaining the FS supporting lines at every slope would imply tower optimality by [propagation](general-peg-propagation.md).

## 3. Exact locality threshold for detecting zero

For $T\subseteq P$ the restricted word $W|_T$ takes **intersections** with $T$, including singleton observations. A path confined to $T$ is a valid path on $P$ precisely when it realizes this restriction.

For $p\ge2,\ \mu\ge2$ put $h=\min(p,\mu)$. Then

$$
 \boxed{\mathcal A_{P,\mu}(W)>0
  \ \Longleftrightarrow\
  \exists T\subseteq P,\ |T|=h,\quad \mathcal A_{T,\mu}(W|_T)>0.} \tag{4}
$$

A positive total has at least one positive disk. It makes between one and $\mu-1$ moves and visits at most $\mu$ pegs. Keep only that disk. The converse uses the same path on the full board. In fact positivity is equivalent to feasibility of just one such disk. This determines whether the value is zero, not its magnitude.

There is a quantitative, generally nonsharp, upper bound. For $h\le r\le p$,

$$
 \binom{p-h}{r-h}\mathcal A_{P,\mu}(W)
 \le\sum_{|T|=r}\mathcal A_{T,\mu}(W|_T). \tag{5}
$$

Use an optimum with positive disks only. For each $T$ keep the disks whose entire itineraries are in $T$. Each disk survives in at least the factor on the left many projections. The same proof works with nonnegative fractional weights covering each possible support to weight one.

### Why $h$ is necessary

Suppose $p\ge3$. Choose $\mu$ consecutive phases with distinguished pegs $g_1,\ldots,g_\mu$ covering $h$ different pegs and $g_i\ne g_{i+1}$. In phase $i$ repeat $2\mu-1$ rounds of pairs on $P\setminus\{g_i\}$, each round covering all those pegs. Each phase can be a walk of one larger disk. Neighboring walks can join at a peg outside both distinguished pegs. Denote this word by $W$. Insert $g_i\to g_{i+1}$ at each phase boundary, obtaining $U$.

* On any set of fewer than $h$ pegs some phase covers the entire set in each round. A disk confined there would have to move within each round, giving zero price for both words.
* On the full board the indicated disk earns one. Two positive disks together make at most $2\mu-2$ moves. Thus in each phase there is a round during which neither moves. Both must be on $g_i$ together. Between consecutive such instants a two-disk tower transfer costs at least three, so at least $3(\mu-1)>2\mu-2$ moves would be required. One positive disk alone needs at least $\mu-1$ moves. Consequently $\mathcal A(W)=1$. By (3), $\mathcal A(U)=0$.

For two pegs use the empty request and insert one move. Thus no smaller subset size suffices in (4). In particular, at slope eight on six pegs even knowing the exact scalar values on **all proper subsets** may fail to detect a positive value. This obstruction uses words with long repeated phases. It does not presume that such a word occurs in a shortest counterexample.

The same construction rules out an additive price made of local functions on supports smaller than $h$, each nonnegative and nonincreasing under adding observations or enlarging their sets. For each local term choose a restricted word bringing it within $\varepsilon$ of its infimum over projections of pair words. In a phase whose distinguished peg is outside that support, include that restricted word as a subsequence, expanding its nonempty letters to pairs when needed. For singleton supports use one more peg available in the phase. Empty letters can also be dominated by pairs. All these choices can be combined because there are finitely many terms. Each term can then decrease by at most $\varepsilon$ through insertion. The total decrease can be made less than the required one in (3). This argument imposes monotonicity on each summand individually. It leaves room for interactions or time information shared between supports.

## 4. An eleven-letter witness at weight four

Take four distinct pegs $A,B,C,D$. Use the following word and insert the three parenthesized letters to obtain $U$.

$$
\begin{aligned}
 W &= AB,\ BC,\ CD,\ AD,\ AC,\ BC,\ BD,\ CD,\ BC,\ AB,\ AD,\\
 U &= AB,\ BC,\ (DB),\ CD,\ AD,\ AC,\ (BA),\
       BC,\ BD,\ CD,\ BC,\ (AC),\ AB,\ AD.
\end{aligned}
$$

The added disk follows $D\to B\to A\to C$. Every price satisfying (3) obeys $F(W)\ge F(U)+1$ by the [Lean lemma](../../lean/HanoiReplayGates.lean) `Example.price_gap`. In contrast, all exact scalar prices on at most three pegs agree between $W$ and $U$, even if embedded into five or six pegs.

Here are the minimum numbers of moves by one disk on the indicated pegs before requiring activity. Scan a word with the set of possible stationary pegs. Intersect with the allowed set at each observation. Whenever it empties, make a new segment at this observation, counting one move. This greedy segmentation is optimal because the first segment of any solution ends no later than the longest possible first segment. A completely forbidden observation is infeasible.

| Pegs | $W$ | $U$ |
|---|---:|---:|
| ABC | 4 | 6 |
| ABD | 4 | 6 |
| ACD | 5 | 6 |
| BCD | 6 | 7 |
| ABCD | 3 | 6 |

The four triples all have zero price. Any pair among the four occurs in both words. For a triple with two of the four pegs and an unused peg, both values are eight. At the observation of that pair every disk is on the unused peg. A largest move on either side, viewed from the observation, costs at least $2^{n-1}$ through that move, and this is attained by reversing a clearing onto the unused peg before all observations. Thus the maximum is $\max(4n-2^{n-1})=8$ for positive $n$. With at most one used peg the words reduce to identical requirements after removing empty letters and repeated identical observations.

On four pegs the unique positive single-disk route through $W$ is the displayed insertion, including its three gaps. The [checker](../../checks/verify-replay-gates.py) enumerates all directions and times through three moves. The resulting $U$ permits no further positive disk. Thus the exact four-peg values are one and zero.

Both words arise on legal paths with every disk making at most three moves. Number six disks in increasing size, start at $(D,D,B,C,B,B)$ and play

$$
 3:BA,\ 4:CB,\ 1:DC,\ 2:DA,\ 1:CA,\ 4:BC,\
 5:BD,\ 4:CD,\ 6:BC,\ 1:AB,\ 2:AD .
$$

Insert the new disk as the smallest to realize $U$. This witness rules out computing a valid price at weight four solely from the exact scalar prices of all one-, two- and three-peg restrictions. It does not rule out a proof retaining their relative observation times, and it is not a violation of $Q_6$.

On five pegs the [intermediate-board criterion](replay-center.md) yields $\mathcal A_{5,4}(U)=24$ and $\mathcal A_{5,4}(W)\ge25$. On six pegs with a spare peg it gives $\mathcal A_{6,4}=35$ exactly when the one-disk cost on the remaining five pegs is at least four.

## 5. Reproduction

~~~sh
lake build HanoiReplayGates
lake env lean checks/CheckReplayGates.lean
python -S checks/verify-replay-gates.py
~~~

The checker plays both paths, enumerates the unique insertion and tests 42 repeated-phase examples. The proof for unbounded peg counts is the argument above.
