# How the five-peg cutoff is proved

[English home](../../README.md) · [Guide to the research notes](README.md) · [日本語の上限証明](../five-peg-explicit-cutoff.md) · [日本語の有限段の計算](../five-peg-certified-levels.md)

## The Lean theorem

Suppose a tower of $n$ disks on five pegs can be transferred in fewer than $F_5(n)$ moves, and every smaller tower requires at least its Frame–Stewart count. Lean proves $n\le 11{,}478{,}429{,}700$. Thus a proof of the lower bound at **every** size through this cutoff would give the lower bound for every tower. The conjecture still requires that finite proof. [Final Lean theorems](../../lean/HanoiReplayCutoff.lean)

The [four-peg replay proof](../../lean/HanoiReplayFourExact.lean) supplies both inputs of `least_failure_le_cutoff_from_four_pegs` in [HanoiLargeLevel](../../lean/HanoiLargeLevel.lean). The resulting theorems use neither an external distance hypothesis nor the five-peg replay estimate `QFive`.

| Declaration in `Hanoi.Replay` | Result |
| --- | --- |
| `four_frame_stewart`, `four_grosu` | Optimal tower transfers at all sizes and the exact essential cost from three disks on. |
| `least_failure_le_cutoff` | The first five-peg failure has at most 11,478,429,700 disks. |
| `counterexample_in_range` | Any failure implies a failure within the cutoff. |
| `finite_reduction` | Equality of tower distances with FS costs at all sizes is equivalent to equality through the cutoff. |

### Earlier proof using Bousch’s distance inequality

| Lean declaration | What to look for |
| --- | --- |
| `Hanoi.Grosu.BouschDistance` | The precise external hypothesis about a legal four-peg path. [Definition](../../lean/HanoiBousch.lean) |
| `Hanoi.Grosu.four_tower_of_bousch` | The four-peg tower transfer lower bound, deduced from the metric hypothesis. [Proof](../../lean/HanoiBousch.lean) |
| `Hanoi.Grosu.four_essential_of_bousch` | The lower-bound direction of Grosu’s Theorem 5, for every $y\ge3$. [Proof](../../lean/HanoiGrosuFour.lean) |
| `Hanoi.Grosu.five_tetrahedral_of_bousch` | The five-peg estimate needed at tetrahedral sizes, for every $w\ge7$. [Four-to-five-peg induction](../../lean/HanoiGrosu.lean) and [specialization](../../lean/HanoiGrosuFour.lean) |
| `Hanoi.MarkProblem.least_failure_le_cutoff_from_bousch` | Applies to the *first* failure and bounds its size. [Proof](../../lean/HanoiLargeLevel.lean) |
| `Hanoi.MarkProblem.all_sizes_of_finite_check_from_bousch` | Takes the metric hypothesis and the finite check as arguments and gives the tower lower bound for all sizes. [Proof](../../lean/HanoiLargeLevel.lean) |

### What Bousch supplies

Number disks from zero, smallest first. Write $U_v=v(v+1)/2$. For a level $L$, a disk of rank $i$ with $U_v\le i<U_{v+1}$ has weight $w_L(i)=2^{\min(L,v)}$. Suppose a legal four-peg path ends with two distinct pegs $P,Q$ empty. Bousch bounds the weight initially on $P$ by

$$
\sum_{i\text{ initially on }P} w_L(i)
\ \le\ \text{number of moves} + L2^L+1-2^L .
$$

The earlier proof takes this inequality for all $L$ as its literature input. Bousch’s proof of the inequality itself remains to be formalized here. The original is in French, and Grosu states the result in English as Theorem 7. [Bousch, Theorem 2.9](https://www.imo.universite-paris-saclay.fr/`thierry.bousch/preprints/revespzl.pdf#page=7) · [Grosu, *A new lower bound for the Towers of Hanoi problem*](https://arxiv.org/pdf/1508.04272)

### How Grosu’s bounds enter

An *essential path* moves every disk at least once. Both endpoints are free. Write $\Gamma_p(y)$ for the minimum length of such a path on $p$ pegs with $y$ disks. Cutting a four-peg path at a move of its largest disk leaves the smaller disks on at most two pegs. The proof uses their bottom disks to identify portions of the forward and reversed paths on which to charge the weights in Bousch’s inequality. It obtains $\Gamma_4(y)\ge\lfloor(F_4(y)+7)/4\rfloor$ for all $y\ge3$. Division in the Lean statement is natural-number division. [Four-peg proof](../../lean/HanoiGrosuFour.lean)

The induction on peg and disk counts uses a splitting lemma. If $\Gamma_p(a)\ge G$ and $\Gamma_{p-1}(b)\ge G$, then $\Gamma_p(a+b)\ge2G$. Combining this with the four-peg bound gives $\Gamma_5(T_w)\ge(w-1)2^{w-6}$ for $w\ge7$, where $T_w=\binom{w+2}{3}$. These are the five-peg estimates the cutoff needs. [Splitting lemma and induction](../../lean/HanoiGrosu.lean)

### How a short transfer leads to a contradiction

1. Cut the tower transfer at the largest disk. Before its first move and after its last move, the smaller disks must clear two pegs. Reversing the latter path gives a second evacuation. A transfer shorter than $F_5(n)$ therefore gives a shortest evacuation of the $n-1$ smaller disks with length less than $(F_5(n)-1)/2$. [Transfer and evacuation](../../lean/HanoiRoundTrip.lean)
2. In the case with three occupied destination pegs, choose the smallest of their three bottom disks. Let $P$ be its peg and $r$ the number of disks up to and including it. Larger disks avoid $P$, so their moves can be projected onto four pegs. The small disks determine $L$ by $T_L\le r-1<T_{L+1}$. For a first failure above $T_{4098}=11{,}478{,}429{,}700$, the proof gets $L\ge4096$. [Four-peg projection](../../lean/HanoiTracking.lean) · [Level estimates](../../lean/HanoiLargeLevel.lean)
3. Let $\ell$ be the number of small-disk moves and $d=F_5(r)-\ell$. The argument splits according to whether $d\le40\cdot2^L$. In the small-deficit case, bounds for preparing a tower and reusing a peg pay for the last part of the path. [Preparation](../../lean/HanoiPreparation.lean) · [Endgame](../../lean/HanoiEndgame.lean)
4. For a larger deficit, remove small disks from the *count* $r$ until $\ell\ge F_5(r-z)$ or the prescribed cap $Z$ is reached. Call the first such index $z$. Here $z\ge41$. After the chosen bottom disk first moves, all $r-1$ smaller disks must move. An essential-path bound then gives $z\le\lfloor5L^2/12\rfloor+L+2<Z$, ruling out saturation. [The bound on the cut](../../lean/HanoiSaturated.lean)
5. Mark the actual evacuation path and let $B$ be the resulting block count. For $41\le z<400$, a finite table supplies a split $j\le430$. For $400\le z<Z$, take $j=z+1$. In both cases $z<j\le U_L$ and $(B+1)F_4(j)\le(j-z)2^{L-1}$. This pays for moving a four-peg tower of $j$ disks at the block boundaries. Comparing the resulting split with the Frame–Stewart recurrence rules out the short evacuation. [Finite table](../../lean/HanoiIntervalBound.lean) · [Cost along the marked path](../../lean/HanoiInteriorMarks.lean) · [Assembly of the cutoff](../../lean/HanoiLargeLevel.lean)

## The smaller cutoff

The manuscript also handles levels $52\le L\le4095$ with a Node.js program. A level indexes the number of small disks at a chosen destination. It can represent many tower sizes. The checker tests inequalities for large deficits and for the last few marked intervals at each level. These checks and their conversion to a disk count are outside the Lean theorem above. [Integer checker](../../checks/verify-five-peg-cutoff.cjs) · [Detailed manuscript in Japanese](../five-peg-certified-levels.md)

Run the following commands from the repository root. The first is a one-level example. The second checks all 4,044 levels.

~~~sh
node checks/verify-five-peg-cutoff.cjs 52 52
node checks/verify-five-peg-cutoff.cjs
~~~

Both `misses.large` and `misses.terminal` should be zero. For the single-level example the reported size bound is explicitly conditional on excluding all higher levels. When levels 52 and above are excluded, the size conversion also checks the necessary parts of levels 50 and 51. For the full run, look for `largestPossibleFirstSize: 23652`. The endpoint also uses the four-peg cap supported by the [separate DRAT certificate](through-35.md#reproduction-and-scope). A failed level gives exit code 1. [Output logic](../../checks/verify-five-peg-cutoff.cjs)

After excluding all $L\ge52$, a candidate above $T_{52}$ must have $r\le T_{52}=24{,}804$ and $n\le T_{54}=27{,}720$. For $T_i<r\le T_{i+1}$ the manuscript uses

$$
H_5(n)\ \ge\ F_5(r)+2\gamma_i+F_4(n-r)+1 ,
$$

where $\gamma_i$ bounds $\Gamma_5(T_i)$. Every one of the $r-1$ disks must move. Projecting onto the smallest $t\le r-1$ allows the checker to use the latest certified sample $t$ in that level. At the old endpoint of 26,456 only $r=24{,}804$ survived the coarse bound, and the sample at $t=24{,}631$ excludes it. This change alone lowers the cutoff to 26,450.

### Cutting at the second bottom disk

In the four-peg projection let $c$ be the smaller of the two final bottom disks. The $h$ disks larger than $c$ avoid its peg throughout and must transfer on three pegs. If $G(n-1)-G(n-2)=2^s$, the repeated-clearing bound and optimality at smaller sizes require $h\le s$ for a first failure. Here $s=\operatorname{level}(r+k)-1$ and $n=r+k+1$. [Three-peg restriction](../psi-five-repeated.md#three-outer)

Cut just before $c$ first leaves the starting peg $A$. Fix a parking schedule with at most $M$ placements and let $p$ count those already made. With $j$ virtual disks, the prefix clears two pegs for the $k-h-1+j$ disks smaller than $c$. In the suffix, including the move of $c$, all $k+j$ disks move. Both final bottom disks were still on $A$ at the cut, so a smaller disk remaining on either destination would block its eventual bottom. A disk on any other peg must move to reach a destination. Put one extra largest disk under the stack on $A$ and move it between the two empty pegs at the end. This makes the suffix an essential path on $k+j+1$ disks at the price of one move.

The same parking schedule works for any virtual height. Each half bounds a separate count of real moves, so its height can be optimized independently. For a finite set of heights $S$ containing zero, the real move count satisfies

$$
N\ \ge\ \min_{1\le p\le M}\left[
\max_{j\in S}\{e_4(k-h-1+j)-pF_4(j)\}
+\max_{j\in S}\{\Gamma_4(k+j+1)-1-(M-p)F_4(j)\}
\right].
$$

At the former endpoint of 25,001 disks, $r=24{,}804,\ k=196,\ h\le51$ and $M=7$. Even the common height $j=1{,}326$ requires at least $36{,}028{,}797{,}018{,}963{,}962$ real moves, above the available $32{,}791{,}834{,}786{,}791{,}423$. The checker tries separate triangular heights up to $U_{L+12}$ on small cells with $M\le16$. [Japanese derivation](../five-peg-certified-levels.md#second-bottom)

For $n>23{,}658$, the capped, interior and terminal tests pass at levels 50 and 51. Through level 49, the sampled bounds alone give $n\le23{,}631$. The checker also tries every $r$ at 23,632 and checks the subsequent increments. At 23,658 itself the level-51 cell $r=23{,}450,\ k=207$ survives the second-bottom test. With at most eight placements, the bound above is compatible with its budget only for $h=49$ or $50$ and $p=4$. The small-disk suffix supplies a further bound below.

### How many pegs hold small disks at the end?

Count the smallest final bottom $b$ among the $r$ small disks. If all of them finish on its peg, their projection is a full tower transfer. At a first failure $r<n$, this costs at least $F_5(r)$. The remaining disks independently cost at least $e_4(k)$, which together suffice for the target. This one-peg case is excluded at every size.

If the small disks finish on just two destinations, or any destination holds at most 20 small disks, the following disk deletion argument already gave 23,653 before using the four-peg cap.

Cut immediately before $b$ first moves. Every small disk moves in the suffix, since all three eventual bottoms still occupy the starting peg at the cut. Let $D$ count the small-disk moves in this suffix. If one destination holds at most $d$ small disks and $d\le r$, delete exactly $d$ small disks, including all those on that peg. Their deleted moves contribute at least $d$. Put $t$ new largest disks under the starting peg's stack. At the end, the two original empty pegs and the newly cleared destination can accommodate a three-peg transfer of these disks in $2^t-1$ moves. The result is an essential path, so
$$D\ge\Gamma_5(r-d+t)+d-(2^t-1).$$
The checker uses $d=20$ and $t=\min(46,k_l)$ at the lower corner of each level-51 cell. It evaluates the essential bound at a size below $n$, then subtracts one for the first move of $b$ already counted elsewhere. The conditional cutoff appears in the output field <code>atMost20SmallDisksOnOneDestination</code>. [Japanese derivation and remaining cell](../five-peg-certified-levels.md#small-destinations)

### Using the larger disks at both ends of the suffix

At the first departure of $b$, all $k$ larger disks are still on the source. At the end all are off it. Keep $t$ of these disks along with the $r$ small disks. The larger disks avoid the final peg of $b$, so their projected path visits at most $4^t$ configurations. Whenever this projection returns to a configuration, hold the larger disks still for that whole loop and replay all the small moves. The small disks can use every peg above the larger ones. At the next retained large move both the projected large configuration and the small configuration agree with the original move. Erasing loops leaves at most $4^t-1$ large moves and preserves both endpoints. Every retained disk therefore moves.

Put an extra largest disk underneath the source stack and move it between the two empty pegs at the end. If $D$ counts small moves from the first move of $b$ onward, this gives an essential path on $r+t+1$ disks in at most $D+4^t$ moves. Hence

$$D\ge\Gamma_5(r+t+1)-4^t.$$

For a cell with $k_l\ge1$ the checker chooses $t=\min(23,k_l-1)$ and evaluates the bound at $r_l+t+1<n$. Excess small disks can be projected away. It subtracts one for the first move of $b$, already counted in the cell budget. At the former endpoint $r=23{,}450,\ k=207$, the resulting upper bound on the real large moves is $30{,}913{,}868{,}926{,}550{,}016$. The test excludes all level-51 cells above **23,653** without any restriction on the final distribution. Level 50 was already checked above this cutoff. The cell $r=23{,}446,\ k=206$ at 23,653 survived this test.

### Combining the four-peg certificate with loop erasure

The new bound $\Gamma_5(m)\ge\max(m,2m-10,4m-50)$ applies at every size. In the final level-51 calculation the checker rebuilds the table from level 1, using this minimum at every tetrahedral size and interior sample. The level-51 lower bound increases from $197{,}272{,}177{,}232{,}314{,}369$ to $197{,}496{,}477{,}604{,}380{,}673$. The higher levels and terminal checks use the earlier table. The four-peg cap is a mathematical input to the numerical checker. [Certificate and counting argument](through-35.md)

At $r=23{,}446,\ k=206$, the upper bound on placements drops from eight to seven. The level-51 loop-erasure check now excludes every cell above **23,652**. The ordinary level-50 check passes above the same threshold and lower levels already give 23,631. At 23,652 the test still admits $r=23{,}445,\ k=206$ with eight placements. With the [argument through 39](five-peg-snapshots.md), the resulting interval for a smallest counterexample is **40 through 23,652**. [Integer checker](../../checks/verify-five-peg-cutoff.cjs)
