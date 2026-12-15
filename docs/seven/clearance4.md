## Two cases of separation for arbitrary request words

[目次 / Index](README.md) · [主稿](frame_stewart_seven_ja.md) · [検証範囲](../seven-proof-review.md) · [English review](../en/seven-proof-review.md) · [原本と検算 / ZIP](../../output/review/frame_stewart_seven_proofs.zip)

Write $D$ for all pegs except $h$. Here the proposed inequality is

$$
 A_{p,\lambda}(W)\le\Delta_p(\lambda)+A_{p-1,\lambda}(W|_D). \tag{I}
$$

Requests may include $h$. In these two cases there is no condition on the cost of the one-disk route, and no hypothesis about any other essential-path line. If the requests omit $h$, the reverse inequality follows by gathering a smaller tower on $h$.

### Three pegs and every dyadic weight

Let $Z$ move all $n$ disks, with length $L$. The claim for $n\le 1$ follows from $\Delta_3(\lambda)\ge\lambda-1$. If all disks are simultaneously on $h$, read toward any move of the largest disk from that board. This costs at least $2^{n-1}$ moves, which gives the tower bound.

Otherwise some peg of $D$ is occupied at every board. In the projection to the largest two disks choose two consecutive moves of distinct disks. Their pairs are different. If the first disk is smaller its arrival blocks the same pair. If it is larger the second disk was off both ends of the first pair. Thus all $n-2$ smaller disks make a full transfer between two different pegs between these two moves. Including the endpoint moves, the interval costs at least $2^{n-2}+1$.

During the transfer the two largest disks stay on distinct pegs. Indeed the second disk could not be under the first when it has to move next, and if it is smaller the first move could not land on it. At least one of those pegs is in $D$. Follow it throughout the transfer and across whichever endpoint move does not involve its resident. At the other endpoint use any occupied peg of $D$. Extending this selection in both directions requires at most one further change per additional move. Since every chosen peg is occupied at its board, the selections at observations give a one-disk route. Thus

$$
 \max(1,\rho_D(W))\le L-(2^{n-2}+1)+1.
$$

The three-peg essential line $\lambda n-(2^{n-2}+1)\le K_3(\lambda)$ follows by maximizing the displayed expression over $n\ge2$. Subtraction gives

$$
 \lambda n-L\le K_3(\lambda)+1-\max(1,\rho_D(W))
 =\Delta_3(\lambda)+\lambda-\max(1,\rho_D(W)).
$$

The last summand after $\Delta_3$ is earned by one disk on $D$, adding a move after all requests if its route is constant. This proves (I).

### Four pegs at weight four

The accompanying program clearance4.cpp checks (I) for arbitrary words, including arbitrary sets, repetitions and coincident observations.

The gain is $4n-L$. First delete disks moving at least four times. This can only increase the gain, and the original requests remain satisfied. For a path of the remaining disks form its **free sets**. The letter at each board is the set of pegs carrying no disk, including the initial and last boards. A request word fits these letters precisely if it maps in nondecreasing order to supersets. Write $U\preceq V$ for this comparison of words of sets.

Empty sets may be dropped and adjacent nested sets replaced by the larger one. These changes preserve the comparison in both directions for words of nonempty sets. Empty requests impose no condition. If the reduced word is empty it permits no nonempty request.

Build paths in increasing order of disk size. An additional larger disk may start on any peg. Choose one to three moves in weakly increasing slots of the free-set word, requiring both endpoints to be free at that slot. Split a slot at each such move and subtract the new disk's current peg from every resulting letter, including those slots in which it makes no move. This is exact because a larger disk cannot obstruct any move of a smaller one.

Crucially, if $U\preceq V$, then every insertion into $U$ can be copied into $V$ with the same gain and output still ordered by $\preceq$. Use the images of its move slots. If several slots map to the same letter of $V$, keep their inner order. Each output slot of $U$ can then map to a part of its image with the added disk in exactly the same position. This also proves that reducing the word before insertion is harmless.

At fixed disk count keep only states undominated for gain and this comparison up to renaming pegs. Every retained state represents a real path up to equivalent word reduction, and every omitted path is covered by a retained one of at least the same gain. Start at zero disks with one full-set letter. Stop when the next layer is empty. No disk cutoff is supplied.

For each retained four-peg state of gain $g\ge15$, try each choice of $h$ and intersect its entire word with $D$. The three-peg table contains a path of gain at least $g-15$ accommodating the resulting requests. By transitivity it accommodates every projected word that fitted the original path. The omitted states cause no problem because all choices of the deleted peg were tested. This proves (I) since $\Delta_4(4)=15$.

~~~sh
c++ -O3 -std=c++17 clearance4.cpp -o clearance4
./clearance4
~~~

The check returned 50 three-peg states, 2,736 four-peg states, 1,620 projections and maximum difference 15. The layers became empty at 5 and 11 disks respectively. This is a computer-assisted proof, with the C++ implementation outside Lean.
