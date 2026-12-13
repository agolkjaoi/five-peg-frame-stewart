# Five pegs and 38 disks

[日本語](../five-peg-38.md) · [Reproduction script](../../checks/verify-five-peg-38.py) · [The preceding two cases](five-peg-36-37.md) · [Tracking inequalities](five-peg-slope24.md)

The manuscript obtains **$H_5(38)=447$**. Section 8 extends the resulting bound $24n-465$ to every $n\ge38$. It uses Bousch's four-peg result, the [argument through 35](through-35.md) and the preceding cases. The path reductions and the final peg-pair argument are mathematical proofs in the manuscript. The script checks a finite relaxation and the integer deductions. Independent review and end-to-end formal verification remain open.

## 1. Setup

Suppose a shortest evacuation of 37 disks costs $E\le222$. Use disk numbers 1 through 37 in increasing order. The smallest final bottom is $r$ on peg $P$. All $k=37-r$ larger disks avoid $P$. Cut just before disk $r$ first moves from the source $A$. The prefix costs at least $\lfloor F_5(r)/2\rfloor$. In the suffix disk $r$ moves $1+a$ times, each smaller disk moves $c_i\ge1$ times, and these $r$ disks together cost $S$. The larger disks cost $M$. Write

$$
Y=\#\{i:c_i\le3\},\quad t=Y-9,\quad w=\#\{i:c_i=1\},\quad
z=\#\{i:c_i=3\},\quad U=\sum_i(c_i-4)_+.
$$

$$
d=4r-24-S=2t-(3-w)-z-a-U,\quad
M\le C+d,\qquad C=222-\lfloor F_5(r)/2\rfloor-4r+24.
$$

Use the [rank splits and preparation cuts](five-peg-36-37.md) with

$$
K=223-(4\cdot38-50)-\sum_{j=0}^{h-2}(2^j-4)_+.
$$

Here $h$ is the size of the last rank group. The preparation bound leaves 26 splits, with $18\le r\le25$. For every split with $r\ge23$ the same merged-group and overlap tests as for 37 force disk $r$ to land directly on $P$ before any larger disk moves. We use $a=0$ only in this range.

By the [all-size argument](five-peg-slope24.md), $d\le26$. A one-move disk avoiding $P$ would give $M\ge\min_i(2^i+2^{k-i}-2)>C+26$. Thus all one-move disks touch $P$ and $w\le3$. Gathering all $r$ disks on $P$ would cost at least $F_5(r)+e_4(k)\ge223$ overall. Let $m$ be the fewest moves of a virtual smallest disk needed to replay the large moves on the four pegs other than $P$, starting on $A$ and finishing on an allowed destination. Replacing the disk by a tower gives

$$
G_k(m)=\max_{0\le j\le10}(e_4(k+j)-mF_4(j))\le M.
$$

Any single height giving a contradiction suffices.

## 2. The cases through rank 22

For $r\le20$ we have $C<e_4(k)$ and $k\ge14$, contradicting $S+M\ge4r-24+e_4(k)$ from the all-size proof. For $r=21,22$ we have $C+9\le e_4(k+1)$.

* If $t\le0$, follow disk $r$ up to its final landing, then use the general marker bound. This gives $m\le a+8+U$, so $m+d\le8$.
* For $t>0$, the extraction argument gives $d\le16$ and $G_k(4)>C+16$.
* For $t>0$ and $m\ge5$, counting outside intervals gives $m+d\le5+\min(2t,15-(m-4)t)$, even for nonpositive $d$. For $m=5,6,7$ the upper bounds on $d$ are 10, 6 and 4, all too small. For $m\ge8$ we have $m+d\le9$.

Equality in the last comparison requires $r=22,t=2,a=m-5,w=3$. Consider any one-move disk. If it enters $P$, it waits on its initial peg until disk $r$ lands. Follow it until then and switch to a five-move tracking of the disks with cap three, giving $m\le6$. If it leaves $P$, it does so before the landing and stays outside. Follow $r$ until just before landing and switch to this disk for $m\le a+1$. Both contradict equality.

## 3. Cutting at the first final exit

For $r=23,24,25$, start just after the direct landing. All $r-1$ smaller disks start on the three pegs other than $A,P$. The $w$ one-move disks enter $P$ and stay there. Call them waiters. They have distinct starting pegs. We use the [evacuation capacities](general-peg-move-capacity.md) of 9 and 19 disks for caps three and four. A set gathered on $P$ at any instant gives an evacuation by reversing its prefix.

### Positive $t$

At least $t$ disks of cap three finish outside $P$, and at all times at least one is outside. Hence $m\le5$. Since $C<G_k(5)$ and $G_k(3)>C+16$, we need $d>0$ and $m\ge4$.

Let $u$ count the cap-three disks avoiding $P$. Each uses three moves, or it could be tracked at cost at most three including initialization. Of the others finishing outside, those entering $P$ on their first move number at most $3-w$. A waiter on the same initial peg would hold that peg until the first exit. Tracking the waiter and then the exiting disk costs at most three. Two such entrants sharing an initial peg give the same saving, as the later one stays until the earlier one exits.

The remaining cap-three outsiders exit on their last move. Just before the earliest final exit with no subsequent move of that disk, all these remaining outsiders and all $Y-z$ disks of cap two are on $P$. Indeed before a first entry they have made at most one move, so we could track one of them and switch to the exiting disk at total cost three. A cap-two outsider cannot already have exited. If there is no such exit, all cap-two disks end on $P$. Capacity therefore gives

$$
t\le u+(3-w)+9-(Y-z),\qquad u\ge d+U.
$$

Thus $m\le4$. For $d\le3$, $G_k(4)>C+3$. Otherwise keep four disks avoiding $P$ in the large projection. [Preparing their initial positions](general-peg-fifth-disk.md) costs at most nine moves, and their actual moves cost twelve. This yields $e_4(k+4)\le M+21\le C+16+21<e_4(k+4)$.

### Nonpositive $t$

Put $\lambda=3-w+z-2t$, $\sigma=\lambda+U=-d$, $n_s=r-1$. Call a disk light for $c_i\le4$ and heavy otherwise. Write $h'$ for the number of heavy disks. We have $M\le C-\sigma$ and $m\ge6$ since $C<G_k(5)$.

Let $O$ be the light disks finishing outside. Capacity gives $|O|\ge r-20-h'$. All light disks visit $P$, since otherwise five marker moves would suffice. Cut just before the earliest final exit by a member of $O$ with at most one further move. At this cut the following facts hold.

1. Every cap-two disk ending inside is inside, and every member of $O$ has already entered. Otherwise track it for at most two moves, switch at the exit and use at most one more move. With initialization this costs at most five.
2. Members of $O$ outside at the cut have either already made a final exit with two moves left or are between two visits. Both types entered directly. With two visits they use four moves on contacts and stay still between visits.
3. These exceptions together with cap-two members of $O$ number at most $3-w$. A waiter on the same initial peg could be followed to the first exit. For a final exit at most two moves remain. In the two-visit case switch again at the cut. In both cases five moves suffice. Two of these disks on the same initial peg also work, by following the later entrant until the earlier one exits.

Each member of $O$ inside at the cut has made at most three moves. Including the cap-two disks ending inside therefore gives $|O|\le9-(Y-z)+(3-w)$. If the cut does not exist, all members of $O$ are direct entrants with two moves after exiting, and the same inequality holds. Since $h'\le U$ we obtain

$$
\sigma\ge r-20-t .
$$

For $r=25$ this contradicts $\sigma\le C-e_4(k)=3$. For $r=23,24$ it forces $M<G_k(7)$, so **$m\ge8$**.

## 4. A finite model with terminal conditions

Choose an inclusion-minimal set having someone outside at all times. Each member must at some instant be the sole outsider. The two smallest of $s\ge2$ members each need at least $2s-3$ contacts with $P$ by the [minimal set argument](five-peg-36-37.md). With cap seven, $s\le5$.

Call a disk **direct** if its first move enters $P$ and it later exits. A waiter is excluded. An outside five is a disk with five moves ending outside. The same convention applies to other counts and to disks ending inside. The following finite checks use total excess $U\le11$.

| Condition | Conclusion |
| --- | --- |
| Cap four, five or six | $m\le7,10,13$ respectively |
| Cap five, every five starts with an outside-to-outside move and ends outside | $m\le7$ |
| Cap five, no outside five | $m\le9$. For $m\ge8$ one needs a direct outside four, or a direct inside five together with an outside four or a direct outside three |
| Cap six, $m\ge13$ | At least three sixes and a direct disk |
| Cap seven, $m\ge15$ | At least two sevens and a direct disk |
| Cap seven, $m\ge16$ | At least three sevens |

The state records the stack on $P$, the individual counts, which disks entered on their first move, and which disks have yet to be sole outsiders. Allow every horizontal move outside $P$ and any entry or exit with no smaller member on $P$. For tracking, record the least cost and the set of representatives attaining it. Initially all attain one. Remove the moving disk from that set. If the set empties, increase the cost by one and refill with every current outsider. A switch from any previous cheapest representative reaches any current outsider for one move. Otherwise some cheapest representative stayed still.

At equal state and equal set of cheapest representatives retain the largest cost. To bound future contacts, between two prescribed stacks one must pop and rebuild through the largest differing rank. Minimize the resulting sum separately for each disk over orders of the remaining sole-outsider visits. Prune if even this lower bound exceeds the cap or excess limit. Test all possible stopping points once the visits are complete. The state counts for sizes 1 through 5 are 8, 1,268, 78,802, 732,470 and 115,611.

**Using an occupied starting peg.** If another small disk holds a direct entrant's starting peg until its first exit, replace the initial stay on $P$ by remaining on the starting peg and making a horizontal move at exit. This removes one move. Removing a stay relaxes the stack constraints. The real peg was blocked throughout, so the marker works for the actual large moves. Apply this to all such entrants using their original supports. Only one marker is replayed. A gathering in the modified model implies a gathering in the original path.

At most one unreplaceable direct entry per initial peg is possible, counting waiters against these slots. If there were two, the later entrant would support the earlier one until it exited. A two-move outsider must use a slot since a support would give tracking at cost two. When we use a necessary condition involving direct disks, apply it after these replacements. Counts can only decrease and no new direct disk appears.

## 5. Arithmetic and rank 23

Enumerate $-9\le t\le0$, $0\le w\le3$, $0\le z\le9+t-w$ and partitions of $0\le U\le C-e_4(k)-\lambda$ into positive excesses. For $r=23$ also test the general bounds $8+U$ and $12+\sum_i(c_i-5)_+$ on the whole set. If the cheapest $q$ disks together cost less than $e_5(q)$, they never all gather. Apply $8+U_{\rm selected}$ and any applicable uniform cap bound to them as well.

The $l=n_s-h'$ light disks must gather together with every outside five whose first move is horizontal or can be made horizontal. Otherwise seven moves suffice. At that instant the added disks still owe an exit, so all these disks have made at most four moves. There are at most 19 of them. Write $i,j,f,b$ for the numbers of outside twos, threes, fours and heavy disks. Then

$$
\begin{aligned}
i&\le3-w,\quad j\le z,\quad f\le9-Y,\\
i+j+f&\le\lambda,\\
b&\le19-l+(3-w-i)+\#\{c_i\ge6\},\\
e_5(n_s-i-j-f-b)+2i+3j+4f+5b&\le4n_s-21+\sigma .
\end{aligned}
$$

At the gathering every outside four still owes a move and can be counted with the cap-three disks. The light disks cost $4l-21+\lambda$ in total, with $e_5(l)=4l-21$ needed to gather them in the ranges tested. Reverse the disks ending inside for the last line.

| $r$ | Initial count profiles | Surviving refinements by $\sigma$, including outside counts |
| ---: | ---: | --- |
| 23 | 2,502 | 2 at 5, 46 at 8, 19 at 10, 905 at 11 |
| 24 | 386 | 3 at 6, 59 at 7 |
| 25 | 29 | None |

At rank 23 the 22 disks cost $67+\sigma$. Since $M\le75-\sigma$ and $e_4(15)=80$, we have $m\ge5+\sigma$. The following count conditions are checked by the script.

* At $\sigma=5$ there is a single heavy outsider and the maximum is five. Omit this outsider. The remaining 21 disks cost $67<e_5(21)=71$, hence never gather, and there is no outside five. Nine marker moves suffice.
* At $\sigma=8$ the maximum is six. Dropping one six leaves $69<71$. The remaining set needs marker cost at least 13, so at least four sixes were present originally. This forces $w=3$. All direct starts can then be replaced, contradicting the table.
* At $\sigma=10$ the maximum is seven. Dropping one seven leaves $70<71$. Cost at least 15 requires at least three sevens originally, again forcing $w=3$.
* At $\sigma=11$ the maximum is at most seven. Cost at least 16 requires three sevens, and $U\le11$ permits only three. Omit any one. The remaining 21 must gather as only two sevens remain. Their total cost is exactly 71 so they never move again. Using two different omissions puts all 22 on $P$ at the end, a contradiction.

## 6. Rank 24

Choose the exact multiset of heavy outsiders. Use their actual total in place of $5b$. There are $g=3-w-i$ available slots. All but at most $g$ outside fives must gather together with the light disks, giving a second capacity test.

Next keep all light disks and all **inside fives**. Apply the replacements. No outside five remains. If $f>0$ the remaining cases all have $g=0$, so the table forces a gathering. If $f=0$, failure to gather would require both a direct outside three and a direct inside five. In the presence of a direct outside three, at most $g-1$ direct inside fives remain. Omit these and a gathering is forced. A replacement can never create a direct outside three.

Thus when $j>0$ we can omit up to $\max(0,g-1)$ inside fives, limited by their number. For a uniform count omit the maximum allowed, discarding arbitrary extra fives if necessary. When $j=0$ omit none of the inside fives. If $a'$ disks are kept and all excluded disks together cost $B$ in the original path, the gathering and subsequent exits require

$$
e_5(a')+B+i+j+f\le4\cdot23-21+\sigma.
$$

Only $\sigma=7,t=z=0$ survives. All $4+w$ heavy disks are fives, and exactly three of these are the only outsiders. Reversing the remaining 20 disks gives an evacuation from $P$ clearing $P,A$ in 63 moves with these counts.

| Moves | 1 | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Number | $w$ | $9-w$ | 0 | $10-w$ | $1+w$ |

## 7. The last four possibilities for 20 disks

Relabel disks in the reversed evacuation from 1 to 20. Write $R$ for the source. Since $e_5(20)=63$, this is a shortest evacuation. The preparation cut and $\Gamma_5(21)\ge34$ give $D'\le63+1-34=30$. The only rank splits with preparation at most 30 are $(10,6,4),(10,7,3),(11,6,3)$, each with equality. Merging either adjacent pair exceeds 30. Thus the bottoms settle in rank order and there is no room for any deleted move starting with a bottom's first departure. Each bottom moves just once. Conversely a disk moving just once is a final bottom, since every larger disk was still on $R$ at its departure. Hence $w=3$.

A last group of four would transfer on three pegs with its smallest disk moving at least eight times. A second group of seven would have to evacuate its six smaller disks on four pegs before its bottom moved, with each moving again later. The cap-four capacity there is only five. Hence the groups are **$(11,6,3)$**, with bottoms 11, 17 and 20.

Just before disk 11 departs, ten smaller disks have used exactly $e_5(10)=19$ moves. Each has at least one move left so each has made at most four. At least one has made four by the cap-three capacity, and at most three have moved once. The sum forces three ones, six twos and one four in this prefix.

In the **whole evacuation** six disks move exactly twice. Each follows $R\to U\to V$ with three distinct pegs. No two use the same unordered pair $\{U,V\}$. In the same direction the smaller blocks the larger's arrival first on $U$, then on $V$. In opposite directions the smaller must vacate $U$ before the larger goes there from $V$, but then blocks $V$. Thus the six disks exhaust the pairs among the four non-source pegs.

Let disk 11 land on $C$. The last two groups avoid $C$ and can use at most three pairs. The first group can supply only the three disks that had moved once at the cut, since every smaller disk must move again. Both bounds are tight. Each of those three must move to $C$ from a different one of the other three non-source pegs.

Let disk 17 land on $D$. Before it lands, each of these three pegs must have been cleared of the first group. The landing clears $D$. The other two pegs must each receive a two-move disk in the second group before 17 departs. Indeed the third group avoids $C,D$ and supplies at most one pair, and the two other pairs both involve $D$, which cannot be an intermediate peg for these second-group disks.

At the cut for 11 the disk that had already spent four moves is above one of the three once-moved disks, each of which came straight from $R$ and is at the bottom of its peg. It must leave before that disk does. With only one move left, it has to go to $C$, the only destination with its bottom settled before 17 lands. Staying there blocks the larger disk underneath from making its required last move to $C$. This is impossible.

Therefore $e_5(37)\ge223$. Transferring 20 disks on five pegs in 111 moves and evacuating 17 on four in 112 attains 223. Consequently **$H_5(38)=447$**.

## 8. A bound for every size from 38 onward

The same proof yields

$$
\boxed{H_5(n)\ge24n-465\qquad(n\ge38).}
$$

In particular $471\le H_5(39)\le479$. [Counting by endpoint](five-peg-39.md) raises this by six, and [selecting boards](five-peg-snapshots.md) raises it by eight in total for every $n\ge39$. At 37 the line would give 423, exceeding the true 415, so the restriction matters.

Suppose $n\ge39$ and $E\le12n-234$. Put $r=n-1-k$. The [all-size estimate](through-35.md) $H_5(r)\ge16r-209$ gives at least $8r-105$ moves before the cut. Thus $M\le C+d$ with **$C=12k-93$**, independent of $n$.

For $k\ge17$ the [recursive bound](five-peg-slope24.md) gives $S+M\ge4r-24+e_4(k)$. We have $e_4(k)\ge12k-92$ by equality at 17 and subsequent increments of at least 16. Adding the prefix gives $E\ge12n-233$.

For $k\le14$, the preparation allowance from $\Gamma_5(n)\ge4n-50$ after reserving $8r-105$ for the first group is

$$
L=8k-70-\sum_{j=0}^{h-2}(2^j-4)_+.
$$

With $s=k-h$, require $\lfloor F_4(s)/2\rfloor+\lfloor F_3(h)/2\rfloor\le L$. There are no splits for $k\le11$ and respectively three, three and four for $k=12,13,14$. In all ten splits the merged allowances required are at least $8s+\lfloor F_3(h)/2\rfloor$ and $\lfloor F_4(k)/2\rfloor$, both above $L$.

For the [overlap test](five-peg-36-37.md), put $B'=\lfloor F_4(s-1)/2\rfloor+\lfloor F_3(h)/2\rfloor$. If disk $r+1$ moves early, let $x$ count the smaller disks above $r$ or on its final peg at that instant. Then $0\le x\le L-9-B'$ and $H_5(r-1-x)+2x\le8r-105+L-1-B'-x$. Substituting $\max(8v-49,16v-209)$ for $H_5(v)$ already contradicts this at $r=38-k$. The substituted left side grows by at least eight per disk. Thus the first landing is direct.

For $12\le k\le16$ the bound $16r-209+e_4(k)>12n-234$ holds at $r=38-k$ and the gap increases thereafter. This excludes a full gathering. The test excluding a one-move disk avoiding $P$ also depends only on $k$.

Use Section 2 for $k=15,16$ and the positive-$t$ argument of Section 3 for $k=12,13,14$. The constants are unchanged. In the latter three cases with $t\le0$ we have $r-20\le\sigma\le C-e_4(k)$. There is no case for $k=12$. For $k=13$ we need $25\le r\le27$, and for $k=14$ we need $24\le r\le31$. Rerun the count tests of Section 5, including the cheapest-subset test when $k=14$. In all eleven pairs there are zero surviving refinements. Every five-peg evacuation value used here involves at most 30 disks. Thus $E\ge12n-233$ as claimed.

## Reproduction

~~~sh
python checks/verify-five-peg-36-37.py
python checks/verify-five-peg-slope24.py
python checks/verify-five-peg-38.py
~~~

The last script checks the representative paths, rank splits, count profiles, marker prices and the ten-disk prefix arithmetic, and the finite tests of Section 8. The reductions to these tests and the obstruction using all six pairs are proved in the text.
