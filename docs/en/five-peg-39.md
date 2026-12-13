# A lower bound starting at 39 disks on five pegs

[日本語](../five-peg-39.md) · [Checker](../../checks/verify-five-peg-39.py) · [The 38-disk argument](five-peg-38.md) · [Recursive bound](five-peg-slope24.md)

The manuscript obtains

$$
\boxed{H_5(n)\ge24n-459\qquad(n\ge39)}.
$$

At 39 disks this leaves **477 or 479 moves**. The [subsequent proof using selected boards](five-peg-snapshots.md) rules out 238 moves and gives **479**. This page records the earlier reduction and the cap-five lemma. We use the [argument through 35](through-35.md), Bousch's four-peg theorem and the preceding path lemmas. The proof still needs independent review and full formal verification.

## 1. The cost of an indirect first landing

For $n\ge39$ suppose a shortest evacuation of $n-1$ disks costs $E\le12n-231$. Allow one extra move in this section, so $E\le12n-230$. The smallest final bottom is $r$ on peg $P$. The $k=n-1-r$ larger disks avoid $P$ and form the last two rank groups of sizes $s,h$. The source is $A$, and $e_p(j)$ denotes the minimum evacuation cost to clear two pegs from a tower of $j$ disks.

For $k\ge18$, $e_4(k)\ge12k-88$ by equality at 18 and subsequent increments of at least 16. The [recursion](five-peg-slope24.md) gives

$$
E\ge(8r-105)+(4r-24)+e_4(k)\ge12n-229 .
$$

For $k\le17$ apply the [preparation cut](five-peg-36-37.md) using $\Gamma_5(n)\ge4n-50$. After reserving $8r-105$ for the first group and charging the excess of the last three-peg transfer, the remaining allowance is

$$
L=8k-66-\sum_{j=0}^{h-2}(2^j-4)_+.
$$

The condition $B'=\lfloor F_4(s)/2\rfloor+\lfloor F_3(h)/2\rfloor\le L$ leaves respectively 3, 3, 4, 4, 4, 4 and 4 splits for $k=11,\ldots,17$ and none below 11. Always $L-B'\le15$. Merging either adjacent pair would require at least $8s+\lfloor F_3(h)/2\rfloor$ or $\lfloor F_4(k)/2\rfloor$, both above $L$. Thus the bottoms settle in rank order.

**Moving disk $r+1$ before $r$ settles costs at least 16 extra preparation moves in the first group alone.** At its first move $A\to Y_0$, let $Q$ hold disk $r$. The four pegs $A,Y_0,P,Q$ are distinct. Let $x$ smaller disks be on $P,Q$.

* The first group has already used $e_5(r)\ge8r-97$ moves. Also, the tower on the remaining peg cost $H_5(r-1-x)\ge8(r-1-x)-49$, and the $x+1$ disks on $P,Q$ cost at least $2x$ as only one disk per peg can finish after one move from the source.
* All $x$ must move again before $r$ settles, to clear $P$ and let $r$ leave $Q$. Just before its final move, smaller disks use at most three pegs. At most six of the $x$ can get there in a single move, one for each ordered pair of a starting peg and an ending peg.

The additional cost over $8r-105$ is at least

$$
\max(8,48-6x)+\max(x,2x-6)\ge16.
$$

Use $48-6x$ for $x\le6$ and 8 otherwise. The other two groups still need $B'$, giving a contradiction. The usual prefix peg exchange now forces $r$ to move directly from $A$ to $P$.

## 2. A common finite range

Return to $E\le12n-231$. Start just after the direct landing. The $N=r-1$ smaller disks each move $c_i\ge1$ times, since their final bottoms have only just landed or will land later. The larger disks cost $M$. A full gathering on $P$ would cost $H_5(r)+e_4(k)>12n-230$ overall. Check this at $r=38-k$ using $16r-209$ and observe that the gap increases.

Use the [preceding notation](five-peg-38.md). Let $m$ be the minimum number of moves of a virtual smallest disk replaying the large moves on the four pegs other than $P$, including initialization.

$$
Y=\#\{c_i\le3\},\quad t=Y-9,\quad
w=\#\{c_i=1\},\quad z=\#\{c_i=3\},\quad U=\sum_i(c_i-4)_+.
$$

$$
d=2t-(3-w)-z-U,\quad
G_k(m)=\max_{0\le j\le10}(e_4(k+j)-mF_4(j))\le M\le C+d,\quad C=12k-90.
$$

Indeed $1+\sum c_i=4r-24-d$ and the prefix costs at least $8r-105$. A one-move disk avoiding $P$ is excluded by the split into two three-peg transfers and $d\le26$. Thus $w\le3$. [Extracting moves from three larger disks](five-peg-slope24.md) gives $d\le16$.

For $t>0$, $m\le5$. We have $C<G_k(5)$ and $C+16<G_k(3)$, so $d\ge1$ and $m\ge4$. The final-exit argument at 38 supplies at least $d+U$ three-move disks avoiding $P$, hence $m\le4$. For $d\ge4$, keep four in the projection to get $e_4(k+4)\le C+16+21$, impossible. For $d\le3$ only $k=11$ can have $G_k(4)\le C+3$, and then $d\ge2$. Keeping two yields $e_4(13)\le42+3+3+6=54$, below 56.

For $t\le0$ put $\lambda=3-w+z-2t$ and $\sigma=\lambda+U=-d$. For $k=16,17$ the bound $m\le8+U$ gives $M+m\le C+8<e_4(k+1)$. Otherwise $m\ge6$ and the cap-four argument at 38 gives

$$
r-20-t\le\sigma\le C-e_4(k),\qquad 38-k\le r\le20+C-e_4(k).
$$

This eliminates 11. For $k=12,13,14,15$ the upper limits on $r$ are 26, 30, 34 and 30. Throughout this range $M<G_k(6)$, so $m\ge7$. Let $p$ be the least integer with $G_k(p)\le C-\sigma$, a lower bound on $m$.

## 3. Testing subsets by endpoint

Write $i,j,f$ for the numbers of disks ending outside $P$ with two, three and four moves. Disks moving at most four times are light. The two-move disks ending inside use distinct unordered pairs of intermediate and initial pegs, as seen by reversing their moves. Hence $9+t-w-z-i\le6$.

Apply the [replacement from Section 4 at 38](five-peg-38.md) whenever a small disk keeps the starting peg occupied until a direct entrant's first exit. A direct disk enters $P$ on its first move and later leaves. Apart from two-move outsiders there are at most $g=3-w-i$ direct disks after replacements.

Extend the representative enumeration to cap seven and total excess at most 15, still with at most five representatives. Under cap four a score of seven requires a direct four-move outsider. For $p=7$ the light disks must therefore gather after omitting the direct four-move outsiders. Omit additional four-move outsiders to reach $b_0=\min(g,f)$ omissions. For $p\ge8$ let $b_0=0$ since all light disks must gather. A gathering in the modified path implies one in the original. With $l$ light disks, the capacities and costs give

$$
l-b_0\le19,\qquad f-b_0\le-t,\qquad i+j+f-b_0\le\lambda.
$$

The retained light disks cost $4(l-b_0)-21+\lambda$ and gathering requires $e_5(l-b_0)=4(l-b_0)-21$. The script checks the range of this equality.

For any selected subset let $I,O$ be its counts ending inside and outside, respectively. A gathering requires at least $e_5(|I|+|O|)$ moves by reversal. Each inside disk has budget $c$ and each outside disk at most $c-1$ before gathering. At most 3, 9 and 19 disks may have these budgets at most 1, 3 and 4 respectively.

For $p\ge8$ use the two additional gatherings from Sections 5 and 6 at 38. Add all but at most $g$ outside fives to the light disks, or add some inside fives. For the latter retain all inside fives when $p\ge10$. Otherwise omit all inside fives if $f,g>0$, and in the remaining cases omit up to $\max(0,g-1)$ if $j>0$, none if $j=0$. These follow from the direct starts needed for an eight-move marker without outside fives.

**A refined test.** Record the descending inside and outside count lists $I_0,O_0$ and the number $g_0$ of direct starts other than two-move outsiders for every minimal representative set attaining score at least $p$ in the relaxed model. Discard a requirement if another uses no more slots and fits into both lists. A list fits if it is no longer and each corresponding component is no larger. For thresholds 7 through 16 this leaves 10, 15, 19, 19, 20, 22, 19, 12, 5 and 2 requirements.

Drop any number of the highest counts in each endpoint class separately. Whenever the remaining $I,O$ have cap seven and $O$ is nonempty, require either the gathering conditions above or a recorded pair fitting $I,O$ with $g_0\le g$. Indeed if the disks never gather, replacements preserve this fact and some inclusion-minimal subset still has an outsider throughout. Replacements can only decrease counts. Thus some recorded pattern must fit.

The checker enumerates $-9\le t\le0$, $0\le w\le3$, $0\le z\le9+t-w$ and all partitions of $0\le U\le C-e_4(k)-\lambda$. As at 38 it also tests $8+U$ and $12+\sum(c_i-5)_+$ for the whole set and for cheapest subsets known never to gather. Every choice of heavy outsiders is considered with multiplicity. Of 82,219 initial profiles, 2,686 refinements specifying endpoints reach the new subset test and 43 pass it.

## 4. Starting the tracking late

Here we use the actual path before replacements. If a representative can be tracked up to an instant at cost $b$, one extra move can switch to any outsider, including one leaving $P$ at that step.

### Three ones and six twos

Suppose $w=3,t=z=0$. There are no outside twos and all nine stay on $P$ after entering. If some other disk enters by its third move, just before its next exit at least one of the nine is still outside by the cap-three capacity. Track that disk for at most two moves and switch at exit for a total at most three.

For $m\ge7$ all disks of cap five must gather. Otherwise each must at least visit $P$ since an avoider gives a marker of cost at most six. Take the earliest final exit of an outsider. If the preceding entry was by move three, the switch above and at most three further moves suffice. Hence that final exit is move five.

Just before it another disk is outside. If still awaiting its first entry it has spent at most four moves and can be tracked for five including initialization. Otherwise it must reenter, so its previous exit was by move four. Switch to it at that exit for three and follow at most two horizontal moves. Switching at the chosen final exit gives a total at most six, a contradiction. The required gathering eliminates 15 of the 43 cases.

The remaining 28 all have **$n=39,\ r=25,\ k=13,\ p=8,\ \sigma=10$**. The 24 smaller disks cost 85 and the large disks cost 56.

### Six two-move insiders eliminate 20 cases

All six pairs of pegs other than $P$ occur. In particular every possible starting peg has a two-move insider because the pair containing it and $A$ must occur.

Whenever any disk exits on its second or third move, at least one of the six is outside immediately before the exit. For an entry on move two, simultaneous presence would repeat a pair after reversing the prefix. For an entry on move one, consider the two-move insider on the same starting peg. If smaller, it cannot have settled on $P$ before the direct entrant arrived. If larger, it could not leave the starting peg until the entrant left. In either case it cannot settle on top of that entrant while the latter still needs to leave.

Thus immediately after such an exit every outsider can be reached at cost at most three. If the cap-five subset never gathers it has a minimal set of at most four representatives. Add this cost bound on exits at moves two and three to the ordinary tracking computation. On 1 to 4 disks it visits 6, 136, 2,346 and 36,496 states, with score at most seven. The extra switches may use real disks outside the representative set. This forces a gathering, violating its necessary conditions in 20 cases.

### Nine including a three eliminate five cases

Here $w=3,t=0,z=1$. Consider the earliest final exit among cap-five outsiders. Until then each of the nine currently outside can be tracked for at most three moves. Before its first entry a disk still owes a move. A three-move disk between visits entered directly and left on its second move, so we can follow the waiter on its starting peg until the exit and switch.

Thus for a disk outside the nine entering by move three the cap-three capacity allows a switch at its exit for at most four. If this is the chosen final exit, at most three moves remain. A three-move outsider itself entering directly also allows the waiter switch. Consequently the chosen exit has no later move of that disk. Just before it, any other cap-five outsider still awaiting entry costs at most five to track. One awaiting reentry costs at most four at its previous exit plus at most two more. Switching at the chosen exit gives at most seven. This forces a gathering, eliminating these five cases as well.

### Five outside sixes eliminate one case

Here $w=3,t=z=0$. The 19 insiders have cap four and cost 55. Adding one outside six gives $61<e_5(20)=63$, so this set never gathers. The six alone gives cost seven if it avoids $P$. If its last entry was by move three, the nine allow switching for three followed by at most four moves. Otherwise at most one move follows the final exit. Just before it some insider is outside, reachable for at most four by tracking from the start or by switching at its previous exit. One switch and at most one more move suffice.

## 5. A cap-five evacuation lemma and the last two cases

Projecting the last two cases onto the 21 insiders and reversing would evacuate a tower in at most 72 moves with at most five moves per disk. We rule this out by a more general lemma.

**Lemma.** With at most five moves per disk, evacuating 20, 21 or 22 disks on five pegs costs at least 65, 73 or 81 respectively.

| Disks $q$ | Ordinary cost $e_5(q)$ | Assumed upper bound | Preparation allowance $K$ | Rank split |
| ---: | ---: | ---: | ---: | --- |
| 20 | 63 | 64 | 31 | (11,6,3) |
| 21 | 71 | 72 | 35 | (12,6,3) |
| 22 | 79 | 80 | 39 | (13,6,3) |

Assume the stated upper bound and choose a shortest evacuation with cap five. Fixing the largest visitor on an allowed peg only deletes moves, so no larger disk visits a final bottom's peg.

Write $b,s,h$ for the rank groups. The final three-peg group has at most three disks since a four-disk transfer needs eight moves of its smallest disk. In the second group the $s-1$ smaller disks must evacuate on four pegs before their bottom departs and each must move again. The cap-four capacity gives $s\le6$. Thus $b\ge q-9$. The preparation allowance from $\Gamma_5(q+1)\ge4(q+1)-50$ is $K=e_5(q)+2-(4(q+1)-50)$. Only the splits in the table survive. Either merging adjacent groups or moving the next disk before the first or second bottom settles requires more than $K$. Hence each bottom moves once. Deletion of returns before any larger disk moves, or a prefix peg exchange at the last landing, preserves the cap.

Once $b$ lands, let $M_0$ count the nine larger disks' moves and $S_0$ the smaller group's moves including the landing. Then
$$
M_0\ge e_4(9)=24,\qquad
S_0+M_0\le e_5(q)+1-e_5(b-1)=4b+1 .
$$
A one-move disk avoiding the landing peg forces at least 46 large moves, whereas $M_0\le4b+1-b\le40$. Hence at most three one-move disks occur among the $b-1$, and $M_0\le4b+1-(1+2(b-1)-3)=2b+5\le31$.

Suppose the $b-1$ disks never gather on the landing peg. They have cap four on this suffix and give tracking at cost at most seven. This excludes $M_0=24$ since $G_9(7)>24$. Put $d_0=4b-24-S_0\ge M_0-25$.

* For $M_0=25$, positive $t$ would give tracking at cost at most five, contradicting $G_9(5)>25$. Otherwise $d_0\ge0$ forces $w=3,t=z=0$. Since $G_9(6)=26$ we need at least seven moves. Section 4 then forces a gathering.
* For $M_0\ge26$ the deficit $d_0$ is positive. Thus $t>0$, giving tracking at cost at most five. Since $G_9(3)>31$ the cost is at least four. As in Section 2 at least $d_0$ three-move disks avoid the landing peg, so tracking costs at most four. Then $G_9(4)=28$ forces $M_0\ge28,d_0\ge3$. Keeping three avoiders gives $e_4(12)\le31+5+9<48$, impossible.

Therefore the $b$ disks gather. The identity $H_5(b)+e_4(9)=e_5(q)$ leaves at most one extra move. Reading the prefix before disk $b$ moves and reversing the segment from its landing to the gathering gives two evacuations of $b-1$ disks to the same board. At least one has length exactly $e_5(b-1)$. Every disk moves on both sides, so each side has cap four.

On the exact side, at least $b-10$ disks use four moves by the cap-three capacity, and at most three move once. The sum forces **three ones, six twos and $b-10$ fours**. A disk moving once from a tower is a bottom at the cut. Those three ones exhaust all bottoms. But any disk moving four times on this side must move once on the other side by the overall cap of five, making it a bottom on the same board. This contradiction proves the lemma.

We conclude $E\ge12n-230$ in the original problem, hence **$H_5(n)\ge24n-459$**. At 39 the FS upper bound is 479, two moves higher.

## 6. Allowing 238 moves at 39 disks

Since $H_5(39)=2e_5(38)+1$, ruling out 477 amounts to excluding $E=238$. Here are partial results for that case. Section 1 still applies. Set $r=38-k$ and $C=12k-89$. We have $C+16<G_k(3)$, so $m\ge4$. Also $C\le G_k(5)$ with equality only for 11 and 12.

### Tracking cost four

Since $C<G_k(4)$, we have $d>0$ and $t>0$. Let $u$ count the small disks of cap three avoiding $P$. By [Section 3 at 38](five-peg-38.md) they cost three each and $u\ge d+U$. For $k\ge12$ use $G_k(4)>C+3$ if $d\le3$ and $e_4(k+4)>C+16+21$ otherwise.

At $k=11$ project to the $u$ disks on four pegs. The [certificate through 35](through-35.md) gives $d\le u\le10$. For $d\ge4$ we get $e_4(15)\le43+10+21<80$. For $d\le3$ and $u\ge2$ we get $e_4(13)\le43+3+3+6<56$. Hence $d=u=1,\ U=0$, and $G_{11}(4)=44$ forces $M=44$. An additional four-move avoider would give $e_4(13)\le44+3+3+4<56$.

This leaves **$r=27,\ k=11$, with exactly one of the 26 small disks avoiding $P$, using three moves**. Place this disk in one move and replay it with the large disks. The resulting evacuation has length $44+1+3=e_4(12)$ and must be shortest.

### Tracking cost five

Positive $d$ would give $u>0$, hence tracking at cost four. Thus $d=0$ and $k=11,12$.

Suppose $t>0$. Since $u=0$ we have $U=0$. At least $t$ disks of cap three finish outside. Just before the earliest final exit among them they and all disks of cap two are on $P$. Indeed a cap-three outsider cannot visit twice. Before first entry any of these disks has spent at most one move, giving at most four including initialization, switching and at most one move after the exit. Hence $j\le9-(Y-z)=z-t$. Using $d=U=0$ gives
$$
t\le i+j\le(3-w)+z-t=t.
$$
Thus $w+i=3$. The waiters and outside twos occupy one starting peg each.

Any other direct entrant is supported until its first exit by one of these three on the same initial peg. If that disk entered first, a waiter would prevent the later entry, and an outside two could be followed for two moves by switching from the later entrant at its exit. Thus an outside three cannot enter directly. The selected final exit has no subsequent move of that disk. Any inside three still outside just before it could be followed for at most three moves before first entry, or two between visits by switching from its support at its first exit. One switch to the selected exiting disk would still give at most four. This forces all $Y>9$ disks onto $P$ simultaneously, impossible.

For $t\le0$, the equality $d=0$ forces $w=3,\ t=z=U=0$. All nine ones and twos stay on $P$ once there. Suppose an outside four visits $P$. If two moves follow its final exit, switch from its waiter at that exit for a total of four. If at most one follows, just before the exit some member of the nine is outside by the cap-three capacity. Track it for at most two including initialization, switch and finish for at most four. Thus every outsider avoids $P$. There are at least $r-20\ge6$ of them. Keeping four gives $e_4(k+4)\le C+9+16$, impossible.

### Tracking cost at least six

Here $t\le0$. Apply Sections 2–5 with the new $C$. At each intermediate gathering tested in Sections 3 and 4, the budgets are $c_i$ for insiders and $c_i-1$ for outsiders. Even an outside six has budget five. Select the $q$ lowest budgets of at most five whenever possible for $q=20,21,22$. Section 5 requires their sum to be at least $e_5(q)+2$. Applying this lemma at the endpoint alone leaves 77 profiles. Applying it at intermediate gatherings eliminates another 35, leaving these 42. The number $p$ bounds $m$ from below. The counts describe move distributions and endpoints. The count test alone leaves the existence of actual paths undecided.

| $k$ | $r$ | $p$ | $\sigma$ | Range of $M$ | Profiles |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 13 | 25 | 7 | 6 | 56–61 | 3 |
| 13 | 25 | 8 | 11 | 56 | 39 |

For $t=0,\ w+i=3$ a further gathering is forced.

* If $m\ge7$, take all disks of cap five.
* If $m\ge8$, also take every outside six.

Write $a=5,6$ for the respective outside caps. Suppose the selected disks never gather. Each visits $P$, since an avoider gives tracking at cost at most $a+1$. Take the earliest final exit of a selected outsider. Until then any of the nine cap-three disks currently outside can be followed for at most three moves including initialization. Before first entry it has used at most two moves. Between visits it exited on move two after a direct entry, so its support gives cost two as in the case of tracking cost five.

For a disk outside the nine, an exit on move two likewise costs two to reach. For an exit on move three or four, the cap-three capacity leaves one of the nine outside immediately beforehand, giving cost at most four at exit. Thus if the chosen exit is on moves two through four this costs at most $\max(2+a-2,4+a-3)=a+1$ including subsequent moves. For a member of the nine with one move left after the exit, use the same direct support. An exit with no moves left is covered below.

Immediately before the chosen exit another selected disk is outside. Before first entry it can be followed for at most five moves including initialization, since an insider owes an entry and an outsider owes an entry and an exit. Between visits its most recent exit was by move four for the same reason. At most two horizontal moves followed an exit on move two and at most one followed an exit on move three or four. Thus tracking to the present still costs at most five. Switch once at the chosen exit. In the remaining cases the exiting disk owes zero moves for $a=5$ and at most one for $a=6$. This contradicts $m\ge a+2$.

This test eliminates all three profiles at $p=7$ and twelve at $p=8$. The **27 remaining profiles all have $r=25,\ k=13,\ p=8,\ \sigma=11,\ M=56$**. The projection onto the large disks is shortest since $M=e_4(13)$. The 24 small disks cost 86 moves after the landing. The prefix therefore takes exactly $238-56-86-1=95=e_5(24)$ moves.

## 7. Returning to the essential distance

The prefix for $k=11$ also has optimal length $238-44-(4\cdot27-24-1)=111=e_5(26)$. The table lists the optimal evacuations relevant to the two remaining cases. For an evacuation of $q$ disks, the final-landing cut deletes at most $e_p(q)+1-\Gamma_p(q+1)$ moves. To get the allowance $K$ use $4(q+1)-50$ on five pegs and [Grosu's bound](../../lean/HanoiGrosuFour.lean) $\lfloor(F_4(q+1)+7)/4\rfloor$ on four.

| Pegs | $q$ | $e_p(q)$ | $K$ | Possible rank splits |
| ---: | ---: | ---: | ---: | --- |
| 5 | 24 | 95 | 46 | $(24-s-h,s,h)$ |
| 5 | 26 | 111 | 54 | $(26-s-h,s,h)$ |
| 4 | 12 | 48 | 23 | $(9,3),(8,4)$ |
| 4 | 13 | 56 | 27 | $(10,3),(9,4)$ |
| 4 | 14 | 64 | 31 | $(10,4)$ |

On five pegs take $6\le s\le10,\ 3\le h\le4$. The table exhausts the splits with preparation cost at most $K$. Each exhausts the allowance and no merged split fits. Thus the bottoms settle in rank order. There is no room for any deleted move from a bottom's first departure up to its final landing, so each bottom lands in one move.

**Eleven large disks.** Replace each of the avoider's three moves and its initial placement by a transfer of a three-disk virtual tower. This costs $44+4F_4(3)=64=e_4(14)$. Hence the last group has size four. The large disks already occupy both destinations and all virtual disks are smaller, so the eleven real disks have rank split **$(7,4)$**.

Before the seventh smallest large disk lands, let $B$ be the number of large moves and $v$ the number of marker transfers including initialization. In the one-disk and three-disk replays this landing is that of disk eight and ten respectively. Equality in the preparation charges gives
$$
B+v=e_4(7)=16,\qquad B+5v=e_4(9)=24.
$$
Thus **$B=14,\ v=2$**. In the original five-peg evacuation the final-landing cuts delete 14 moves from the second group and $\lfloor F_3(4)/2\rfloor=7$ from the last. Appending a new largest disk leaves $44-14-7+1=24$ moves for these twelve disks.

All twelve avoid $P$. The three-move avoider from the first group is also retained, so the four-peg certificate allows at most nine of the twelve to move at most three times. At most six can move once, one per unordered pair. Thus 24 attains the minimum $6+2\cdot3+4\cdot3$, forcing **six ones, three twos and three fours**.

These are necessary conditions on a 238-move evacuation. The [next proof](five-peg-snapshots.md) shows they cannot be combined with the required small-disk moves.

## Reproduction

~~~sh
python checks/verify-five-peg-36-37.py
python checks/verify-five-peg-slope24.py
python checks/verify-five-peg-38.py
python checks/verify-five-peg-39.py
~~~

The final script imports the representative search from the preceding case. It checks the abstract paths, distributions, splits and inequalities. The path reductions, the extra switches, the common board in Section 5 and the exclusion of tracking cost five in Section 6 are manuscript arguments.
