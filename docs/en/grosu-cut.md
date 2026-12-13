# What a first counterexample to Grosu's five-peg conjecture would require

[Japanese proof](../grosu-cut.md) · [Lean cut lemmas](../../lean/HanoiGrosuCut.lean) · [Arithmetic checks](../../checks/verify-grosu-cut.py)

An essential path moves every disk at least once, with both endpoints free. Let $\Gamma_p$ be its minimum length. Define $G_p(n)=n$ for $n\le p-2$ and $G_p(n)=(F_p(n)+2p-1)/4$ otherwise, using the Frame–Stewart cost $F_p$. [Grosu, Theorem 5 and Conjecture 6](https://arxiv.org/pdf/1508.04272) gives $\Gamma_4=G_4$ and proposes $\Gamma_5=G_5$. Suppose $n$ is the first failure on five pegs and $D=\Gamma_5(n)<G_5(n)$. The [argument through 35](through-35.md) gives $n\ge36$. Exact tower transfers at 36 to 39 do not imply these essential distances.

**If $V$ is the smallest number of distinct large disks visiting any one peg, then $n\le\binom{5V+3}{3}$.** The [subsequent proof](grosu-switch.md) gives an absolute bound on $n$. The two cut lemmas are formalized. The stronger estimates and the obstruction below are manuscript arguments. Run `python checks/verify-grosu-cut.py` from the repository root for the numerical tests.

## Two cuts

Number disks from 1 in increasing size. In a shortest essential path let $r$ be maximal such that some cut has all $r$ smallest disks moving on each side. The first move cannot be deleted, so its disk moves only once and $r<n$. Put $k=n-r$. The $r$ disks cost at least $2G_5(r)$ in total. For some $u+v=k-1$,

$$
 D\ge 2G_5(r)+1+G_4(u)+G_4(v). \tag{1}
$$

For the other disks, use the move $m$ that first completes the smallest $r+1$ disks. Its disk $s$ is stationary on peg $P$ before $m$. Some disk $d$ among the first $r+1$ is stationary on peg $Q$ after $m$, by maximality. These pegs differ. For $d=s$ they are the endpoints of $m$. A smaller $d$ could not be on the source. A larger $d$ has already moved and could not be under the stationary $s$.

Assign each disk above $r+1$ to one side on which it moves. A disk assigned to the first side avoids $P$ there, since a disk underneath $s$ would be unable to move. The second side similarly avoids $Q$. Project each assigned group onto four pegs. Disk $r+1$ contributes at least one move separately. The two cuts need not coincide, because the disk sets charged are disjoint. The Lean theorems `two_blockers` and `two_side_price` prove the distinct-peg property and the cost inequality, with lower bounds as parameters and disks indexed from zero.

## Keeping a few larger disks

At the original cut, each side has a large move, since otherwise one side alone would be essential. If $r=0$, take a cut with two nonempty sides. One side moves at least $\lceil k/2\rceil$ distinct large disks. Select any $j$ of these. Retain all moves of the small disks on this side. The selected large disks can all move at a total cost bounded by

$$
 C(j)=j\quad(0\le j\le2),\qquad C(j)=1+6\cdot5^{j-3}\quad(j\ge3).
$$

Keep one move of the largest selected disk. For the next one keep its last move before that event or its first move afterwards, preserving its position there. Once $w\ge2$ larger moves have been kept, preserve the next disk's positions at those events. Erase loops between consecutive events, using at most four moves per gap. If all prescribed positions coincide, one exterior move suffices if available. Otherwise retain one nonempty return between events, taking its first return and erasing interior loops to use at most five moves. The new total is at most $w+\max(4(w-1),5)$, giving 7 for $w=2$ and $5w-4$ for $w\ge3$. All retained moves occur at their original times. Later steps of this construction keep smaller disks in place at these times. Free endpoints are essential here.

Applying minimality on both sides gives the following replacement for $2G_5(r)$ in (1) when $k\ge3$, where $S$ counts moves of the $r$ smallest disks.

$$
 S\ge G_5(r+1)-1+
 \max_{0\le j\le\lceil k/2\rceil}\{G_5(r+j)-C(j)\}. \tag{2}
$$

The remaining four-peg sum is minimized at a balanced split, by convexity. At 36 disks the two tests allow only $15\le k\le34$, or $2\le r\le21$.

## How many large disks must visit every peg?

Use $T_L=\binom{L+2}{3}$, $U_L=\binom{L+1}{2}$, $T_L<n\le T_{L+1}$ and $\lambda=2^{L-2}$. If $k\le U_{L-1}+1$ then $r\ge T_{L-1}$ and the increments give $G_5(n)-2G_5(r)\le\lambda(k-U_L+L-1)-2<0$. Also $G_4(U_s)>G_5(T_{L+1})$ for $s=L+\lceil\log_2(L+1)\rceil+1$. Hence (1) gives $U_{L-1}+2\le k<2U_s$.

For $L\ge11$ we have $r\ge T_{L-4}$. Indeed, let $D_0=(T_L-T_{L-4})/2=L^2-2L+2$. If $k>2D_0$, (1) gives $D\ge2G_4(D_0)$. At $L=11$ this gives $90\,116>68\,610=G_5(T_{12})$. For $L\ge12$ put $z=\lfloor5L/4\rfloor$. Then $U_z\le D_0$ and $2(z-1)2^{z-L}>2+L(L+1)$, so $2G_4(U_z)>G_5(T_{L+1})$. The inequality follows by substitution for 12 to 15, then by $2^{\lfloor L/4\rfloor}\ge(L+2)/2$ from 16 onwards.

For $36\le n\le286$, setting $r=0$ in (1) and balancing $u,v$ gives a bound strictly above $G_5(n)$. The minimum excesses in levels 5 through 10 are $11,115,931,5251,26883,135427$ by the [integer check](../../checks/verify-grosu-cut.py). Thus $r\ge1$ throughout.

Write $\Theta(w)=(F_5(w)+1)/2$ for $w>0$. If removing $b$ large disks leaves a four-peg essential path within the original large move budget, $k-b\ge3$ and $S\ge\Theta(r+b)$, then

$$
 D\ge\Theta(r+b)+G_4(k-b)\ge G_5(n) \tag{3}
$$

by the FS recurrence. With $j=2$, (2) gives $S\ge\Theta(r+1)$, so every peg must be visited by at least two distinct large disks.

For $L\ge11$ put $b=\lfloor(L-1)/5\rfloor$. Then $4b\le k$ and $C(2b)=1+30\cdot25^{b-2}\le2^{L-6}\le G_5(r+1)-G_5(r)$. The first comparison starts with $31\le32$ at $b=2$, and the two sides grow by factors at most 25 and exactly 32 at successive minimum levels. Taking $j=2b$ and using convexity gives $S\ge2G_5(r+b)-1=\Theta(r+b)+3$. Thus **each peg must be visited by at least $b+1$ distinct large disks**. Together with the $b=1$ result for smaller levels, $V\ge1+\max(1,\lfloor(L-1)/5\rfloor)$, so $L\le5V$ and $n\le T_{5V+1}$. For example $V\le2$ implies $n\le286$.

At move $m$ at least $b$ disks above $r+1$ are on $P,Q$ together. Otherwise remove them and disk $r+1$, padding to $b$ deletions. The remaining projection avoids $P$ before and $Q$ after, with both empty at the cut, so identifying them gives (3).

## Where large moves can occur

The [same-size inequality](README.md#essential-paths-at-the-same-disk-count) implies $H_5(w)=F_5(w)$ for $w<n$ by minimality, with tiny sizes immediate. Put $\delta=G_5(n)-D$. Deleting one disk shows each disk moves at most $\lambda-\delta$ times.

Take an interval of $d$ moves with at least $a$ moves on either side. Suppose one of the smallest $t$ disks stays on peg $P$ throughout. This is automatic if $G_5(t)>d$ and $t<n$. Among the disks above $t$, let $X$ be those moving in the interval and $Y$ those stationary outside $P$. Write $x=|X|$, $y=|Y|$ and $w=n-x-y$. If $x\ge3$, then

$$
 \delta+a\le\lambda y+3F_5(t). \tag{5}
$$

The interval charges $G_4(x)$ to $X$. At any such move the smallest $t$ disks occupy at most three pegs. They can be [gathered](../bottom-size.md) onto $P$ in $B=3F_5(t)$ moves. If $w>t$, reverse this preparation and follow the direction in which the bottom of the retained tower moves, costing at least $\Theta(w)$ including preparation. For $w=t$ use $\Theta(w)\le B$. At least $a$ moves outside the interval on the opposite side are unused. Thus $D+B\ge a+\Theta(w)+G_4(x)\ge a+G_5(n-y)$, implying (5).

If $q\ge3$ of the largest $h\le n-t$ disks move in this interval and $\Gamma_3(q)>d$, then $y\le h-q$. Any stationary outsider below those $h$ disks would block a second peg. For $L\ge2048$, $1\le h\le U_L$ and $c=\lceil\log_2 L\rceil$, at most $2(1+32c)(L+2c+1)$ of the largest $h$ disks move outside the first and last $2h\lambda$ moves. To see this, divide each half from its endpoint into the first $L\lambda$ moves and dyadic distance ranges $[A,2A]$ with $A=2^i L\lambda$ for $0\le i<c$. Split each range into 32 pieces and intersect each piece with the central region. The first block is irrelevant unless the claimed count is trivial. In each nonempty piece choose $t$ minimal with $G_5(t)>d$. Then $d\le L^2\lambda/32<G_5(T_{L-1})$ and the increments give $B\le16d\le a/2$. If $q>L+2c+1$, the three-peg cost exceeds $D$, so (5) gives $h\lambda\le a/2<\lambda(h-q)$, a contradiction.

A second test works even for a one-move deficit. If $L\ge32$, $x\ge3$ and $B+1\le\lambda/2$, then $Y$ cannot be empty. Otherwise $w=n-x>T_{L-2}$ by $G_4(L^2+1)>G_5(T_{L+1})$, so $\Theta(w)-\Theta(w-1)\ge\lambda/2$. If the $w$ disks ever form one tower on $P$, use (3) with this tower and $X$ directly. Otherwise park one virtual smallest disk on the four-peg projection of $X$, choosing an exterior peg with a small disk at each necessary relocation. Between relocations the previous occupant moves. If $J$ counts moves of the smallest $t$ disks between the first and last $X$ moves, at most $J+1$ virtual moves suffice, including one if the marker never relocated. Charge $\Theta(w)-B$ from the extreme $X$ event nearest the side where the retained bottom moves. This excludes the $J$ moves. Thus $D\ge\Theta(w)-B-1+G_4(x+1)\ge G_5(n)$.

## A limitation of the numerical tests

Take $L\ge64$, $n=T_L+1$, $r=T_{L-1}$, $k=U_L+1$, and balance $u,v$. Then $G_5(n)-2G_5(r)=L\lambda-2$. For $j\ge L-1$, $C(j)\ge j\lambda$. For smaller $j$ the gain in $G_5(r+j)$ is $j\lambda/2$. Even optimizing separately on both sides, the lower bound on $S$ obtained this way is at most $2G_5(r)+(L-2)\lambda$. Also $u,v\le U_{\lfloor3L/4\rfloor}$, so $1+G_4(u)+G_4(v)<\lambda$. Thus (1) and (2) alone leave a numerical candidate at every such level. No legal path is asserted. The [common-cut bound](grosu-switch.md) now excludes this entire family by counting all disks active on both sides. Its weighted estimate also handles disks moving on both arms.
