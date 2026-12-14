# Six-peg successive clearings and the first tower failure

[日本語](../r6-cutoff.md) · [Lean](../../lean/HanoiStar.lean) · [Statement checks](../../checks/CheckStar.lean) · [Tower cutoff manuscript](six-peg-cutoff.md)

**A cutoff for the first failure of $R_6$ alone remains open.** If six-peg tower optimality fails, the existing manuscript and the Lean implication below put the first failure of $R_6$ at **189,125,197 disks or fewer**. Sections 5 and 6 give necessary conditions for a failure of $R_6$ compatible with exact tower distances at every size.

## 1. The prediction

Let $R_p(n)$ be the shortest path on $n$ disks that clears

$$
 (0,p-1),(0,p-2),\ldots,(0,1)
$$

in that order. The two pegs of each pair must be empty at the same time. Call that time an observation. The first and last observations are the endpoints, which are otherwise free. Observations may coincide. Peg 0 is available between observations. Every disk moves because every peg is empty at least once. This is a special case of [prescribed clearances](prescribed-clearance.md).

Let $H_p$ be the true tower distance and $F_p$ the minimum FS split cost. The prediction is $R_p(n)=U_p(n)$, where

$$
 U_p(n)=\frac{F_p(n+p-1)-(2p-3)}4,\qquad
 U_6(n)=\frac{F_6(n+5)-9}4 .
$$

## 2. Construction and equality through 65 disks

Let $e_p(k)$ be the minimum cost of clearing a tower from its own peg and one other peg. Cutting at the first and last moves of a new bottom disk in one direction and reflecting a clearing in the other gives $2e_p(k)+1=H_p(k+1)$.

Gather the smallest $k$ disks onto peg $p-1$ by reversing such a clearing. Initially these disks avoid 0 and $p-1$. The larger disks can wait underneath them in the initial position for the remaining observations on $p-1$ pegs. Once the tower is assembled, avoid its peg for the rest of the path. Thus

$$
 R_p(n)\le e_p(k)+R_{p-1}(n-k).
$$

End at $R_2(0)=0$. Using optimal FS splits gives $R_p(n)\le U_p(n)$. Indeed if $F_p(n+p-1)=2F_p(k+1)+F_{p-1}(n-k+p-2)$, a saving of $d$ in $H_p(k+1)$ saves $d/2$ in the construction. Lean verifies the construction for all $p\ge3$ in **groups_upper** and **upper**.

Conversely, put five larger disks on peg 0. At each observation send the smallest remaining new disk to the other free peg. This gives an essential path, so

$$
 \Gamma_6(n+5)\le R_6(n)+5,\qquad
 0\le U_6(n)-R_6(n)\le\frac{F_6(n+5)+11}4-\Gamma_6(n+5).
$$

The [computer-assisted proof through 70](free-slots.md) yields **$R_6(n)=U_6(n)$ for $0\le n\le65$**, including $R_6(65)=190$. The Lean result **six_bridge** is unconditional. **through_65** assumes the five-peg statement FiveCap checked by the earlier external exhaustive searches.

## 3. Turning a tower failure into a clearing failure

Write
$$
 S_j=\binom{j+3}4,\qquad T_j=\binom{j+2}3,\qquad W_j=S_{j+1}-S_j=T_{j+1}.
$$

Suppose $H_6(m)<F_6(m)$. Take $S_j\le m<S_{j+1}$, omitting trivial small cases, and put $b=T_{j+1}$ and $n=m+b-5$. At $m=S_j$ the parent is at $S_{j+1}$. As $m$ increases, both sides of the following equality increase by $2^{j+1}$ per disk.

$$
 F_6(m+b)=2F_6(m)+F_5(b).
$$

Take $k=m-1$ in Section 2. Then
$$
 4R_6(n)+9\le2H_6(m)+F_5(b)<F_6(n+5).
$$

Since $S_{258}=188\,939\,205$, any $m\le186\,229\,582$ has $j\le257$ and $b\le T_{258}=2\,895\,620$. Hence

$$
 \boxed{\exists m\le186\,229\,582:\ H_6(m)<F_6(m)
 \quad\Longrightarrow\quad
 \exists n\le189\,125\,197:\ R_6(n)<U_6(n).}
$$

Lean verifies **witness** and **conditional_cap**. Removing the size restriction on the left uses the [tower cutoff manuscript](six-peg-cutoff.md), whose path argument is only partially formalized.

## 4. A single sufficient test for tower optimality

The same hypothesis gives
$$
 R_6(470\,578\,479)\le U_6(470\,578\,479)-2^{66}.
$$

Lean verifies **single_test** and **tower_from_one_size**. Thus the following **open lower bound at one size** would prove six-peg tower optimality through 186,229,582 disks.

$$
 \boxed{R_6(470\,578\,479)\ge8\,531\,182\cdot2^{322}-2^{66}-1.}
$$

The prediction is $8\,531\,182\cdot2^{322}-2$, so the permitted relative loss is about $10^{-84}$. Together with the tower cutoff manuscript this would settle tower optimality at all sizes. The question for $R_6$ at all sizes would remain.

To see why one size works, put $D_j(s)=F_6(S_j+s)-H_6(S_j+s)$. Each FS split uses the six-peg child twice. The five-peg child absorbs the extra width. [Propagation](../../lean/HanoiPropagation.lean) gives

$$
 D_k(s+x)\ge2^{k-j}D_j(s)
 \quad(k\ge j,\ 0\le s\le W_j,\ 0\le x\le W_k-W_j).
$$

The first saving is at least two because both tower costs at positive sizes are odd. For $m=S_j+s\le186\,229\,582$ we have $s\le2\,862\,209$. This follows from $W_{256}$ for $j\le256$ and from $s\le185\,997$ for $j=257$.

Since $W_{323}=5\,721\,300$ and $W_j\le2\,895\,620$, take

$$
 x=\min(2\,825\,680,2\,862\,209-s),\quad
 u=s+x,\quad v=2\,862\,209-u.
$$

Then $D_{323}(u)\ge2^{67}$ and $0\le v\le36\,529\le T_{325}-T_{324}=52\,650$. Put $v$ on the five-peg side. With $S_{324}=467\,716\,275$, the parent size is always $S_{324}+u+v=470\,578\,484$. Section 2 subtracts five disks and retains half the saving.

## 5. If all tower distances are exact

This section and the next are manuscript arguments. Take a path shorter than the prediction by $\delta\ge1$. Choose a peg $i$ from 1 to 5. Omit its observation and let $I$ be the closed interval from the first to the last retained observation. Let $V$ be the set of all $k$ disks that ever occupy $i$ during $I$.

Count all moves of $V$ on the whole path as $M$ and all moves of the other disks outside $I$ as $B$. Deleting $V$ during $I$ gives [five-peg successive clearings](five-exact.md). Applying the FS split at $k+1$ gives

$$
 M+B\le U_6(n)-U_5(n-k)-\delta
 \le\frac{F_6(k+1)-1}{2}-\delta. \tag{1}
$$

Each visitor that moves once uses a pair incident to $i$. Its other peg cannot be 0 because of the observation clearing $(0,i)$. Two one-move disks cannot use the same pair because the smaller would always block one endpoint. Thus at most four visitors move once, so $M\ge\max(k,2k-4)$. For $k\le14$ this equals $(F_6(k+1)-1)/2$. Consequently **every such set has at least 15 visitors**.

Suppose $h$ of these visitors share one peg at any time. Project to them and follow the path forward or backward to the observation clearing their peg and peg 0. For a pile on 0 use any observation. Each remaining visitor moves at least once. Thus

$$
 \frac{H_6(h+1)-1}{2}+k-h+B+\delta
 \le\frac{F_6(k+1)-1}{2}. \tag{2}
$$

In particular **if all of $V$ ever share one peg, then $H_6(k+1)<F_6(k+1)$**. Together with the tower cutoff manuscript, even one such path at any size puts the first failure of $R_6$ at or below 189,125,197.

If tower optimality holds everywhere, the visitors to each of the five pegs must never all meet. For peg 5 the interval starts at the second observation. Some disk absent from 5 then must visit later, and some visitor must be absent from 5 at the end. Reverse time for peg 1.

At a first failure deleting any $a\ge1$ disks preserves every observation. The deleted moves total at most $U_6(n)-U_6(n-a)-\delta$. In particular every disk moves at most $2^{j-2}-\delta$ times when $S_j<n+5\le S_{j+1}$.

## 6. Changing the omitted peg

Write $t_i$ for the observation clearing 0 and $i$. Delete any $k$ disks that shared a peg at some time. On the remaining path impose these three conditions, including both endpoints of each interval.

| Interval | At least one of these pegs must be empty at all times |
|---|---|
| $[t_4,t_3]$ | $5,4$ |
| $[t_3,t_2]$ | $5,4,3$ |
| $[t_2,t_1]$ | $5,4,3,2$ |

**If all three conditions hold, the remaining disks can perform five-peg successive clearings.** At $t_4$ omit 5 and map physical pegs 0 through 4 to their namesakes. Keep one empty peg from the current row omitted. Whenever a move will enter the omitted peg, choose a peg from that row that will be empty just after the move.

* If it is empty already, switch the omitted peg to it before performing the move. This exchanges the roles of two empty pegs.
* Otherwise it holds just the disk about to move. Skip this move in the five-peg path and omit its source instead. The disk keeps its five-peg position.

Only pegs whose observations are over can switch roles. Peg 0 and future observation pegs retain their labels. Thus the four required observations at $t_4,t_3,t_2,t_1$ survive, including coincidences.

The deleted pile pays for a tower clearing. If the original path has length $L<U_6(n)$ then
$$
 \frac{H_6(k+1)-1}2+U_5(n-k)\le L<U_6(n),
$$
forcing $H_6(k+1)<F_6(k+1)$. Under global tower optimality, **after removing any entire pile from any instant, some row must have an instant with all its listed pegs occupied**. The time-reversed condition must hold as well. Excluding all paths satisfying these conditions at sufficiently large sizes remains open.

## 7. More than 91% of the disks must visit all five leaves

This argument applies to any failure, with no six-peg tower assumption or minimality requirement. For $n>183\,181\,371=S_{256}-5$ set $S_j<n+5\le S_{j+1}$, $q=\lfloor j/32\rfloor$ and $v=j+1+q$.

If we can use the moves of $b$ selected disks to realize five-peg successive clearings at no extra cost, then $U_5(b)<U_6(n)$ and

$$
 F_5(b+4)<F_6(n+5)-2\le F_6(S_{j+1})-2.
$$

Here $q\ge8$, so $j+3\le32q+34\le3\cdot2^q$ by induction from 8. Expanding gives $(j+3)(1+\binom{j+1}2)\ge3(T_j+j)$. Therefore

$$
 F_5(T_v)=2^v\left(1+\binom v2\right)-1
 \ge 2^{j+1}(T_j+j)-1=F_6(S_{j+1})-2.
$$

It follows that $b+4<T_v$. Since $n\ge S_j-4\ge j^4/24$,

$$
 \frac bn<\frac{T_v}{n}
 \le\frac4{256}\left(1+\frac1{32}+\frac3{256}\right)^3
 <0.018.
$$

For each peg in Section 5 fewer than 1.8% of the disks avoid it throughout its corresponding interval. Taking the union of the five exceptions shows that **more than 91% of the disks visit all five leaves**, with 5 visited during $[t_4,t_1]$ and 1 during $[t_5,t_2]$. For 2, 3 and 4 the interval is the entire path. In Section 6 the compression itself works regardless of how the deleted disks were selected. Thus **every subset of at least 1.8% of all disks**, considered alone, must simultaneously occupy every listed peg at some instant in at least one row of the table.

## Verification

~~~sh
lake build HanoiStar
lake env lean checks/CheckStar.lean
python checks/verify-r6-cutoff.py
python checks/verify-six-peg-cutoff.py
~~~

The [new checker](../../checks/verify-r6-cutoff.py) tests the constants and the local change of omitted peg through six disks. The last command checks scalar inequalities in the tower cutoff manuscript. No search of the giant boards is involved.
