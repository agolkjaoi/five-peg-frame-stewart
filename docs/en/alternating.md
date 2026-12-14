# Alternating clearings from a complete tower

[日本語](../alternating.md) · [Lean](../../lean/HanoiAlternating.lean) · [Statement checks](../../checks/CheckAlternating.lean) · [Earlier five-peg manuscript](../psi-five-repeated.md)

**Lean proves the exact cost for every disk count and every positive number of clearings on five pegs.** For general $p$ the result follows from FS optimality at that peg count. For six pegs it holds through 65 disks with the [external premise for the 70-disk theorem](free-slots.md), and through 67 disks using also the [manuscript for tower transfers at 71 and 72](six-through-72.md).

## 1. The word of peg sets

For $p\ge3$ let $C_p$ minimize the length of a path moving every disk at least once and clearing specified sets of pegs in order. All pegs of a set must be empty simultaneously. Observation times may coincide. Put $X=p-2,\ Y=p-1$ and
$$
 D_p(n,m)=C_p(n;\{1,\ldots,p-1\},
 \underbrace{\{0,X\},\{0,Y\},\{0,X\},\ldots}_{m\text{ observations}}).
$$
Take $m\ge1$. At the initial observation the entire tower is on peg 0. By the next observation all disks have moved. We may trim both ends to the observations.

Let $H_q$ denote true tower distance and $F_q$ the minimum cost of an FS plan. The proposed formula is
$$
 \boxed{D_p(n,m)=
 \min_{\substack{a_3+\cdots+a_p=n\\a_q\ge0}}
 \left(\sum_{q=4}^{p}H_q(a_q)+mH_3(a_3)\right).} \tag{1}
$$
Here $H_3(c)=2^c-1$. In particular $D_5(n,m)=\min_{a+b+c=n}(H_5(a)+H_4(b)+m(2^c-1))$.

The upper bound is unconditional. Call pegs 1 through $p-3$ fixed and the remaining three outer. Transfer the smallest $a_p$ disks onto 1, then $a_{p-1}$ onto 2 without using 1, and continue. Transfer the last $a_3$ disks on the three outer pegs along $0\to Y\to X\to Y\to\cdots$. If $a_3=0$, every observation can use the same board. The lower bound allows unrestricted use of the fixed pegs between observations.

## 2. Pairing observations

Only one outer peg is available at an observation. Record the disks on each fixed peg and the disks on the outer peg. For each leg relabel the three outer pegs to send the two distinct outer labels at its ends to any desired distinct labels. Matching the label at each join preserves the entire board.

Put one new larger disk under the initial tower for $2m$ clearings. Pair the legs. For each pair with desired outer endpoints $A,B$, relabel the two legs as $A\to C\to B$ with $C$ the third outer peg. At the middle observation both $A,B$ are free of small disks. Move the new bottom disk directly between them. This proves
$$
 \boxed{D_p(n+1,m)\le D_p(n,2m)+m.} \tag{2}
$$

Repeating the construction $r$ times from $2^r$ observations adds $2^r-1$ moves. A single clearing satisfies $2D_p(t,1)+1=H_p(t+1)$ by cutting a transfer at the first and last moves of the bottom disk and reflecting a clearing for the converse. Thus without an optimality hypothesis
$$
 D_p(n,2^r)\ge\frac{H_p(n+r+1)+1}{2}-2^r. \tag{3}
$$
Removing the last leg of an optimal path or repeating it in reverse gives
$$
 D_p(n,m-1)+D_p(n,m+1)\le2D_p(n,m),
$$
with the auxiliary convention $D_p(n,0)=0$. The relabelling also works when the reversed leg would return to the initial peg. Thus we can interpolate lower bounds between powers of two. Lean proves directly that an affine lower bound at both endpoints holds throughout the interval.

## 3. The tower sizes needed for a given word

For $p\ge4$ put
$$
 T_{q,\ell}=\binom{\ell+q-3}{q-2},\qquad
 B_\ell=\sum_{q=4}^p T_{q,\ell},\qquad
 P_\ell=\sum_{q=4}^p F_q(T_{q,\ell}).
$$
The increments of $F_q$ equal $2^\ell$ from $T_{q,\ell}$ up to $T_{q,\ell+1}$. Expanding the FS splits gives
$$
 T_{p,\ell+1}=B_\ell+\ell+1,\qquad
 F_p(T_{p,\ell+1})+1=2(P_\ell+2^\ell).
$$

Take $2^r\le m<2^{r+1}$. Find $\ell,x$ with
$$
 k=\max(0,\ell-r),\qquad n=B_\ell+x+k,\qquad 0\le x\le B_{\ell+1}-B_\ell.
$$
Successive values of $k$ differ by at most one, so there are no missing integers. Use $k$ disks on three pegs. Distribute the $x$ extras among the other stages above their initial counts $T_{q,\ell}$ at cost $2^\ell$ per disk. Since $H_q\le F_q$, the right side of (1) is at most
$$
 V(m)=P_\ell+2^\ell x+m(2^k-1).
$$

* For $\ell\le r$, $k=0$. Assuming FS optimality at $n+\ell+1=T_{p,\ell+1}+x$, apply (3) at $2^\ell$ and use monotonicity. This gives $D_p(n,m)\ge P_\ell+2^\ell x$.
* For $\ell>r$, $n+r+1=T_{p,\ell+1}+x$. Assuming FS optimality there, (3) gives $D_p(n,2^r)\ge V(2^r)$. This suffices for $m=2^r$. Otherwise assume FS optimality also at $n+r+2$. Since $x+1$ is within the width $B_{\ell+1}-B_\ell+1$, the extra disk costs $2^{\ell+1}$. Equation (3) gives $D_p(n,2^{r+1})\ge V(2^{r+1})$. Interpolate.

Together with the upper bound this proves (1). Only one or two tower sizes at $p$ pegs are used, with no hypotheses on fewer pegs. At three pegs each leg is necessarily a full transfer. For six pegs $B_4=65,\ B_5=120$, so at $n\le67$ we have $\ell\le4$ and the needed size is at most $n+5\le72$.

## 4. Converse and the special case of two clearings

This section is a manuscript argument. For $m=1$, replacing every $H$ on the right of (1) with $F$ gives $(F_p(n+1)-1)/2$ by expanding the optimal FS splits down to three pegs. The left is $(H_p(n+1)-1)/2$. If FS is known at smaller peg counts, (1) at $m=1$ for all $n$ implies tower optimality by induction, since the argument of $H_p$ on the right never exceeds $n$.

**Two clearings alone also suffice.** For all $p\ge3$,
$$
 D_p(n,2)=D_p(n+1,1)-1=\frac{H_p(n+2)-3}{2}.
$$
One inequality is (2). For the other, take a shortest clearing of $n+1$ disks. If the bottom disk first moved to the other forbidden peg, one could delete that move and swap the two forbidden pegs thereafter. So the first move takes it to an allowed destination, where it can stay. Immediately before this move the smaller disks clear the source and this destination. At the end they clear the source and the other forbidden peg. These are the two required clearings after relabelling.

In the merged FS increments, removing the initial 1 from the three-peg stream replaces it by the stream $2,4,8,\ldots$. Hence at $m=2$ the right side with $F$ in place of $H$ is $(F_p(n+2)-3)/2$. The same induction applies, starting at zero and one disk. In particular the six-peg all-size statement even just for $m=2$ is equivalent to six-peg FS optimality given the lower peg counts.

## Verification

~~~sh
lake build HanoiAlternating
lake env lean checks/CheckAlternating.lean
~~~

The Lean index is $i=p-3$. **physical_iff** verifies the normalized representation of physical paths, **half** and **dyadic** prove (2) and (3), **interpolate** handles affine lower bounds and **upper** realizes every split. **at_level** implements Section 3. **five** is unconditional. **six** assumes FiveCap and **six_plus_two** additionally assumes tower optimality for 71 and 72 disks. The [earlier weighted problem](../psi-five-repeated.md) with arbitrary initial distributions is separate.
