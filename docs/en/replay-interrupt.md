# Moving a second virtual tower during a first one

[日本語](../replay-interrupt.md) · [Earlier projection criterion](replay-layers.md) · [Checker](../../checks/verify-replay-interrupt.py) · [Rank splitting with observations](replay-gates.md)

**Manuscript result.** A shared tower can supply a full initial transfer even when it starts on a peg needed by a later virtual tower. An intermediate observation permits the later tower to move. The argument works at arbitrary peg counts under the same lower-peg free-price hypothesis as the earlier criterion. For six pegs that premise is available in Lean. The new application is not formalized.

## 1. Setup and budget

Use $p=q+1$ pegs and the [uncapped replay price](general-replay-finite.md). Two arms on $q$ pegs have $d=p-2$ common pegs. A disk moving on just one arm is exclusive, and a disk moving on both is shared. Ignore disks that never move. On each common peg all exclusive residents have one owner because a smaller stationary disk would bar a larger departure on the opposite arm. Order the common pegs by their smallest exclusive residents $f_1<\cdots<f_d$. Give missing residents successively larger dummy ranks and choose their owners arbitrarily.

Let $D_i=\{i,\ldots,d\}$, $h_i=d-i+1$. The shared disks between $f_{i-1}$ and $f_i$ form packet $Z_i$, with $f_0$ below every disk. They start on $D_i$. At level $l\ge4$ use $\lambda=2^{l-2}$ and $\mu=\lambda/2$. By the [forbidden-prefix bound](general-peg-replay.md#2-a-free-arm-with-an-entire-prefix-forbidden) on $q$ pegs it suffices to gain $K_d(\lambda)$ by the following accounting.

* Keep every disk on at least one arm. Count $\lambda$ per disk retained on both. Each erased letter still earns one.
* On each projected arm construct a preparation **backwards** from its starting board, using only the common pegs. New virtual disks stay fixed in the real arm. Each activated new disk earns $\lambda$, and every preparation move costs one. Reverse the preparation to apply the bound.

The [Lean reduction](../../lean/HanoiReplayFinite.lean) is `prepared_pair_upto`. On the arm opposite the owner of $f_i$ one may put a virtual tower on peg $i$, immediately smaller in rank than $f_i$, above all smaller original ranks in size. Larger moves of this arm avoid $i$. Missing thresholds use ranks beyond all original disks. Moving a tower of height $t$ on $h=h_i$ available pegs through its first bottom move costs $(F_h(t)+1)/2$ by an FS construction. Write

$$
 T_{h,j}=\binom{j+h-3}{h-2},\qquad
 \Delta_h=K_h(\lambda)-K_{h-1}(\lambda).
$$

For $T_{h,l-1}\le t\le T_{h,l}$, the [FS increments](general-peg-replay.md#4-virtual-towers-on-a-common-set-of-pegs) give $\lambda t-(F_h(t)+1)/2=\Delta_h$ for $h\ge3$. For $h=2$ use one disk, one move and $\Delta_2=\lambda-1$. These constructions use only the upper bounds furnished by FS plans.

## 2. Interrupting the preparation

Use $h\ge3$ pegs. Name the source $I$ and a second peg $J$. A board $c$ of $w$ small disks is given. Choose

$$
 w\le r\le T_{h,l-2},\qquad X\ne I .
$$

Suppose a path of length $b$ on $h$ pegs takes $c$ with $r-w$ additional larger disks on $I$ to an $r$-tower on $X$. Use the credit $g=F_h(r)-b$.

**Claim.** There is a preparation with $t-w$ new disks on $I$ activating all of them. Its cost is $(F_h(t)+1)/2-g$ for a height $t$ in the optimal interval. At some time **all $t$ disks are on $I,J$**. The time may be the start. At this board an arbitrary legal path of larger disks on the other $h-2$ pegs can run. Finishing the small-disk preparation is legal whatever that path has done.

**Proof.** Choose $1\le j\le l-3$ with $T_{h,j}\le r\le T_{h,j+1}$ and put $e=r-T_{h,j}$. Use sizes
$$
 r=T_{h,j}+e,\ T_{h,j+1}+e,\ldots,\ t=T_{h,l-1}+e .
$$
There are at least two larger sizes. For consecutive sizes $u<v$, an optimal FS plan at $v$ first transfers $u$, then transfers $v-u$ without the parking peg, then transfers $u$ again. This follows by the cell split at equal offsets. On three pegs use $v=u+1$. Choose successive target pegs different from each other and from $I$. Start with $X$. If $X\ne J$, choose $J$ next.

The supplied path replaces the first transfer of $r$. In the next transfer the first $r$ are already in place. Complete the remaining two parts to its target. Repeat, stopping **at the last level** at the first move of the bottom. If $X=J$ interrupt after the supplied path, otherwise interrupt after completing the very next full transfer. Its parent is available because at least two larger sizes were reserved. At the interruption all smaller disks are on $J$ and the rest on $I$. No other peg is occupied by this group. The cost change is exactly $b-F_h(r)$. Every added disk has left its source by the bottom move. This proves the claim.

More generally a sequence of pauses on $I,J_1$ through $I,J_s$ can be prescribed. After the first supplied transfer, use the successive $J$ labels as targets of completed ancestors, skipping an initial equality or repetition. Each change uses one level, and the root through its bottom move must still be available. This is a sufficient condition on the number of changes. No fixed number of cuts is built into the construction.

## 3. A criterion with any number of packets

Choose a last processed index $k\le d-1$. Retain both copies of every later packet. At each $i\le k$ keep all of $Z_i$ on the owner's arm and gather them to $i$ on $D_i$ at cost $H_i$. Use either of the following operations on the opposite arm.

1. Erase the entire packet and set $g_i=0$.
2. Keep a subset $W_i$ of size $w_i>0$ on that arm, erase the rest and apply §2 on $D_i$ to the projected board of $W_i$ with $I=i,\ J=i+1$. Use the resulting credit $g_i$. For this operation require $h_i\ge3$. If $i<k$, the next owner must be opposite and the next packet must be empty or already entirely on $i+1$.

Let $M_i$ count **only the erased letters** on the opposite arm. Then the following suffices for $Q_p$:

$$
 \boxed{\sum_{i=1}^k (M_i+g_i-H_i)
    +\lambda\sum_{i>k}|Z_i|\ \ge\ K_{d-k}(\lambda).} \tag{1}
$$

**Order of operations.** Descend through the indices in increasing order on both arms. Gather each owner's packet. On the other arm leave a fully virtual tower at its source for operation 1. For operation 2 begin the preparation and pause as in §2. Process the deeper indices, then finish the paused or unstarted towers in reverse order. The only possible extra occupied peg in $D_{i+1}$ at a pause is $i+1$ itself. The next operation on this same arm is an owner's gathering already complete by hypothesis. All later work uses $D_{i+2}$. On the other arm the gathered packet has left $D_{i+1}$ entirely. During completion of a paused tower only larger ranks may have changed on its pegs. All earlier, smaller ranks are confined outside them. Original exclusive residents on $D_i$ have ranks at least $f_i$ and therefore cannot interfere.

For operation 2 the retained double count is $\lambda w_i$, and the virtual count is $t-w_i$. Their combined net gain before gathering and erasures is $\Delta_{h_i}+g_i$. Operation 1 gives $\Delta_{h_i}$. The differences telescope to $K_d-K_{d-k}$. This proves (1). The criterion permits multiple interruptions at different depths. It does not assume the gaps can be used simultaneously.

**Tower corollary.** Suppose the only nonempty packet is at $i$, it is a tower on a single peg, and the next owner is opposite. If its height $w$ satisfies $w\le T_{h_i,l-2}$ and $h_i\ge3$, it costs at most $F_{h_i}(w)$ to gather. If it is already on $i$ simply erase it on the other arm. Otherwise take $r=w$ and $b=0$ to credit the entire transfer. Choose $k=d-1$. The conclusion holds even if its initial peg is needed by a deeper virtual tower. This removes the no-interference restriction of [the previous tower criterion](replay-layers.md#3-using-an-initial-transfer-already-present) in this range.

## 4. Six pegs and a concrete L,R,L example

With five pegs the common set has size three. Only two positive tower increments remain, on three and two pegs, assigned to different arms when the owners alternate. With six pegs there are three positive increments, on four, three and two pegs. Alternating owners now send the first and third preparations to the same arm. Treating the first preparation as indivisible can lose the window needed by the third. This explains the obstruction in this argument without imposing a universal number of observations on other proofs.

At $l=5$ the budget is $K_4(8)=86$. Write the four common pegs in threshold order as $0,1,2,3$. The first three owners are L,R,L. Suppose all four shares start as one tower on peg 2 below the first threshold in size. The right arm needs a virtual tower starting on 0 and a virtual disk moving from 2 to 3. At the initial time the shares obstruct that disk.

* On the left move the four shares to 0 in nine moves. Activate a virtual four-disk tower on 1 using pegs 1,2,3 through its first bottom move in eight moves. Net gain $8\cdot4-9-8=15$.
* On the right use the size chain $4,7,11$. The top four are already on 2. Put seven virtual disks on 0 and a larger virtual disk on 2 below the shares. Transfer the next three from 0 to 1 via 3 in seven moves. Transfer the four from 2 to 1 in nine moves. All eleven disks are now on 0,1.
* **Move the larger disk from 2 to 3 now.** Continue the four on 0 through their bottom move on pegs 0,2,3 in eight moves. The right gain is $8\cdot8-(7+9+1+8)=39$.

Including the four double counts gives $32+15+39=86$ exactly. More generally the first packet can be a tower of height through **six**, since $T_{4,3}=6$. This statement is for the indicated packet structure, not every pair with four to six shares.

For a scattered first packet $c$ and no later packets, test
$$
 H(c\to0)\le
 \max_{W\subseteq c}\left[
 M(c\setminus W)+
 \max_{\substack{|W|\le r\le6\\X\ne0}}
 \{F_4(r)-\operatorname{dist}_4(W\,0^{r-|W|},X^r)\}\right].
$$
Use zero inner credit for the empty subset. The checker uses only one move per erased disk, irrespective of actual lengths. The comparison column restricts the **same** test to subsets already clear of 2 and 3 before starting the outer tower. It does not implement every earlier proof.

| First packet size | Labelled boards | Initial clearance test | Allow a pause | Additional boards |
|---:|---:|---:|---:|---:|
| 4 | 256 | 65 | 145 | 80 |
| 5 | 1,024 | 120 | 358 | 238 |
| 6 | 4,096 | 220 | 784 | 564 |

Run `python -S checks/verify-replay-interrupt.py`. It plays 2,285 lifted continuations with three through seven pegs, the concrete two-layer witness and the small distance tests. The general proof does not require this enumeration.
