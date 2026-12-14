# Propagating a function of rank across observations

[日本語](../replay-profile.md) · [Lean](../../lean/HanoiReplayProfile.lean) · [Six-peg proof candidate](six-replay-five.md)

The six-peg proof uses selected slopes. This note gives a separate update for a whole lower-bound function. The update applies on any $q\ge4$ pegs, subject to an essential-path estimate at the observed rank. Here $q$ counts pegs **on one arm**. Thus $q=5$ in the six-peg application.

## 1. What is remembered at a cut

Use the actual tower distances $H_q$, with $H_q(0)=0$. Call $\phi$ admissible if
$$
 \phi(x+y)\le 2\phi(x)+H_{q-1}(y) \quad(x,y\ge0).
$$
Every translate $\phi(x)=H_q(x+c)$ is admissible by the legal split transferring $x+c$ disks twice. This direction needs no optimality assertion about the split. We represent rational values as $f/m$, with positive integer $m$.

At an observation, $d$ ordinary disks have left the private peg at least once and $e$ shares are included. The first $a=d+e$ ranks are low, with $a>0$. The others are waiting on the private peg. Record the following two bounds with credit $z$ and past cost $p$.

* At the observation, $2p+1\ge\phi(d)+2z$.
* Immediately before each later first departure at ordinary rank $x>d$, $2(p+D)+1\ge\phi(x)+2z$, where $D$ counts the intervening moves in the projection.

The first assertion covers a cut at the current rank. The second covers a new cut somewhere in the waiting tower. Both matter even when we are interested in just one final rank.

## 2. The averaging rule

Fix a future ordinary rank $u>d$ and restrict to $n=u+e$ disks. Count the rest through its first departure, with a possible tail, subtracting one for the departure. Write this cost as $X$. Suppose the first $a$ disks are all active in this part and $4\Gamma_q(n)\ge H_q(n)+2q-1$. For example a complete interval and a board on which the low disks are off the private peg ensure activity. A complete interval observes each other peg clear at some time. The observations can occur in either order.

The [gate lemma](../../lean/HanoiReplaySlopes.lean) supplies $a\le r<n$ with
$$
 4(X-D)\ge H_q(n)+H_{q-1}(n-r)
$$
where $D=0$ for $r=a$, and otherwise stops immediately before the first departure at rank $r$. The two stored bounds, with $x=r-e$, give
$$
 4(p+D)+2\ge2\phi(x)+4z .
$$
Adding, and using $u-x=n-r$, yields
$$
 \boxed{2(p+X)+1\ge \tfrac12\big(\phi(u)+H_q(u+e)\big)+2z.}
$$
The right-hand function of $u$ is admissible again by averaging. An example starting with $\phi=H_q$ and successively including $e_1,e_2$ shares gives
$$
 \tfrac14 H_q(u)+\tfrac14 H_q(u+e_1)+\tfrac12 H_q(u+e_2)
$$
when both updates are available at the intermediate observation. These coefficients are forced by the factor two in the legal tower split.

## 3. If the ordinary rank did not increase

Write $w$ for a disjoint extra cost from omitted disks in the new interval, and $b$ for a lower bound on the entire interval duration. When at least one ordinary disk starts, use the averaging rule for the last new one, allowing the rest of the interval as a tail. When none starts, keep the old prefix bound and add the duration. A single function valid for the new observation and future departures is
$$
 \phi_{\rm next}(x)=
 \min\{\tfrac12(\phi(x)+H_q(x+e))+2w,\ \phi(x)+2b\}.
$$
For a future departure the first argument already suffices. The minimum handles both cases for the present rank. Adding a nonnegative constant and taking a pointwise minimum preserve admissibility. The construction can be iterated with no prescribed number of observations, whenever the activity, rank and sharpness premises are supplied. For a small rank outside the sharp range a separate elementary bound is needed.

[Lean](../../lean/HanoiReplayProfile.lean) proves **translated_split**, **gate_profile** on a legal projected path, and the preservation and payment rules **SplitBound.advance_next** and **advance_paid**. Selecting the projections from an original path remains a separate geometric argument.

## 4. What changes as the peg count grows

On a four-peg arm, once a common peg is missed only two common pegs remain. The requests then use a single pair. On a five-peg arm they can switch freely between three pegs even without completing an interval. This is why the [two terminal estimates](six-replay-six.md#2-switching-just-before-the-ordinary-bottom-leaves) inspect the occupants of the missed peg. In the alternating ownership case one does not need to assign a separate fixed virtual tower to each owner. One observes which real shared disks remain available at successive times.

The rank update survives on larger arms. The six-peg proof also uses the asymmetric four-peg estimate, and specific costs of gathering subsets on four common pegs. For seven pegs the analogous asymmetric estimate would involve five pegs and an already prepared left arm. A noncomplete request list could now use **four** different pegs. The update alone does not supply those estimates.

The [supplementary test](../../checks/verify-replay-profile.py) samples 2,500 paths. It checks 558 applications to departures, with 175 intervals crossing the terminal departure. It also checks the [nine-share lemma](six-replay-five.md#4-nine-shares-and-the-choice-of-six) by a separate integer encoding and all 250,152 qualifying nine-disk boards.

~~~sh
python -S checks/verify-replay-profile.py
python -S checks/verify-replay-profile.py --switches
lake build HanoiReplayProfile
lake env lean checks/CheckReplayProfile.lean
~~~
