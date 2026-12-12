# The five-peg Frame–Stewart conjecture

**English** · [日本語](README.ja.md)

How many moves does it take to transfer a tower of $n$ disks between two of five pegs? One move takes the top disk from one peg and puts it on another, always with smaller disks above larger ones. Let $H_5(n)$ be the minimum over all legal transfers and $F_5(n)$ the number of moves given by the best Frame–Stewart split. The conjecture says $H_5(n)=F_5(n)$ for every $n$. The construction gives the upper bound. This project studies the lower bound.

## Results and open questions

| Result | Evidence and scope |
| --- | --- |
| **21 through 26 disks** | The notes and finite searches give minimum transfer lengths of **127, 143, 159, 175, 191 and 207** moves, respectively. For 26 disks, a 103-move evacuation gives a 207-move transfer. A separate search and argument exclude evacuations of 102 moves or fewer. [Proof outline and reproduction guide](docs/en/finite-search.md) |
| **11,478,429,700 disks** | Assuming Bousch’s four-peg distance theorem (Theorem 2.9), Lean proves that **if the conjecture fails, its smallest counterexample is at most this size**. Lower bounds for every size through the cutoff would therefore settle all sizes. That finite check is open. [The exact theorem and its assumption](docs/en/cutoff.md#the-lean-theorem) |
| **27 through 23,653 disks** | The manuscript bounds the size of a *smallest* counterexample by checking levels 52 through 4095 and the portions of levels 50 and 51 above 23,653 disks. This cutoff still needs a Lean proof. The cases in this interval remain open in the project, starting with 27 disks. [How the smaller cutoff is computed](docs/en/cutoff.md#the-smaller-cutoff) |

When the smallest final bottom disk first moves, the larger disks are all on the source. They all finish off it. Keeping up to 23 of them and erasing loops in their projection gives the cutoff of 23,653 for every final distribution of the small disks. [Suffix bound and integer check](docs/en/cutoff.md#using-the-larger-disks-at-both-ends-of-the-suffix)

The December 12 manuscript gives $H_p(n)\ge 4\Gamma_p(n)-2p+1$ for $p\ge3$, where $\Gamma_p(n)$ is the shortest path moving every disk at least once with both endpoints free. In particular, proving **$\Gamma_5(27)\ge58$** would settle the 27-disk transfer at 223 moves. That lower bound remains open. [English argument](docs/en/README.md#essential-paths-at-the-same-disk-count) · [Japanese manuscript](checks/research-2026-12-12/five_peg_research_2026-12-12_ja.md) · [Reproduction files](checks/research-2026-12-12/)

For fixed $p\ge5$, a manuscript argument excludes a first failure at all sufficiently large disk counts, assuming optimality on $p-1$ pegs. It does not compute the general cutoff. The gathering, tracking and blocked-peg constructions have Lean proofs. [Fixed-peg finite reduction](docs/en/general-peg-essential.md)

A separate argument reduces the conjecture for **all peg counts** to a relative lower bound along one sequence of transfers with $m+3$ pegs. A single counterexample saves a positive fraction of the FS cost on every sufficiently large member of the sequence. Lean verifies the finite propagation inequality and the implication $\Gamma_5(42)\ge146\Rightarrow H_5(27)=223$. The limiting argument is in the manuscript. Both the general relative lower bound and the 146-move lower bound remain open. [Proof and the 27-disk example](docs/en/general-peg-propagation.md)

For essential paths with free endpoints, put $J=\binom{p+1}3$. Each of the first **three** disks beyond $J$ adds exactly four moves for every $p\ge4$. At the third offset the exact costs on five, six and seven pegs are 42, 67 and 103. The manuscript reduces the third offset to boards with at most six pegs and uses finite proofs checked by Lean's LRAT checker. Five-peg projections give $\Gamma_5(24)=46$, $\Gamma_5(25)=50$ and **$114\le\Gamma_5(42)\le146$**. At arbitrary offsets the slope-four lower bound holds whenever the missing-single pairs and unused triples are pairwise disjoint. [Proofs and certificate checks](docs/en/general-peg-short-trips.md)

For **every $p\ge3$**, Lean verifies FS optimality through **$\binom{p+1}{3}$ disks**. The proof counts the moves needed to evacuate a tower onto $q$ prescribed pegs. Beyond this range, any first counterexample must satisfy a further condition. For each occupied final peg $C$, disks ending outside $C$ must at some instant occupy every non-source peg. The instant can differ for each $C$. [Evacuation bound and first-counterexample condition](docs/en/general-peg-evacuation.md)

The manuscript extends optimality to **$\binom{p+1}{3}+5$ disks for every $p\ge3$**, giving $H_6(40)=289$ and $H_7(61)=431$. With $J=\binom{p+1}{3}$ it gives $H_p(J+e)\ge F_p(J)+12e+4\min(e,5)$ for all $e\ge0$. The induction uses Bousch's four-peg result and the project's five-peg bounds. Lean verifies the cut, matching, peg replay and tracking lemmas, including the simultaneous replacement of several two-move visits by direct moves. The general interval count and the final induction are manuscript proofs. [Fifth disk and a split test at any level](docs/en/general-peg-fifth-disk.md) · [First four disks beyond the boundary](docs/en/general-peg-outside-intervals.md)

At any FS level, consider the large moves needed before a given peg can finish receiving large disks. Moves using disjoint pegs may be postponed. If that history leaves two or more pegs available, fictitious small disks can wait on several pegs at once. This gives a lower bound on the actual large moves and excludes one class of candidates at six pegs and 41 disks. Lean checks the reordering and the lower bound for arbitrary peg and disk counts. [Proof, first-counterexample condition and 41-disk example](docs/en/general-peg-move-order.md)

## Reproduce the checks

From the repository root, with Lean 4.19.0 (pinned in [lean-toolchain](lean-toolchain)) and Node.js installed, run

~~~sh
lake build
node checks/verify26-witness.cjs
node checks/verify-five-peg-cutoff.cjs 52 52
~~~

The build checks the 34 Lean modules. The second command replays the 103-move witness. The third checks level 52 and repeats the size calculation using levels 50 and 51. Omit the two arguments to check all 4,044 levels from 52 through 4095. For the 26-disk lower bound, you can replay the final search from the supplied data or regenerate the intermediate sets. [Finite search instructions](docs/en/finite-search.md#reproduce-the-26-disk-result)

## Read the proofs

- **Review the Lean result.** Start with the statement about the smallest counterexample, then follow its dependencies back to Bousch. The guide explains how the proof derives Grosu’s lower bounds and handles both the saturated and interior cases. [Cutoff proof guide](docs/en/cutoff.md)
- **Review the computations.** The guide explains evacuation, why the search may delete a disk, and what each part of the 26-disk check establishes. [Finite search guide](docs/en/finite-search.md)
- **Explore a particular argument.** The English guide gives the question and result of every Japanese research note, with links to the detailed derivations. [Guide to the research notes](docs/en/README.md)

The [Lean sources](lean/), [Node.js and C++ checkers](checks/), and [compressed search data](data/) are included here. AI assisted with the arguments, implementation and writing. The manuscript and computations await independent reproduction and peer review.
