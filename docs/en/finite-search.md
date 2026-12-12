# Reproducing the finite searches

[English home](../../README.md) · [Guide to the research notes](README.md) · [日本語の計算研究ノート](../README.md) · [日本語の26枚の証明](../five-peg-two-largest.md)

## From a transfer to an evacuation

Let $e(m)$ be the fewest moves needed to take $m$ disks from a tower on peg $A$ to any arrangement on the three pegs other than $A$ and a designated peg $X$. An evacuation is complete when $A$ and $X$ are empty. The complete tower transfer has minimum length $H_5(m+1)=2e(m)+1$.

To see the lower bound, look immediately before the first move of the largest disk and immediately after its last move. The smaller disks must have completed an evacuation on each side, reading the second side backwards. For the upper bound, evacuate the smaller disks, move the largest disk to $X$, then reverse the evacuation with $A$ and $X$ interchanged. The evacuated disks occupy neither peg, so the two paths join. [Lean development of the path argument](../../lean/HanoiRoundTrip.lean)

| Tower size $n$ | Smaller disks $m$ | Short evacuation budget ruled out | Minimum evacuation $e(m)$ | Minimum transfer $H_5(n)$ |
| ---: | ---: | ---: | ---: | ---: |
| 21 | 20 | 62 | 63 | 127 |
| 22 | 21 | 70 | 71 | 143 |
| 23 | 22 | 78 | 79 | 159 |
| 24 | 23 | 86 | 87 | 175 |
| 25 | 24 | 94 | 95 | 191 |
| 26 | 25 | 102 | 103 | 207 |

The notes combine legal move sequences with lower bounds and finite searches. To see how a search avoids storing all five-peg configurations, delete one disk and all its moves from a legal path. The remaining path stays legal. If the deleted disk moved at least four times, for example, the shorter path has a budget at least four moves smaller. Bounds on how often disks move guarantee a suitable deletion in each search stage. The algorithm fixes one possible rank for the deleted disk, inserts it into the surviving smaller configurations and checks legal moves. Taking the union over admissible ranks covers every path within budget. [Original search argument and tables (Japanese)](../README.md)

## Reproduce the 26-disk result

**Upper bound.** From the repository root, run

~~~sh
node checks/verify26-witness.cjs
~~~

The first words of the output should be `103 legal moves`. The construction parks groups of 16, 6 and 3 disks in $79+17+7=103$ moves. Moving the 26th disk and reversing the evacuation gives $2\cdot103+1=207$. [Witness code](../../checks/verify26-witness.cjs)

**Lower bound.** Suppose 25 disks could be evacuated in 102 moves. After renaming pegs and shortening the path where possible, the two largest of those 25 disks have two possible patterns. Let $D$ be the final peg of the largest and $X$ the other peg that must be empty at the end.

| Where the two largest finish | Their moves in order | How the search excludes the case |
| --- | --- | --- |
| Different pegs | Second largest $A\to P$, largest $A\to D$, with $P\ne D$ a destination peg. | Four- and five-peg distance bounds leave 65 cases. None matches the 36 possible terminal configurations for the 23 smaller disks within the required 88-move prefix, up to peg symmetry. |
| Same peg | Second largest $A\to X$, largest $A\to D$, second largest $X\to D$. | The move order limits the small disks to at most five moves over the last two intervals. Successive deletion and reinsertion leave 218,608 parent configurations at 24 disks and budget 96. Inserting the last disk leaves zero configurations on paths within 102 moves. |

To reproduce both parts using the supplied parent sets, run from the root with Node.js. The second command allows a 5,000 MiB JavaScript heap.

~~~sh
node checks/verify-distinct-largest.cjs
node --max-old-space-size=5000 checks/verify22.cjs check-26 data/verify26-parent.bin.gz
~~~

For distinct pegs, the final output reports `goals: 36` and `matched: 0`. For the same-peg search the expected counts at budgets 102 and 103 are **0** and **117,740**. The second budget is a positive control. The JavaScript checker tries every insertion rank and allows all legal moves at the last stage. It shares the saved parent set with the C++ search. [Distinct-peg checker](../../checks/verify-distinct-largest.cjs) · [Final-stage checker](../../checks/verify22.cjs) · [Parent data](../../data/)

### Regenerate the same-peg parent sets

The full reconstruction uses Node.js and a C++17 compiler. The commands below are for a Windows Visual Studio x64 Developer Command Prompt, starting at the repository root. Use a fresh `check26` output directory within `checks`. The base check compares the 10-disk set with a second implementation. The witness check verifies that projected configurations from the known legal path survive in the generated intermediate sets.

~~~bat
cd checks
mkdir check26
node verify22.cjs base check26\base.bin 10 33
node verify22.cjs check-base check26\base.bin 10 33
cl /nologo /std:c++17 /EHsc /O2 verify22-gate.cpp /Focheck26\solver.obj /Fecheck26\solver.exe
check26\solver.exe check26\base.bin 10 25 102 --thin-pair-26 check26
node verify26-witness.cjs --check check26
node --max-old-space-size=5000 verify22.cjs check-26 check26\corridor-24-96.bin
~~~

The expected SHA-256 of the **uncompressed** 24-disk parent file is `1414e31328b629caab7fe0dd182d63ecec8c54e984dd0fe041c71c0227b40b0a`. The supplied `data/verify26-parent.bin.gz` contains this file. An independent reproduction of the full computation would include regenerating the intermediate sets. [C++ search](../../checks/verify22-gate.cpp) · [Stage-by-stage counts (Japanese)](../five-peg-two-largest.md)

### Earlier tower sizes

For up to 21 disks, run the following from the repository root. The first program checks base distances and explicit move sequences. The next two implement the 21-disk lower-bound search with different state representations.

~~~sh
node checks/verify.cjs
node checks/verify21.cjs
node checks/verify21-separate.cjs
~~~

For 22 disks the search joins the parts of the path around the largest evacuated disk’s move. At 23 disks it rules out a 78-move evacuation of 22 disks by growing the set of possible configurations from a 12-disk base. For 24 and 25 disks the repository supplies the parent data for replaying the final stages. Run these separately from the root. [22-disk commands (Japanese)](../three-targets.md#gate22) · [23-disk commands (Japanese)](../README.md#proof23)

~~~sh
node checks/verify22.cjs check-24 data/verify24-parent.bin.gz
node --max-old-space-size=5000 checks/verify22.cjs check-25 data/verify25-parent.bin.gz
~~~

### Rebuild the searches for 22 through 25 disks

The following commands start in `checks` in a Visual Studio x64 Developer Command Prompt. Use fresh output names. Compile the shared search program once.

~~~bat
cl /nologo /std:c++17 /EHsc /O2 verify22-gate.cpp
~~~

**22 disks.** Rule out a 70-move evacuation and run a positive control at 71 moves. The JavaScript check of the 70-move result uses the C++ search’s 20-disk parent set. [Japanese derivation](../three-targets.md#gate22)

~~~bat
node verify22.cjs base base38.bin 13 38
verify22-gate.exe base38.bin 13 21 70 parent66.bin
node verify22.cjs check parent66.bin
node verify22.cjs base base39.bin 13 39
verify22-gate.exe base39.bin 13 21 71
~~~

**23 disks.** Start at 12 disks and a 38-move budget, then grow to 22 disks and a 78-move budget. The final search should report `front states=0`. [Japanese derivation](../README.md#proof23)

~~~bat
node verify22.cjs base base38-12.bin 12 38
node verify22.cjs check-base base38-12.bin 12 38
verify22-gate.exe base38-12.bin 12 22 78 --save-front front78-22.bin
~~~

**24 disks.** Check the move-count bound, regenerate the parent data, then check the final stage at budgets 86 and 87. The expected counts are 0 and 47,343. [Japanese derivation](../README.md#proof24)

~~~bat
node verify-move-cap.cjs
node --max-old-space-size=7000 verify22.cjs base base37-12.bin 12 37
node --max-old-space-size=7000 verify22.cjs check-base base37-12.bin 12 37
verify22-gate.exe base37-12.bin 12 23 86 --check-24 parent80-22.bin
node verify22.cjs check-24 parent80-22.bin
~~~

**25 disks.** This run produces the 23-disk parent at budget 88. The 26-disk distinct-peg checker reads that parent in gzip format and verifies its uncompressed SHA-256. The last two commands compress the regenerated file and run the checker on it. [Japanese derivation](../README.md#proof25)

~~~bat
mkdir check25
node --max-old-space-size=6400 verify22.cjs base check25\base39-12.bin 12 39
node --max-old-space-size=4000 verify22.cjs check-base check25\base39-12.bin 12 39
verify22-gate.exe check25\base39-12.bin 12 24 94 --check-25 check25
node --max-old-space-size=5000 verify22.cjs check-25 check25\corridor-23-88.bin
node -e "const fs=require('node:fs'), z=require('node:zlib'), f=process.argv[1]; fs.writeFileSync(f+'.gz', z.gzipSync(fs.readFileSync(f)), {flag:'wx'})" check25\corridor-23-88.bin
node verify-distinct-largest.cjs check25\corridor-23-88.bin.gz
~~~

### What is known here about 27 disks?

The older search left three possible lengths for a full 27-disk transfer: **219, 221 and 223 moves**. The first would require a 109-move evacuation. The distinct-peg argument excludes that budget, so any 219-move solution must end with the two largest evacuated disks on the same peg. The [four-peg certificate and transfer argument](through-35.md) now give the exact cost of 223 for the full transfer. To reproduce the distinct-peg check for 27 disks, run `node checks/verify-distinct-largest.cjs --27` from the repository root. [Checker](../../checks/verify-distinct-largest.cjs)
