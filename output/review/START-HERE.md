# All peg counts • 任意の杭数

[Lean 4.19.0 source ZIP](frame_stewart_all_lean.zip) · [English proof guide](../../docs/en/all-peg-lean.md) · [日本語の解説](../../docs/all-peg-lean.md) · [Theorems](../../lean/HanoiAllExact.lean)

**Citation · 引用情報** ([CITATION.cff](../../CITATION.cff))

agolkjaoi. (2026). *Frame–Stewart Optimality and Essential Paths for All Peg Counts in Lean 4* (Version 1.0.0) [Computer software]. Zenodo. [https://doi.org/10.5281/zenodo.25256920](https://doi.org/10.5281/zenodo.25256920)

[Source snapshot · 公開時のソース](https://github.com/agolkjaoi/five-peg-frame-stewart/tree/f7a274631644bd69f673f87920fef191da7fb75a) · [All versions · 全バージョン共通の DOI](https://doi.org/10.5281/zenodo.25256919)

The verification ZIP contains 53 Lean modules, three checks, build files and bilingual guides. Extract it and run the following commands at its root. The [original manuscript ZIP](frame_stewart_all_proofs.zip) is a separate record of the drafts and numerical tests.

検証用 ZIP を展開し、ルートで次の3コマンドを実行する。原稿と数値検算の ZIP は別に保存した。以下の6本杭の旧稿で用いた有限探索は一般定理の検証には不要。

~~~sh
lake build HanoiAllExact
lake env lean checks/CheckAllExact.lean
lake env lean --run checks/ReplayAllKernel.lean
~~~

Verification archive SHA-256 `3f95d396b925587a7a3be2960e97004ad2a240f91d5c86ba90cdf9f1c84873fb`. In the full repository, `python checks/pack-all-lean.py --check` compares its contents against the sources after normalizing newlines.

# Earlier six-peg manuscript • 以前の6本杭の証明候補

**Start with [the proof map](../../docs/en/six-replay-five.md)** or [日本語の証明原稿](../../docs/six-replay-five.md). The links in §1 give the earlier parts in dependency order. Later sections of older notes on remaining numerical cutoffs record intermediate results.

**Status of this earlier archive.** This section describes the computer-assisted argument as it was archived. The Lean conclusions assume the positive-index replay inequalities and the five-peg capacity test. Running the programs below does not check the mathematical reductions from arbitrary paths to the finite tests. The later general Lean theorem linked above includes six pegs.

**当時の検証範囲。** ここから下は6本杭の旧稿に関する説明。Lean の結論は正の添字の再生不等式と5本杭の枚数上限を仮定する。各経路から有限検査への帰着には原稿の確認が必要である。

## Reading order

* [Level 5](../../docs/en/six-replay-five.md) uses [level 6](../../docs/en/six-replay-six.md) for the general procedure. Start with the four-peg lemma in §4 of level 5 for a small self-contained check.
* Read [the original reduction](../../docs/en/six-replay-tail.md#2-setup-and-a-sharper-size-estimate) together with [the definition of the low group](../../docs/en/replay-frontier.md#3-choosing-the-low-group). In particular check the direction of the left preparation, the three common pegs at the new cut, and which activations are debited if shares are erased. [The asymmetric estimate](../../docs/en/replay-corner.md) is a separate input.
* Next inspect [one interval](../../docs/en/six-replay-credit.md), [two concurrent bounds](../../docs/en/six-replay-slopes.md), and [an interval crossing the bottom departure](../../docs/en/six-replay-seven.md). Keep the copy cost separate from all subsequent credits.
* For [the arbitrary-peg averaging rule](../../docs/en/replay-profile.md) see also [日本語](../../docs/replay-profile.md). This is a separate extension. It is unnecessary for the numerical certificate.

## Lean 4.19.0

Run the commands from the repository root or from the extracted [review archive](six-peg-frame-stewart-review.zip) alongside `lakefile.toml`.

~~~sh
lake build
lake env lean checks/CheckFivePeg.lean
lake env lean checks/CheckReplayCoverCredit.lean
lake env lean checks/CheckReplaySlopes.lean
lake env lean checks/CheckSixReplayConclusion.lean
lake env lean checks/CheckReplayProfile.lean
~~~

## Five-peg capacity

See [algorithm and evidence](../../docs/en/free-slots.md). Compile with a C compiler. On Windows the Lean toolchain's leanc also works, with .exe added to the executable names.

~~~sh
cc -O3 -o free-slots checks/free-slots.c
cc -O3 -o free-slots-alt checks/free-slots-alt.c
./free-slots
./free-slots-alt
~~~

Both searches should exclude 21 disks on five pegs. The two implementations respectively expanded 1,334,198 and 1,358,713 states in the review run.

## Main calculations

Python 3.10 or later, standard library only. Do not enable optimization that disables assertions.

~~~sh
python -S checks/verify-six-replay-five.py
python -S checks/verify-six-replay-six.py
python -S checks/verify-six-replay-seven.py
python -S checks/verify-six-replay-slopes.py
python -S checks/verify-six-replay-credit.py
python -S checks/verify-six-replay-order.py
python -S checks/verify-six-replay-restart.py
python -S checks/verify-six-replay-covers.py
python -S checks/verify-six-replay-tail.py
~~~

The first test should report 4,096 six-disk boards, 60 hard nine-disk boards, 16,078 numerical rows for the missed peg, 99 suffixes, 200 transitions, 28 chronological cases and six empty budget ranges.

## Additional checks

~~~sh
python -S checks/verify-replay-profile.py
python -S checks/verify-replay-profile.py --switches
python -S checks/verify-replay-corner.py
python -S checks/verify-replay-frontier.py
python -S checks/verify-replay-packets.py
python -S checks/verify-replay-triple.py
python -S checks/verify-replay-detour.py
python -S checks/verify-replay-excursion.py
python -S checks/verify-replay-excursion-alt.py
python -S checks/verify-six-replay-paths.py
python -S checks/verify-six-replay-cover-paths.py
python -S checks/verify-free-slots.py
~~~

The separate nine-disk check tests all 250,152 boards satisfying the occupancy condition. The sampled paths are diagnostics. The source snapshot includes the Lean library, the review notes and the checks for this argument. Historical links to other projects, illustrations, older search files and unrelated certificates may require the full repository.
