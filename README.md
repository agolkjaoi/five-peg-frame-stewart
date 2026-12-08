# 5本杭ハノイの塔と Frame–Stewart 予想

Research notes, Lean 4 proofs, and finite-search code for the five-peg Tower of Hanoi. Assuming two published four-peg distance bounds, the Lean development proves that any least counterexample has at most 11,478,429,700 disks. Verification of the remaining finite range is open in this project.

5本の杭を自由に使い、円盤を1枚ずつ動かして塔全体を別の杭へ移す。真の最少手数を $H_5(n)$、Frame–Stewart の分割法で得られる最少手数を $F_5(n)$ と書く。調べているのは、すべての枚数で $H_5(n)=F_5(n)$ か、という問いである。

## どこまで確かめたか

| 対象 | 結果と検証範囲 |
| --- | --- |
| 21〜26枚 | 研究ノートと有限探索で得た最少手数は順に **127、143、159、175、191、207**。26枚では、小さい25枚を103手で退避する構成と、102手以内を除く下界を組み合わせる。[計算研究ノート](docs/README.md)・[26枚の証明と再現手順](docs/five-peg-two-largest.md) |
| 最小反例の上限 **11,478,429,700枚** | **4本杭の距離下界2本を前提に Lean 検証済み**。最短退避の印の個数と費用を経路から導出した。この上限まで全枚数の下界を確認すれば、任意の枚数に結論が及ぶ。[上限定理と有限範囲への還元](lean/HanoiLargeLevel.lean)・[証明の要点](docs/five-peg-explicit-cutoff.md#interior-marks-lean) |
| 最小反例の候補 **27〜26,456枚** | 原稿が主張する範囲。52〜4095段の不等式には整数検算を使う。この上限の Lean 証明と、範囲内の全枚数の検証は未完。[有限段の還元](docs/five-peg-certified-levels.md)・[整数検算コード](checks/verify-five-peg-cutoff.cjs) |

## 証明をレビューする方へ

最小反例の候補となる退避経路について、小円盤の実際の手数に見合うまで塔から何枚取り除くかを $z$ とし、その打ち切り値を $Z$ とする。手数の不足が $40\cdot2^L$ を超える候補では $z\ge41$ となる。最小の底の円盤を選ぶと、その初出発後に必要な手数から $z\le\lfloor5L^2/12\rfloor+L+2<Z$ が従う。[飽和する場合の証明](docs/five-peg-explicit-cutoff.md#quadratic-essential)

**$41\le z<400$ では有限表から $j$ を選び、$400\le z<Z$ では $j=z+1$ と置く。** どちらでも、退避経路を印で区切った区間数 $B$ に対し、$(B+1)F_4(j)\le(j-z)2^{L-1}$ を証明した。[経路上の費用](lean/HanoiInteriorMarks.lean)

最小反例の上限定理で外部から使うのは、**Bousch の4本杭の塔移送下界と、Grosu の4本杭の全円盤移動下界**である。5本杭で使う下界は後者から Lean で導いた。4本杭の全円盤移動下界も3〜10枚については無条件で証明した。11枚以上では、最大円盤の各移動時に小さい円盤が残り2本の杭の両方を占める場合が残る。[Grosu の下界の形式化](lean/HanoiGrosu.lean)・[上限定理](lean/HanoiLargeLevel.lean)・[証明の要点](docs/five-peg-explicit-cutoff.md#grosu-lean)

## 再現方法

リポジトリのルートで実行する。Lean は [lean-toolchain](lean-toolchain) で 4.19.0 に固定している。JavaScript の検算には Node.js と標準ライブラリを使う。

```sh
lake build
node checks/verify26-witness.cjs
node checks/verify-five-peg-cutoff.cjs 52 52
```

`lake build` は19本の Lean ファイルを検証する。2番目のコマンドは103手の具体例を再生する。3番目は52段だけの整数検算で、出力の `misses.large` と `misses.terminal` がともに0ならその段は通過する。52〜4095段の全検算には引数を省く。26枚の下界を追試する方法は、保存済みの親集合から始める手順と、親集合を生成し直す手順の両方を記載した。[26枚の再現手順](docs/five-peg-two-largest.md)

| ディレクトリ | 内容 |
| --- | --- |
| [docs/](docs/) | 日本語の研究ノート、証明稿、計算の再現手順。詳しい全体像は [計算研究ノート](docs/README.md) にある。 |
| [lean/](lean/) | 合法手・退避経路の定義、分割漸化式、印の選択、条件付き閾値定理。 |
| [checks/](checks/) | Node.js の整数検算と探索、C++ の探索器、4本杭の補助計算。原稿中の検算コマンドはこのディレクトリで実行する。 |
| [data/](data/) | 24〜26枚の最終探索に使う圧縮親集合と、4本杭の距離表。 |

証明の考案、実装、原稿の執筆には AI を使用した。計算と原稿は第三者による追試・査読を受けていない。[研究ノートと AI 使用についての記載](docs/README.md)
