# 5本杭ハノイの塔と Frame–Stewart 予想

Research notes, Lean 4 proofs, and finite-search code for the five-peg Tower of Hanoi. The Lean development proves a conditional bound on the size of a least counterexample. The five-peg conjecture remains open in this project.

5本の杭を自由に使い、円盤を1枚ずつ動かして塔全体を別の杭へ移す。真の最少手数を $H_5(n)$、Frame–Stewart の分割法で得られる最少手数を $F_5(n)$ と書く。調べているのは、すべての枚数で $H_5(n)=F_5(n)$ か、という問いである。

## どこまで確かめたか

| 対象 | 結果と検証範囲 |
| --- | --- |
| 21〜26枚 | 研究ノートと有限探索で得た最少手数は順に **127、143、159、175、191、207**。26枚では、小さい25枚を103手で退避する構成と、102手以内を除く下界を組み合わせる。[計算研究ノート](docs/README.md)・[26枚の証明と再現手順](docs/five-peg-two-largest.md) |
| 最小反例の上限 **11,478,429,700枚** | **条件付きで Lean 検証済み**。`least_failure_le_cutoff_of_interior_marks` は、既知の距離下界と、下記の $41\le z<Z$ での印の費用評価を仮定する。[Lean 定理](lean/HanoiLargeLevel.lean)・[対応する原稿](docs/five-peg-explicit-cutoff.md) |
| 最小反例の候補 **27〜26,456枚** | 原稿が主張する範囲。52〜4095段の不等式には整数検算を使う。この上限の Lean 証明と、範囲内の全枚数の検証は未完。[有限段の還元](docs/five-peg-certified-levels.md)・[整数検算コード](checks/verify-five-peg-cutoff.cjs) |

## 証明をレビューする方へ

式 (4) は、小円盤の塔の分割手数と実際の小円盤の手数との差を $40\cdot2^L$ 以下に抑える主張である。原稿では、この差を埋めるのに塔から何枚引けばよいかを $z$ とし、上限を $Z$ と置く。**$z=Z$ の場合を Lean で排除した。** $L\ge4096$、$m\ge T_L$ のとき、小さい塔の帰納仮定と4本・5本杭の距離下界から、任意の配置で全 $m$ 枚を動かすには $\lfloor 2^L L^2/12\rfloor+1$ 手以上を要する。これを最小の底の初出発後に適用すると、すでに $Z$ より小さい枚数で差を埋められる。[Lean の証明](lean/HanoiSaturated.lean)・[原稿の定数と別証](docs/five-peg-explicit-cutoff.md#quadratic-essential)

**次のレビュー対象は $41\le z<Z$ での印の総費用である。** 退避経路から Lean が生成する区間数を $B$、$U_L=L(L+1)/2$ とする。残るのは、仮想の4本杭の塔を動かす費用が $(B+1)F_4(j)\le(j-z)2^{L-1}$ になる $z\le j\le U_L$ を、その経路について一つ見つけること。これを仮定した `least_failure_le_cutoff_of_interior_marks` が元の上限を与える。$41\le z<400$ の数表は検証済みで、実際の印の個数との接続は残っている。[閾値定理と費用の定義](lean/HanoiLargeLevel.lean)・[有限表の証明](lean/HanoiIntervalBound.lean)

## 再現方法

リポジトリのルートで実行する。Lean は [lean-toolchain](lean-toolchain) で 4.19.0 に固定している。JavaScript の検算には Node.js と標準ライブラリを使う。

```sh
lake build
node checks/verify26-witness.cjs
node checks/verify-five-peg-cutoff.cjs 52 52
```

`lake build` は16本の Lean ファイルを検証する。2番目のコマンドは103手の具体例を再生する。3番目は52段だけの整数検算で、出力の `misses.large` と `misses.terminal` がともに0ならその段は通過する。52〜4095段の全検算には引数を省く。26枚の下界を追試する方法は、保存済みの親集合から始める手順と、親集合を生成し直す手順の両方を記載した。[26枚の再現手順](docs/five-peg-two-largest.md)

| ディレクトリ | 内容 |
| --- | --- |
| [docs/](docs/) | 日本語の研究ノート、証明稿、計算の再現手順。詳しい全体像は [計算研究ノート](docs/README.md) にある。 |
| [lean/](lean/) | 合法手・退避経路の定義、分割漸化式、印の選択、条件付き閾値定理。 |
| [checks/](checks/) | Node.js の整数検算と探索、C++ の探索器、4本杭の補助計算。原稿中の検算コマンドはこのディレクトリで実行する。 |
| [data/](data/) | 24〜26枚の最終探索に使う圧縮親集合と、4本杭の距離表。 |

証明の考案、実装、原稿の執筆には AI を使用した。計算と原稿は第三者による追試・査読を受けていない。[研究ノートと AI 使用についての記載](docs/README.md)
