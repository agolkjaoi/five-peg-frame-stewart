# 7本の Frame–Stewart 予想　証明案と検算

[目次 / Index](README.md) · [主稿](frame_stewart_seven_ja.md) · [検証範囲](../seven-proof-review.md) · [English review](../en/seven-proof-review.md) · [原本と検算 / ZIP](../../output/review/frame_stewart_seven_proofs.zip)

2026年12月15日。[`frame_stewart_seven_ja.md`](frame_stewart_seven_ja.md) が最新の主稿。基準は [リポジトリの 42f5548](https://github.com/agolkjaoi/five-peg-frame-stewart/tree/42f5548eb859c59157ea4616e24a90e2f2e935ce)。追加の7本の証明は人間による独立査読、Lean での形式検証ともに未了。

## 読む順序

1. 主稿の第2〜3節と [`chain10_ja.md`](chain10_ja.md) を読む。[`chain2_ja.md`](chain2_ja.md) に印の定義と切断、[`frame_stewart_chain_ja.md`](frame_stewart_chain_ja.md) に区間列の基礎がある。一般化の中心は [`chain10_ja.md`](chain10_ja.md) 第7節である。
2. 幅5以下は [`pair4_ja.md`](pair4_ja.md)、[`small4_ja.md`](small4_ja.md)、[`static4_ja.md`](static4_ja.md)。幅6の費用2以上は [`dual9_ja.md`](dual9_ja.md)、共有4本の残りは [`anchor13_ja.md`](anchor13_ja.md)。
3. 幅6で共有3本の残りは [`interval10_ja.md`](interval10_ja.md)、[`interval11_ja.md`](interval11_ja.md)。後者から [`dual10_ja.md`](dual10_ja.md)、[`anchor14_ja.md`](anchor14_ja.md)、[`recover6_ja.md`](recover6_ja.md) に分岐する。復元の有限探索は最後の3別紙を重点的に確認する。
4. 主稿の第6節から高い重みに進む。[`bridge_README_ja.md`](bridge_README_ja.md)、[`merge_README_ja.md`](merge_README_ja.md)、[`balance_README_ja.md`](balance_README_ja.md) と各主稿から過去の補題を参照できる。旧稿の「残り」は当時の状況。今回の段で以前の [`copy13_ja.md`](copy13_ja.md) は不要になった。

## 実行方法

展開したディレクトリで Bash、Python 3.10以上、NumPy、g++（C++17）、diff を使う。通常の検査を有効にし、Python の `-O` や C++ の `-DNDEBUG` は使わない。

~~~sh
bash check_seven.sh
bash check_bridge.sh
bash check_merge.sh
bash check_balance.sh
~~~

1行目が今回の追加分で、算術の接続、無向対の部分列、小規模な配置グラフ、復元に対する制約を検査する。原稿内の合法性や帰納の全分岐をコードで検証したものではない。2〜4行目は以前の検算をそのまま収録した。それより前の研究ノートに個別の検算がある場合は各稿を参照。リポジトリ本体やその形式証明は同梱していない。

`seven4.py` は FS 手数を分割漸化式からも計算し、支持線の最大との一致を境界の両隣を含む793枚まで検査する。この算術検査は手順の下界そのものを示さない。7本の127〜252枚を配置グラフで探索する必要はなく、全枚数への論証は主稿第6節にある。
