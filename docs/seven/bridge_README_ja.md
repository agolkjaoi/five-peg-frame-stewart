# 7本の Frame–Stewart 予想　重み16の再生不等式と重み8の一部

[目次 / Index](README.md) · [主稿](frame_stewart_seven_ja.md) · [検証範囲](../seven-proof-review.md) · [English review](../en/seven-proof-review.md) · [原本と検算 / ZIP](../../output/review/frame_stewart_seven_proofs.zip)

2026年12月15日。基準は [リポジトリ 42f5548](https://github.com/agolkjaoi/five-peg-frame-stewart/tree/42f5548eb859c59157ea4616e24a90e2f2e935ce)。追加部分は自然言語の証明案と有限検算で、形式検証や独立査読は未了。

## どこから読むか

1. [`frame_stewart_bridge_ja.md`](frame_stewart_bridge_ja.md) が今回の主稿。第3節に $Q_7(8)$ の場合分けと参照先、第5節に $\Gamma_7$ の最小反例の上限が462枚から252枚になる理由を示す。第6節と [`copy13_ja.md`](copy13_ja.md) が次の $Q_7(4)$ で得た部分結果。7本の全枚数と一般の杭数の結論は未解決。
2. [`chain2_ja.md`](chain2_ja.md) に端の印と区間列への帰納。[`chain7_ja.md`](chain7_ja.md) と [`static8_ja.md`](static8_ja.md) に小さい幅と左で静止する下位の処理。
3. 幅6の共有3、4本では [`anchor9_ja.md`](anchor9_ja.md)、[`interval7_ja.md`](interval7_ja.md)、[`interval9_ja.md`](interval9_ja.md)、[`dual8_ja.md`](dual8_ja.md)、[`bridge8_ja.md`](bridge8_ja.md) を追加した。[`interval7_ja.md`](interval7_ja.md) 第7.1節から直接 [`interval9_ja.md`](interval9_ja.md) に進む。
4. 幅6の共有5本では [`copy12_ja.md`](copy12_ja.md)、[`chain8_ja.md`](chain8_ja.md)、[`chain9_ja.md`](chain9_ja.md) の順に読む。最後の置換では、消した円盤の最終移動も参照して反対側を切る。
5. 過去のノートは [`merge_README_ja.md`](merge_README_ja.md) と [`balance_README_ja.md`](balance_README_ja.md) からたどれる。前の版で「残る」と書かれた場合や数値は当時のもの。特に前稿では今回の証明に使う重み16の一部を付録としていた。

## 検算

展開先の直下で Bash、Python 3.10以上、NumPy、g++（C++17）、diff を使う。Python の最適化と C++ の NDEBUG は無効にする。

~~~sh
bash check_bridge.sh
bash check_merge.sh
bash check_balance.sh
~~~

一つ目が今回の追加分、二つ目と三つ目が前の2段の検算である。ログを同梱のテキストと比較する。`copy12_checks.txt` だけは C++ と Python の順に出力を合わせている。`copy13.py` は主稿の定数と次の段の不等式を確認する。[`chain8_ja.md`](chain8_ja.md)、[`chain9_ja.md`](chain9_ja.md)、[`interval9_ja.md`](interval9_ja.md) は個別のプログラムを必要としない。

確認対象は条件を満たす整数の範囲、無向対の列、少数枚の配置に対する距離などである。127〜252枚を探索してはいない。切断や再生が合法であること、全場合が該当する整数条件に帰着することは証明本文による。
