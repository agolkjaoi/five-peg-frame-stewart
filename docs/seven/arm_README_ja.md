# Frame–Stewart 研究ノート　2026年12月15日

[目次 / Index](README.md) · [主稿](frame_stewart_seven_ja.md) · [検証範囲](../seven-proof-review.md) · [English review](../en/seven-proof-review.md) · [原本と検算 / ZIP](../../output/review/frame_stewart_seven_proofs.zip)

今回の主稿は [`frame_stewart_arm_ja.md`](frame_stewart_arm_ja.md)。7本の $\Gamma_7$ の最小反例の候補を127〜4367枚に絞る自然言語の証明案である。前提と依存関係は同稿第1節。7本の全証明および一般の杭数の全証明は未完成。基準は [agolkjaoi/five-peg-frame-stewart の 42f5548](https://github.com/agolkjaoi/five-peg-frame-stewart/tree/42f5548eb859c59157ea4616e24a90e2f2e935ce)。

## 検算

Python 3.10 以上、標準ライブラリのみ。展開した直下で最適化オプションを付けずに実行する。

~~~sh
python3 arm9.py > my_arm9.txt
diff arm9_checks.txt my_arm9.txt
python3 chain_short_schedule.py > my_copy.txt
diff copy_checks.txt my_copy.txt
python3 chain_price.py > my_price.txt
diff price_checks.txt my_price.txt
~~~

`arm9.py` の最初の5行は第5.4節の条件付きの算術例。その後が今回の有限表で、端の指定、残った内部の費用、活動枚数と式 (7) の符号を検査する。プログラムは全手順を列挙しない。一般の不等式の証明、手順を挿入できる理由、無限範囲の処理は各稿に記した。新しい証明の Lean 形式化は行っていない。

前稿は [`frame_stewart_signed_ja.md`](frame_stewart_signed_ja.md)。前稿の手順は [`signed_README_ja.md`](signed_README_ja.md) にある。さらに以前の原稿は `previous/` 以下に収録し、直接参照するものを直下にも置いた。前稿中の上限6187枚は今回の主稿で更新される。

## 上限とは独立な検討

- [`gap_extend_ja.md`](gap_extend_ja.md) は要求列のうち1本だけが途中で途切れるときの部分結果。直行辺に関する条件と通常の支持線を仮定する。
- [`next127_ja.md`](next127_ja.md) は127枚で最初に現れる重み8の腕を扱う。後段の利得540の上界は未解決。
- [`eq120_count_ja.md`](eq120_count_ja.md) は重み4の利得120での枚数に関する条件つきの検討。
- [`small_chain_ja.md`](small_chain_ja.md) は中央で使う枚数を変える構成と、厳密な枚数減少による帰納の限界。

~~~sh
python3 gap_extend.py > my_gap.txt
diff gap_checks.txt my_gap.txt
python3 small_chain.py > my_small.txt
diff small_checks.txt my_small.txt
~~~

上記2本は、それぞれ構成例の合法性検査および必要条件の整数検査である。
