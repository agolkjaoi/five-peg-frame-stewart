# Frame–Stewart 予想の研究ノート　2026年12月15日

[目次 / Index](README.md) · [主稿](frame_stewart_seven_ja.md) · [検証範囲](../seven-proof-review.md) · [English review](../en/seven-proof-review.md) · [原本と検算 / ZIP](../../output/review/frame_stewart_seven_proofs.zip)

最初に [`frame_stewart_signed_ja.md`](frame_stewart_signed_ja.md) を読む。基準は agolkjaoi/five-peg-frame-stewart の 42f5548。新しい議論は自然言語の証明案。7本と一般の杭数の予想そのものは未解決。本稿が与える最小反例の範囲は $\Gamma_7$ に対するもの。

## 7本の上限の検算

展開したフォルダーで Python 3.10 以上を使い、最適化オプションなしで実行する。

~~~sh
python3 delta_signed.py > my_checks.txt
python3 chain_short_schedule.py >> my_checks.txt
diff signed_checks.txt my_checks.txt
python3 pair_support.py > my_pairs.txt
diff pair_checks.txt my_pairs.txt
python3 chain_price.py
~~~

上の最初の3プログラムが新しい有限表。最後のものは前稿の指定端の表である。大きい指数の還元と検算は `previous/README_ja.md` 以下を参照。前稿一式を `previous/` に保存し、直接参照するファイルは直下にも収録した。予備計算で指定端に両端自由の手順を混ぜていた点を修正済み。指数 $t=10$ ではさらに要求が杭の対であることを使い、空き杭を考慮した集約費用を支払う。`signed_checks.txt` は中間結果の8,567枚まで、`pair_checks.txt` が最終上限6,187枚のための追加計算。

## 一般の杭数の補題

第6節の計算例は `python3 interval_fill.py`。結果は `completion_checks.txt`。第7節の構成の証明は [`low_anchor_s1_interval_ja.md`](low_anchor_s1_interval_ja.md)。`python3 low_anchor_s1_interval.py` で例を検算できる。一般の主張は組合せ的証明に基づく。

## 低い重みの補足

下記は上限6,187の証明には使っていない。[`chain_two_copy_ja.md`](chain_two_copy_ja.md) の第6節以降では、重み4の6本ずつの2区間で等号を仮定したときの片端の置換を扱う。第10、11節で、要求を満たす1枚の経路費用が1となる左右の向きを調べた。これだけで127枚の下界は出ない。[`chain_copy8_ja.md`](chain_copy8_ja.md) には別の重みでの部分結果と、強すぎる局所条件の限界を記す。

次の順の標準出力を `extra_signed_checks.txt` に記録した。C++17 のコンパイラを使用する。

~~~sh
python3 low_anchor_s1_interval.py
python3 chain_four.py
python3 low_anchor_s1.py
c++ -O3 -std=c++17 chain_copy8_scores.cpp -o chain_copy8_scores
./chain_copy8_scores
c++ -O3 -std=c++17 chain_two_copy.cpp -o chain_two_copy
./chain_two_copy
~~~

有限検査は数表、構成の例と有限補題の検算である。手順の変換や帰納自体は Lean で形式化していない。
