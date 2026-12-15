# Frame–Stewart 予想の研究ノート　両端の再生

[目次 / Index](README.md) · [主稿](frame_stewart_seven_ja.md) · [検証範囲](../seven-proof-review.md) · [English review](../en/seven-proof-review.md) · [原本と検算 / ZIP](../../output/review/frame_stewart_seven_proofs.zip)

主稿は [`frame_stewart_marked_ja.md`](frame_stewart_marked_ja.md)。基準は [agolkjaoi/five-peg-frame-stewart の 42f5548](https://github.com/agolkjaoi/five-peg-frame-stewart/tree/42f5548eb859c59157ea4616e24a90e2f2e935ce)。2026年12月15日時点の自然言語の証明案と整数検算。新しい主張は Lean 未検証で、7本も一般の杭数も全証明には至っていない。

## 読む順序

1. 主稿第2〜3節は、再生の枚数を制限せずに最小反例を絞る議論。第4節と [`chain2_ja.md`](chain2_ja.md) は印つきの区間列に関する帰納。[`frame_stewart_chain_ja.md`](frame_stewart_chain_ja.md)、[`chain_copy_ja.md`](chain_copy_ja.md) が普通の区間とコピーの詳細である。
2. 主稿第5節と [`copy2_ja.md`](copy2_ja.md)、[`copy2_replay_ja.md`](copy2_replay_ja.md)、[`replay_both_ja.md`](replay_both_ja.md) の第1、5、6節で7本の再生の入力をそろえる。[`frame_stewart_signed_ja.md`](frame_stewart_signed_ja.md) 第3節、第5.1〜5.2節は指定端の表の導出。旧稿で未解決と記した条件のうち何を今回使ったかは主稿を参照する。
3. [`arm_README_ja.md`](arm_README_ja.md)、[`signed_README_ja.md`](signed_README_ja.md)、`previous/README_ja.md` に以前の検算を収録した。従来の上限4367枚、6187枚、15503枚は今回の主稿で更新する。

## 主な検算

Python 3.10 以上、標準ライブラリのみ。展開した直下で最適化オプションを付けずに実行する。次の各差分は空になる。

~~~sh
python3 marked7.py > test_marked7.txt
diff marked7_checks.txt test_marked7.txt
python3 copy2.py > test_copy2.txt
diff copy2_checks.txt test_copy2.txt
python3 replay_both.py > test_replay_both.txt
diff replay_both_checks.txt test_replay_both.txt
python3 chain_short_schedule.py > test_copy.txt
diff copy_checks.txt test_copy.txt
python3 chain_price.py > test_price.txt
diff price_checks.txt test_price.txt
~~~

大きい段の計算は次の通り。

~~~sh
python3 chain_cutoff.py
python3 chain_verify.py
python3 chain_schedule.py
~~~

`marked7.py` は旧稿の `thresholds.py`、`delta_signed.py`、`chain_price.py` を読み込む。`delta_signed.table` の計算は指数1から始めるため、9〜12段の表で前段の上界を外部ファイルから仮定する必要はない。`free` 内の整数の候補探索は上界を一つ選ぶために使い、最適性を必要としない。有限表で最短手順の一般的な構造や全ての経路の合法性まで調べてはいない。

## 独立の補足

- [`count2_ja.md`](count2_ja.md) は重み4の等号の活動枚数を制限する。[`eq120_count_ja.md`](eq120_count_ja.md)、[`next127_ja.md`](next127_ja.md)、[`chain_two_copy_ja.md`](chain_two_copy_ja.md) も参照する。`count2.cpp` は今回追加した有限補題のみの検算である。前稿の検査は `chain_two_copy.cpp` などにある。
- [`copy3_ja.md`](copy3_ja.md)、[`replay_fold_ja.md`](replay_fold_ja.md)、[`anchor3_ja.md`](anchor3_ja.md) は次の重み256に向けた部分結果である。[`anchor2_ja.md`](anchor2_ja.md)、[`gaps2_ja.md`](gaps2_ja.md) は要求列の形に条件を課した一般の杭数の結果である。
- [`copy2_counter_ja.md`](copy2_counter_ja.md) は初期盤面を固定した杭削除の反例。`copy2_counter.py` は最初の具体例を確認する。

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra -pedantic count2.cpp -o test_count2
./test_count2 > test_count2.txt
diff count2_checks.txt test_count2.txt
python3 copy3.py > test_copy3.txt
diff copy3_checks.txt test_copy3.txt
python3 anchor2.py > test_anchor2.txt
diff anchor2_checks.txt test_anchor2.txt
python3 gaps2.py > test_gaps2.txt
diff gaps2_checks.txt test_gaps2.txt
python3 copy2_counter.py > test_counter.txt
diff counter_checks.txt test_counter.txt
~~~
