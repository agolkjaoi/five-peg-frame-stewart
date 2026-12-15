# Frame–Stewart 予想の研究ノート　塔の一時分割と7本の重み32

[目次 / Index](README.md) · [主稿](frame_stewart_seven_ja.md) · [検証範囲](../seven-proof-review.md) · [English review](../en/seven-proof-review.md) · [原本と検算 / ZIP](../../output/review/frame_stewart_seven_proofs.zip)

2026年12月15日。[基準にしたリポジトリの版](https://github.com/agolkjaoi/five-peg-frame-stewart/tree/42f5548eb859c59157ea4616e24a90e2f2e935ce)。今回の証明は自然言語で記したもの。数値と有限列の検査にプログラムを使っている。Lean での形式化と外部査読は未了。

## 読む順序

1. [`frame_stewart_merge_ja.md`](frame_stewart_merge_ja.md) が主稿。7本の両端自由の全員活動手数 $\Gamma_7$ の等式の最小反例が存在すれば127〜462枚にある、という条件付きの結論を示す。区間の消去と置換の共通部分は [`chain2_ja.md`](chain2_ja.md)、高い段は [`frame_stewart_balance_ja.md`](frame_stewart_balance_ja.md) と [`frame_stewart_marked_ja.md`](frame_stewart_marked_ja.md) を使う。
2. [`chain5_ja.md`](chain5_ja.md)、[`copy10_ja.md`](copy10_ja.md)、[`copy11_ja.md`](copy11_ja.md) で幅4、5の普通の区間、および静止下位と単私有の処理を読む。混合した出元の予算には [`copy2_ja.md`](copy2_ja.md) と [`copy2_replay_ja.md`](copy2_replay_ja.md) を使う。
3. 幅6の印つき端の残りは [`interval5_ja.md`](interval5_ja.md)、[`anchor7_ja.md`](anchor7_ja.md)、[`dual6_ja.md`](dual6_ja.md)、[`merge16_ja.md`](merge16_ja.md)。4本での集約は [`anchor6_ja.md`](anchor6_ja.md)、全被覆の分割は [`cover_balance_ja.md`](cover_balance_ja.md)。新しい一時分割だけを読む場合は [`merge16_ja.md`](merge16_ja.md) 第4節が短い。
4. 前稿までの依存関係と再実行は [`balance_README_ja.md`](balance_README_ja.md) からたどれる。同梱の前稿の表題や結論にある上限は、各稿の時点の数値である。

## 主稿の上限には使わない付録

- 次の重み16の部分結果を [`chain6_ja.md`](chain6_ja.md)、[`interval6_ja.md`](interval6_ja.md)、[`anchor8_ja.md`](anchor8_ja.md)、[`dual7_ja.md`](dual7_ja.md)、[`merge8_ja.md`](merge8_ja.md) に収録した。$Q_7(8)$ を完結させるには、単私有や静止下位のほか、幅6で費用1と2の残りを処理する必要がある。
- 低い側の127枚は [`count4arms_ja.md`](count4arms_ja.md)、[`count4end_ja.md`](count4end_ja.md)、[`count4_ja.md`](count4_ja.md) を参照。前稿 [`count3_ja.md`](count3_ja.md) の $377\le\Gamma_7(127)\le379$ に対して377手を排除するための検討である。まず共通5本の幅6、6で $M_4=118,\ N\ge106$、次に共通4本の幅6、5で $M_4=107,\ N\ge91$ への還元案を示す。後者で幅6の端が出元、相手側の要求費用が1の場合が残っており、下界を378に更新したとは主張しない。

## 検算方法

展開した直下で Bash、Python 3.10以上、NumPy、g++（C++17）、diff を使う。NumPy は次の重みの `chain6.py` のみで使う。Python の最適化を無効にし、C++ の NDEBUG は定義しない。

~~~sh
bash check_merge.sh
bash check_balance.sh
~~~

最初のスクリプトは今回の各プログラムと `anchor6.cpp` を実行して同梱のテキスト出力と比較する。`dual6words.py` は `dual6.py` から呼ばれる。`copy11_checks.txt` は `copy11.cpp` と `copy11.py` の順の出力。次のスクリプトは前稿の検算である。

重み32の検算だけを行う場合は次でよい。

~~~sh
for name in chain5 copy10 interval5 anchor7 dual6 merge16
do
  python3 "$name.py"
done
g++ -std=c++17 -O3 anchor6.cpp -o /tmp/fs_anchor6
/tmp/fs_anchor6
g++ -std=c++17 -O3 copy11.cpp -o /tmp/fs_copy11
/tmp/fs_copy11
python3 copy11.py
~~~

コードが確認するのは各ノートの整数条件、列挙した対の列や小配置の性質である。上限までのハノイグラフを探索するものではない。区間の帰納、手の移し替え、これらの条件への還元は各稿の論証に依存する。
