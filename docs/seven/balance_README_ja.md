# Frame–Stewart 予想の研究ノート　全被覆の分割と7本の低い段

[目次 / Index](README.md) · [主稿](frame_stewart_seven_ja.md) · [検証範囲](../seven-proof-review.md) · [English review](../en/seven-proof-review.md) · [原本と検算 / ZIP](../../output/review/frame_stewart_seven_proofs.zip)

基準は [agolkjaoi/five-peg-frame-stewart の 42f5548](https://github.com/agolkjaoi/five-peg-frame-stewart/tree/42f5548eb859c59157ea4616e24a90e2f2e935ce)。2026年12月15日。新しい部分は自然言語による証明案と有限検算で、Lean による形式検証はしていない。7本の全枚数と一般の杭数での FS 予想は未解決として扱う。

## 入口

- [`frame_stewart_balance_ja.md`](frame_stewart_balance_ja.md) が今回の主稿。7本について、両端自由で全員動く最短手数の等式の最小反例があるなら127〜792枚に入る。第8節だけでも上限の計算を読める。これは仮定している補題と以下の手順変換が全て成立する場合の帰結である。
- [`cover_balance_ja.md`](cover_balance_ja.md) は杭数に依存しない部分。全被覆ごとに重みを割り振る補題、二項係数による閉じた式、符号を残す評価を独立に示す。末尾の部分コピーの応用以外は7本の区間列の議論を必要としない。
- [`count3_ja.md`](count3_ja.md) は別の方向から127枚を調べる。[`count2_ja.md`](count2_ja.md) 等を入力とし、下界を377手まで上げる。上限792の証明とは独立である。

## 依存関係

|主稿の箇所|詳細|
|---|---|
|第3節、印のある区間の帰納|[`frame_stewart_marked_ja.md`](frame_stewart_marked_ja.md)、[`chain2_ja.md`](chain2_ja.md)。普通の区間は [`frame_stewart_chain_ja.md`](frame_stewart_chain_ja.md)。|
|第4〜5節、重み128、256|[`chain3_ja.md`](chain3_ja.md)、[`copy4_ja.md`](copy4_ja.md)、[`interval3_ja.md`](interval3_ja.md)、[`anchor4_ja.md`](anchor4_ja.md)、[`dual_ja.md`](dual_ja.md)。最後の稿の第5節に簡略化がある。|
|第6節、静止下位と単私有|[`copy2_ja.md`](copy2_ja.md)、[`copy2_replay_ja.md`](copy2_replay_ja.md)、[`copy3_ja.md`](copy3_ja.md)、[`copy5_ja.md`](copy5_ja.md)、[`copy7_ja.md`](copy7_ja.md)、[`copy8_ja.md`](copy8_ja.md)。|
|第7節、重み64|[`chain4_ja.md`](chain4_ja.md)、[`copy6_ja.md`](copy6_ja.md)、[`interval4_ja.md`](interval4_ja.md)、[`anchor5_ja.md`](anchor5_ja.md)、[`copy9_ja.md`](copy9_ja.md)、[`dual5_ja.md`](dual5_ja.md)。|
|前稿の高い重み|[`marked_README_ja.md`](marked_README_ja.md)、[`arm_README_ja.md`](arm_README_ja.md)、[`signed_README_ja.md`](signed_README_ja.md)、`previous/README_ja.md`。旧稿の数値は各時点の到達点である。|
|独立の集約上界|[`anchor6_ja.md`](anchor6_ja.md) の重み付きグラフにより、4本20枚で任意配置から指定した杭への集約は307手以内。主稿はこの改善を使わない。|

## 再実行

展開した直下で Python 3.10 以上、Bash、g++（C++17）、diff を使う。外部パッケージは不要。Python の最適化オプションは付けない。

~~~sh
bash check_balance.sh
~~~

今回の14本の Python 検算、5本の C++ 検算を実行し、出力を同梱した各出力見本（例として `balance7_checks.txt`）と比較する。C++ の実行ファイルは一時ディレクトリに置く。旧稿の検算方法は上の各 README にある。一般式の値と重みごとの例外表だけを見たい場合には次でよい。

~~~sh
python3 balance7.py
~~~

`balance7.py` の最初の22,506行分の比較は、一般式に誤記がないかを調べるための算術テスト。任意の杭数を扱う論証は [`cover_balance_ja.md`](cover_balance_ja.md) の帰納で行う。区間列の置換の合法性や、全ての手順が各場合のどれかになることは自然言語で検討している。プログラムはその部分を検証しない。7本792枚の状態空間の探索も行っていない。
