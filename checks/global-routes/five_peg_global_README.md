# 5本Frame–Stewart：全枚数の構造を調べた研究記録

2026-12-12。**この一式は、一般のFrame–Stewart予想の解決を主張しない。**

主稿は `five_peg_global_routes_ja.md`。有限の円盤数の最適性範囲を延長せず、全枚数を扱う構造・反例族・固定ブロック手順の全サイズ解析を記録した。

## 読む順序

1. `five_peg_global_routes_ja.md`：結論、証明した補題、棄却した命題、未解決の核心。
2. `conceptual_parking_global_memo.md`：終着杭の訪問集合による分離、FSとの同値性、成立する交換、188手の反例と任意枚数の族。
3. `conceptual_audit_memo.md`：1回円盤の切断、利益双対、辺語、有限個の飽和する単調射影指標に対する障害。
4. `conceptual_exchange_block_theorem.md`：6種類の固定ブロック手順を全正整数サイズで排除する証明、二進切断補題、飽和の必要条件。

## 証明の状態

| 内容 | 状態 |
|---|---|
| 訪問集合が最終集合に等しい終着杭があれば、2群の下界を加算できる | 任意枚数の証明あり |
| そのような最短退避が、任意枚数で存在する | 未証明。5杭FSと同値 |
| 1回円盤より大きい円盤を3群に分け、各群を4杭問題で下から評価する | 任意枚数の証明あり |
| 真の完全移送距離の価格再帰 | 未証明。示せれば全FSが従う |
| 有限個の飽和する単調な真部分杭射影だけによる、全辺語の1層potential | 価格が杭数−1より大きい場合、不可能と証明 |
| ピーク占有枚数による特定の分割下界 | 188手の具体的反例と無限反例族あり |
| 固定した6種類のブロック手順 | 全ての正整数サイズでFSより少なくとも2手多いと証明 |
| 二進切断補題と、固定テンプレートの遠方での飽和必要条件 | 任意枚数の証明あり |
| 小さい最短路での終着グラフ検査 | 反証テストのみ。一般証明には使わない |

## 中心となる再現手順

ZIPを展開し、そのディレクトリで実行する。Python 3の標準ライブラリだけで動く。

```bash
python conceptual_exchange_block_verify.py
python conceptual_exchange_certificates.py --exact
python conceptual_parking_capacity_counter.py 5
python conceptual_audit_word_model.py
```

1本目は6型について、有限個の小さい価格の厳密値と、以後全ての価格を覆う有理数多項式の証明書を作る。数値補間・浮動小数点・5杭最適性の仮定は使わない。

2本目は重み付き反例、底固定で帯費用を加算する命題への反例、全員2回動く14手の反例を合法再生する。`--exact` は重み付き距離37・29を独立Dijkstraで確認する。

3本目は22枚188手の全手順を生成し、各手、終点、特別な杭の高さ1制限、底の固定、大円盤の禁止杭を検査する。`conceptual_parking_capacity_counter_L5.json` を生成し直す。引数を変更すると大きい族を生成できるが、全手数が急増するので、任意の大きな引数を検査する必要はない。一般族の証明はノートにある。

4本目は以前得た36枚98手のessential経路で、辺語の全36層と、10個の1回円盤による4杭への折り畳みを検査する。`next_sat_cap6_36_witness.json` はその入力であり、FSの反例ではない。

保存された主要出力は、`conceptual_exchange_block_verified.jsonl`、`conceptual_exchange_certificates.log`、`conceptual_parking_capacity_counter_L5.json`、`conceptual_audit_word_model.json`。

## 補助ファイル

- `conceptual_audit_word_potential_counterexample.json`：棄却した三角形potentialの14文字反例。対応する `.py` は反例探索用であり、正しい下界を証明するプログラムではない。
- `conceptual_parking_shadow_lift.py` と `_3_2.json`：各実手に高々1手で追跡する、強すぎるshadow命題への障害。
- `conceptual_parking_terminal_sink.cpp` とログ：小規模の全最短経路DAGにおける終着グラフの検査。これは全枚数の証明ではない。
- `conceptual_parking_heights.cpp`、`conceptual_parking_minoutside.cpp` とログ：一般命題の小反例を探した補助コード。
- `conceptual_exchange_block_dual.py` と `.jsonl`：探索時のSymPy版。中心の検証には不要。
- `conceptual_exchange_weighted.cpp`：重み付き反例の探索元。再現証明書の独立再生だけならコンパイル不要。

## 来歴と範囲

参照リポジトリ：<https://github.com/agolkjaoi/five-peg-frame-stewart>

この検討の基点コミット：`bfa3cfd85d85e7ba447dd559857dd95277a021f9`。リポジトリの追跡ファイルは変更していない。

任意枚数の議論は自然言語の証明であり、Lean形式化・外部査読・新規性の文献上の確定は行っていない。計算は明示例の再生と算術証明書の検査に使う。小例で反例が見つからなかった命題を一般定理に昇格させない。

`MANIFEST.json` に全同梱ファイルのサイズとSHA-256を収めた。証明の意味の検証と、ファイルが一致することの検査は区別する。
