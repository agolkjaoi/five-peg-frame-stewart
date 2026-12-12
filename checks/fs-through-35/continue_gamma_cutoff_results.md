# 新しい essential 下界を入れた cutoff の局所再計算

## 結果

既存の `verify-five-peg-cutoff.cjs` のコピーに

\[
\Gamma_5(n)\ge\max\{n,2n-10,4n-50\}
\]

を初期下界として入れると、最小反例の上界は **23,658 枚から 23,657 枚へ下がる**。主リポジトリのファイルは変更していない。

既存の 52 段以上の認証を再利用し、新しく必要なのは 51 段で `largeDeficit(51,23657)` が `true` となることだけである。第二引数 `coveredThrough=C` は、枚数が `C` 以下のセルを検査から外し、`C` を超えるセルを全て排除する指定である。

この結合の安全性は別担当が独立に確認した。新しい初期下界は任意枚数に無条件で成立し、既存の最小反例に関する帰納仮定を強めない。49 段以下は既存の上界 23,631、50 段は既存の 23,653 超の認証、51 段の終盤は既存の認証、52 段以上も既存の認証を使える。

## 変更した部分

`basicEssential(n)` を上式の右辺とし、以下の三か所で使った。

1. `extendEssential(L)` の初期値を `max(basicEssential(T_L), grosu)` にした。
2. 各段内の sample の初期値を `max(previousSample, basicEssential(t))` にした。
3. `essentialAtSize(size, unit)` の初期値と最後の下限を `max(essential[L], basicEssential(size))` にした。

`require("./hanoi-gather-costs.cjs")` だけは、コピーを別ディレクトリから実行するため、元ファイルへの絶対パスに直した。数学的な判定式は変更していない。再計算したのは 1〜52 段の essential 下界であり、4,044 段の全証明の再実行はしていない。

## 数値比較

| 注入した初期下界 | \(\Gamma_5(T_{51})\) の認証値 | \(\Gamma_5(T_{52})\) の認証値 | 23,658 枚セル |
|---|---:|---:|---|
| 元のまま | 197272177232314369 | 421491185438162945 | 残る |
| sample 内にも \(n\) を適用 | 197272177232314369 | 421491185438162945 | 未検査 |
| \(\max(n,2n-10)\) | 197384327418347521 | 421719883856740353 | 残る |
| \(\max(n,2n-10,4n-50)\) | 197496477604380673 | 421948582275317761 | 排除できる |

ここで \(T_{51}=23426\)、\(T_{52}=24804\)。新しい \(4n-50\) が、上端 1 枚の改善に実際に必要だった。

元のコピーでは `largeDeficit(51,23657)` が `false` となり、既存の残存セルを正確に再現した。

```text
r = 23450, k = 207, n = 23658
markers = 8
remaining = 234187180613828608
Nhi = 36915003390951423
```

新しいコピーでは、`largeDeficit(51,23657)` と `largeDeficit(51,23658)` はともに `true`。一方、`largeDeficit(51,23656)` は `false` となり、次のセルが残る。

```text
r = 23449, k = 207, n = 23657
markers = 8
remaining = 234187180613828608
Nhi = 36690703018885119
```

この残存セルは、23,657 枚の反例や該当する合法経路の存在を示さない。現在の不等式群ではまだ排除できない、という意味に限る。

追加で 52 段だけ `largeDeficit(52)` と `terminal(52,cert)` も実行し、ともに `true` を確認した。

## 再現ファイル

- `continue_gamma_cutoff_prepare.py`: 元コードから比較用コピーを生成。
- `continue_gamma_cutoff_base.cjs`: 元の下界。
- `continue_gamma_cutoff_n.cjs`: sample 内を含めて \(n\) を適用。
- `continue_gamma_cutoff_two.cjs`: \(\max(n,2n-10)\)。
- `continue_gamma_cutoff_new.cjs`: 新しい三項の下界。
- `continue_gamma_cutoff_search.cjs`: 23,657 から下向きに局所判定。
- `continue_gamma_cutoff_*.json`: essential 配列、段内 sample、端点近くの `essentialAtSize` の全数値。
- `continue_gamma_cutoff_*_endpoint.log`, `continue_gamma_cutoff_search.log`: セルの判定ログ。

実行例:

```bash
python continue_gamma_cutoff_prepare.py
node continue_gamma_cutoff_base.cjs --endpoint
node continue_gamma_cutoff_two.cjs --endpoint
node continue_gamma_cutoff_new.cjs --endpoint --level52
node continue_gamma_cutoff_search.cjs
```

各比較コピーの最初の出力行は数値配列の JSON、その後が端点・段の判定である。
