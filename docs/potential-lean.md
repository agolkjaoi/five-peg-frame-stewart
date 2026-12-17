# 静的ポテンシャル Φ による重み倍増の Lean 証明

[English](en/potential-lean.md) · [中心の証明](../lean/HanoiPotential.lean) · [最終定理](../lean/HanoiPotentialExact.lean)

`Hanoi.Replay.AllPegWitness.Potential` の下に、手順の杭対列だけから値を決める証明を追加した。Lean 4.19.0 で、任意の $p\ge3$ と $n\ge0$ に対し、塔移送と全円盤を一度以上動かす問題の最短手数を求めている。

$$
H_p(n)=F_p(n),\qquad
\Gamma_p(n)=
\begin{cases}
n & n<p-1,\\
(F_p(n)+2p-1)/4 & n\ge p-1.
\end{cases}
$$

## まず最小値の向きを見る

$v=2^t$ を固定する。既に $s\le p$ 本で $vn\le m+K(v,s)$ が分かっているとする。Lean でこの仮定を `Old t p` と呼ぶ。$B_s=K(v,s)$ が `cap t s`、$A_s=K(2v,s)$ が `cap (t+1) s` である。

分割、各区間の杭集合、隣と共有する杭集合をまとめて $U$ と書く。$c(W,U)$ は、各区間の値から記録の長さを引いた分を合計し、各内部境界 $D$ の $A_{|D|}$ を一度ずつ差し引いたもの。Lean の `Chain` にはこの補正量の上界を記録する。上界全体で最小値を取るので余分なゆとりは残らない。

$$
\Phi(W)=|W|+\min_U c(W,U).
$$

最小円盤を消す**前**の最適分割 $U$ を一つ取る。同額なら $\sum_i3^{|S_i|}$ が最小のものを取る。手を消した後も区間、杭集合、境界は維持する。空区間ができてもよい。得られる分割を $U'$ とすると、証明の向きは

$$
\Phi(W')\ \le\ |W'|+c(W',U')
\ \le\ |W|+c(W,U)-2v
\ =\ \Phi(W)-2v.
$$

一つ目の不等式が `minimal`、二つ目が `Solid.project` である。$U'$ が最適かどうかは仮定しない。両者をつなぐ [`phi_drop`](../lean/HanoiPotential.lean) の証明から読むとよい。

## どこで二度払えるか

1. [`optimum`](../lean/HanoiPotentialMin.lean) が最適分割を整える。2本以上の区間で両側がそろう手がなければ、隙間の両側で不足する杭を選ぶ。同じ杭ならその杭を外し、違う杭なら区間を二つに分ける。どちらも値を増やさず順位を下げるので最適性に反する。
2. [`Solid.carry`](../lean/HanoiPotentialMin.lean) が、最小円盤が静止している間の始点 $x$ について $x\in L\iff x\in R$ を証明する。最初に動く区間まで左外端の空集合からこの判定を運ぶと、始点は左境界に入っていない。最後に動く区間では逆向きに同じ議論ができる。
3. [`paid` と `project_center`](../lean/HanoiPotentialCut.lean) が各候補の手を扱う。左から必要な杭がそろえば、始点も既に登場したので最小円盤は動いた。準備付き再生にこの円盤を戻すと、長さ込みの左の値で $v$ を確保できる。右も同様。候補の手がすべて消えた場合は、そのうち一手が元の左右に二重に含まれていた分が隙間への切り替えを支払う。
4. [`Solid.project`](../lean/HanoiPotential.lean) が最初と最後に動く区間でのみ支払いを要求する。同一区間でも、最小円盤が一度しか動かない場合でもよい。`phi_nonneg`、`phi_upper`、`phi_drop` から円盤数だけで帰納し、$2vn\le\Phi(W)\le |W|+A_p$ を得る。

## 手書きの式との対応

[HanoiPotentialFormula](../lean/HanoiPotentialFormula.lean) は独立に読み飛ばせる照合用モジュールである。

- `gain_attained` は準備込みで $P_D(X)=|X|+\max(vk-l)$ の最大利得を取る再生の存在を示す。
- `block_formula` は $s\ge2$ で両境界が真部分集合のとき、区間の上界条件と手書きの式との同値を示す。両側がそろう手があれば**すべて**の候補で上界を課し、なければ**一つ**の適格な隙間で十分である。この量化の違いが最大と最小に対応する。
- `proper_price` が1本の杭の例外を扱う。`proper_layout` と `phi_formula` は片側が全杭となる区間も許した最小値が同じであることを示す。

## 検証

リポジトリまたは検証用 ZIP のルートから実行する。

```sh
lake build HanoiPotentialExact HanoiPotentialFormula
lake env lean checks/CheckPotential.lean
lake env lean --run checks/ReplayPotentialKernel.lean
```

倍増までの [HanoiPotential](../lean/HanoiPotential.lean) は旧版の倍増モジュールをインポートしない。既存の再生、分割費用の恒等式、既知の重みでの利得を達成する構成などは共有する。最終段で同じ $F_p$ を使うため [HanoiAllExact](../lean/HanoiAllExact.lean) から定義と分割計画の仕様を参照する。[再検査](../checks/ReplayPotentialKernel.lean) は実際の依存先をたどり、旧版の倍増定理・境界の支払い・最終定理などが入れば失敗する。Lean の Init と Std だけを土台に再検査する。
