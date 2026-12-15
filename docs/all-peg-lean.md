# 任意の杭数での塔移送と全円盤移動の最少手数

[English](en/all-peg-lean.md) ・ [最終定理](../lean/HanoiAllExact.lean) ・ [定理の型と公理](../checks/CheckAllExact.lean) ・ [カーネルでの再検査](../checks/ReplayAllKernel.lean)

## 何を証明したか

$p\ge3$ 本の杭と $n\ge0$ 枚の円盤を考える。$H_p(n)$ は異なる指定した2杭の間で塔を移す最少手数、$\Gamma_p(n)$ は始形も終形も自由に選び、各円盤を少なくとも1回動かす最少手数である。Lean で次の二つを証明した。

$$
H_p(n)=F_p(n),\qquad
\Gamma_p(n)=
\begin{cases}
n & n<p-1,\\
(F_p(n)+2p-1)/4 & n\ge p-1.
\end{cases}
$$

[HanoiAllExact](../lean/HanoiAllExact.lean) の `Hanoi.frame_stewart_exact` と `Hanoi.grosu_exact` は、それぞれ等号を達成する合法手順の存在と、全ての合法手順に対する下界を組にしている。後者の大きい側の式は自然数の切り捨てを避けるため、両辺を4倍して記述した。

## 定式化を確認する

1. [HanoiEvacuation](../lean/HanoiEvacuation.lean) の `Board n p` は各円盤の杭を返す関数。円盤番号が小さいほど小さく、各杭での積み順は一意に決まる。`Legal` は移動元と移動先が異なり、動かす円盤より小さい全円盤がそのどちらにもいないことを要求する。`place` はその1枚の位置だけを変える。`LegalPath` と `run` はこれを順に適用する。
2. [Visits](../lean/HanoiEssential.lean) はその円盤が手順に現れること。元の杭に戻ってもよい。塔移送は指定した両端だけを固定し、途中の配置を制限しない。
3. [Plan](../lean/HanoiPropagation.lean) は分割で作れる費用だけを定める。添字 $i$ は $p-3$。`frameStewart p n` はその最小値で、定義に実際の塔間距離は使わない。`frameStewart_recurrence` と `FrameStewartRecurrence.unique` は次の漸化式と $p\ge3$ での一意性を証明する。

$$
F_3(n)=2^n-1,\qquad F_p(0)=0,\qquad
F_p(n)=\min_{1\le k\le n}\bigl(2F_p(n-k)+F_{p-1}(k)\bigr)
\quad(p\ge4,\ n>0).
$$

最後の最小化は「全ての分割の費用以下」と「等号を達成する分割がある」の二条件で表す。大きい側の $k$ 枚は空にできず、小さい側は空でもよい。

## 証明の中心

全円盤が動いた合法手順の長さを $m$ とする。$v=2^t$ に対して、全ての杭数 $a$ と全ての枚数 $n$ で

$$
vn\le m+K_t(a),\qquad
K_0(a)=K_t(0)=0,\qquad
K_{t+1}(a+1)=K_{t+1}(a)+2K_t(a+1)+a
$$

を示す。$K_t(a)$ は [cap](../lean/HanoiAllPegWitness.lean) である。$t=0$ は各円盤が1回以上動くことそのもの。帰納段階で重みを $v$ から $2v$ にするのが [upgrade](../lean/HanoiIntervalUpgrade.lean) である。

たとえば5本なら $K_1(5)=10,\ K_2(5)=50,\ K_3(5)=190$。27枚について $m\ge\max(27,44,58,26)=58$ を得る。ここで使った傾きは $1,2,4,8$。このうち傾き4の下界が鋭く、$H_5(27)=4\cdot58-9=223$ となる。

### 手順をどう分解するか

[Reads](../lean/HanoiReplayGates.lean) は実手の両端の杭を記録し、必要なら空き杭の観測も間に挟む。最小円盤を消すと、残った手順の各手でその円盤は両端を避けていた。この関係を [Walk](../lean/HanoiIntervalWalk.lean) が表す。残る各円盤は依然として1回以上動いている。

区間の片側では、境界の共有杭集合 $D$ の中だけで行う任意の準備を先頭に許す。準備とその側の杭対列をつなぎ、そこから順序を保って手を選び、$r$ 枚全てを動かす長さ $\ell$ の合法手順を再生する。[Limit](../lean/HanoiAllPegWitness.lean) はこの全てについて $vr-\ell\le b$ と言う。これにより、分割後の片方が隣の共有杭に収まるとき、その部分を隣の準備に組み込める。

### 切断と投影の二つの分岐

各区間の杭集合を $S$、左右の境界を $L,R\subseteq S$ とする。区間の両端には、それぞれ境界外の杭を一つ使わずに済む部分を取る。間の部分で切り、左を順方向、右を逆方向に読む。[Window](../lean/HanoiIntervalWindow.lean) は許される**全ての切断**について、左右の `Limit` の上界の和を管理する。実手を左右で共有する切断では $u$ 以下、手の間で切る場合は $u+1$ 以下とする。共有した1手を投影で消すとそこが隙間になるため、この差が必要になる。

[Bag](../lean/HanoiIntervalBag.lean) の費用は $K_{t+1}(|S|)-2K_t(|S|)+u$。隣接する区間をつなぐとき、共有境界 $D$ ごとに $K_{t+1}(|D|)$ を一度引く。和を $c$、区間列の順位を $\sum_S3^{|S|}$ とする。費用計算には負の補正もあるため整数を使う。

- **切断できるとき**。左右で異なる境界外の杭を一つずつ避けられ、左右の上界の和が $u+1$ 以下なら、幅 $s$ の区間を幅 $s-1$ の二つに分ける。[Divide.reduce](../lean/HanoiIntervalChain.lean) では共有境界の幅 $s-2$ の項も含めて費用が増えない。隣に吸収される場合も含め、$2\cdot3^{s-1}<3^s$ なので順位は下がる。
- **切断できないとき**。[Bag.project](../lean/HanoiIntervalBag.lean) で最小円盤を消す。境界でその円盤のいる杭が共有集合に含まれれば $v$、それ以外は0とし、左右の値を $l,r$ とする。削除手数と費用減少の和は $|l-r|$ 以上、その円盤が区間内で動けばさらに $2v-l-r$ 以上である。隣との境界値は一致するので [Pays.join](../lean/HanoiIntervalChain.lean) によって同じ評価が区間列にも成り立つ。両外端の共有集合は空で、円盤はどこかで動く。従って全体で $2v$ 以上を得る。

[chain_bound](../lean/HanoiIntervalUpgrade.lean) は枚数、次に順位について帰納し、$2vn\le m+c$ を得る。最初は全杭を使う1区間で $u=2K_t(p)$ と置けるので、$c=K_{t+1}(p)$。これで重みを倍にする段階が閉じる。杭数ごとの探索や証明書は要らない。

### 最小値へ戻る

[lines と cell_bound](../lean/HanoiAllPegWitness.lean) は各傾きの下界を対応する分割費用に換算する。[same_size](../lean/HanoiTowerClip.lean) により $4\Gamma_p(n)\le H_p(n)+2p-1$。一方、分割手順から $H_p(n)\le F_p(n)$。$n\ge p-1$ では鋭い下界が両者をつなぐ。

$$
F_p(n)+2p-1\le4\Gamma_p(n)\le H_p(n)+2p-1\le F_p(n)+2p-1 .
$$

`tower` と `gamma` は低い段と空の塔も含めて処理する。途中の引数 `Upgrade` は証明済みの `upgrade` で埋める。最終定理の仮定に再生不等式や他の杭数の最適性は残らない。

## 再検査

Lean 4.19.0 を使い、リポジトリまたは検証用 ZIP のルートで実行する。

~~~sh
lake build HanoiAllExact
lake env lean checks/CheckAllExact.lean
lake env lean --run checks/ReplayAllKernel.lean
~~~

最後のコマンドは `Init` と `Std` だけを読み込んだ環境で、重みの倍化、漸化式、一意性、二つの最終定理に必要な879宣言をカーネルで再検査する。両最終定理の公理は `propext`、`Classical.choice`、`Quot.sound` のみ。途中の補題は `lake env lean checks/CheckAllPegWitness.lean` で確認できる。

この形式化は原稿の時刻付き記録を、切断ごとの上界と共有杭での準備に置き換えた。検証対象は上記の Lean の定理とその証明である。原稿の全ての中間主張についての逐語的な検証や、第三者による査読とは区別される。
