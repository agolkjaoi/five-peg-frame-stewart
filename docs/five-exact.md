# 5本杭の Lean 証明の読み方

[English](en/five-exact.md)・[主定理](../lean/HanoiReplayFiveExact.lean)・[数学的な議論](grosu-replay.md)

## 最初に確認したいこと

`Hanoi.Replay.five_exact` は、任意の自然数 $n$ と、5本から選んだ異なる2杭 $a,b$ を扱う。塔をちょうど $F_5(n)$ 手で移す合法手順が存在し、同じ2杭の間を移すどの合法手順もそれ以上かかる。下界の対象には、退避の順序・円盤の分割・各円盤の移動回数に制限がない。

1. [合法手の定義](../lean/HanoiEvacuation.lean)を確認する。各円盤には小さい順に番号を付ける。各円盤の杭が決まれば、杭の中の上下関係も決まる。手 $(d,q)$ は円盤 $d$ だけを別の杭 $q$ に移す。出発杭にも到着杭にも $d$ より小さい円盤がないことが条件である。`LegalPath` は各手の直前の盤面でこれを検査する。始形・終形の定数関数は塔を表す。
2. [分割費用の定義と検査](../checks/CheckFivePeg.lean)を確認する。[4本杭](../lean/HanoiFourPeg.lean)と[5本杭](../lean/HanoiFivePeg.lean)で分割手順の費用の最小値を定義し、どの分割以下でもあり、等号を達成する分割が存在することを示した。$F_3(n)=2^n-1$ として $p=4,5$ で次が成り立つ。

$$
F_p(0)=0,\qquad F_p(n)=\min_{1\le k\le n}\{2F_p(n-k)+F_{p-1}(k)\}\quad(n>0).
$$

3. [もう一つの主定理](../lean/HanoiReplayFiveExact.lean)を確認する。$\Gamma_5(n)$ は始形・終形を自由に選び、全円盤を少なくとも1回動かす最少手数である。動いた円盤が元の杭に戻ってもよい。`five_essential_exact` は $n\ge4$ で $4\Gamma_5(n)=F_5(n)+9$ を下界と達成例の両方から示す。`five_grosu` では、指定した1杭が空の始形から、全円盤の位置が変わる手順で達成できることも分かる。

## 再検証

リポジトリのルートで [Lean 4.19.0](../lean-toolchain) を使って実行する。

~~~sh
lake build HanoiReplayFiveExact
lake env lean checks/CheckFivePeg.lean
lake env lean --run checks/ReplayFiveKernel.lean
~~~

最初のコマンドは主定理と依存するファイルをビルドする。過去の研究を含む全体は `lake build` で確認できる。2番目は漸化式に加え、塔移送27枚で223手、全円盤移動42枚で146手の例を検証し、定義・定理の型・依存する公理を表示する。両主定理の公理は `propext`、`Classical.choice`、`Quot.sound` のみ。

[最後のコマンド](../checks/ReplayFiveKernel.lean)は `Init` と `Std` だけを読み込んだ新しい環境で、証明に関わる宣言を `Lean.Environment.replay` に渡す。対象は Lean の再検査機能が扱う安全かつ全域的な宣言である。追加の公理や `sorryAx` の直接使用を検出したら停止し、再検査後に主定理が存在することも確認する。使うカーネルは同じ Lean のものである。数学的な定式化と解説については独立した確認を歓迎する。

## 証明の流れ

もし塔移送で1手でも節約できれば、次の段の全円盤移動でも手数を節約できる。[伝播の定理](../lean/HanoiPropagation.lean)でこれを示している。そこで全円盤移動の正確な下界を示す。鍵は、円盤の枚数を固定せず、下界を表す直線の傾きを順に倍にすることにある。

各手が使った杭の組を、向きを忘れて順番に並べた列を $W$ とする。その一部を順番どおりに選び、新たな合法手順として全円盤を動かすことを「再生」と呼ぶ。再生では円盤・移動方向・始形を選び直してよい。仮に任意の枚数で $\mu n\le |W|+K$ が成り立つなら、$i$ 枚で再生した列 $X$ についても $\mu i-|X|\le K$ となる。これを切断した左右で使う。

| 手順 | Lean の対応箇所 |
| --- | --- |
| 経路を左右に切り、中央から外に読む。左右の手数の和は元の手数より高々1大きい。共通の小円盤群を取り除くと左右は別々の杭を避ける。 | [切断](../lean/HanoiReplayCut.lean) |
| 両側で再生し、小円盤群を戻す。合法性・手の順序・省けた手数が保たれる。 | [再挿入](../lean/HanoiReplay.lean)・[一次下界](../lean/HanoiReplaySupport.lean) |
| 左右の費用を合わせる不等式 `PairPrice 5 μ D` から、傾き $2\mu$、定数 $2K+D+1$ の下界を得る。初期値は $\mu=2$, $K=10$ である。 | [傾きに関する帰納法](../lean/HanoiReplayFive.lean) |
| 左右の不等式を証明する。3本杭の再生から[4本杭の最適性](../lean/HanoiReplayFourExact.lean)を得る。左右でともに動く円盤の枚数と位置を調べると、追加円盤が高々2枚の4本杭の手順に帰着できる。 | [場合分け](../lean/HanoiReplayFiveCases.lean)・[配置](../lean/HanoiReplayGeometry.lean)・[集める費用](../lean/HanoiReplayRecover.lean)・[片側の評価](../lean/HanoiReplayMixed.lean) |
| 大円盤が少ない場合を、途中の配置を指定した退避の評価に帰着して証明する。 | [一般の場合](../lean/HanoiReplayRegular.lean)・[帰着](../lean/HanoiReplayEarly.lean)・[退避の評価](../lean/HanoiReplayRoute.lean) |

## 最後の退避の評価

途中で全円盤が $P,I$ の2杭に収まり、その後 $P,D$ が空く。最後に新しい最大円盤を $P$ から $D$ へ動かす1手を足せる。[仮定](../lean/HanoiReplayObservation.lean)では、追加の1枚 $e$ が一度も $P$ に来ていなくても、より大きい追加円盤がすでに $P$ を訪れていればよい。

[小さい側のグループ](../lean/HanoiReplayWindow.lean)は底が $P$ を出るところから、大きい側はそれより後から再生する。小さい側の退避と大きい側の[3本杭移送](../lean/HanoiReplayTransfer.lean)を、重ならない手で[別々に数える](../lean/HanoiReplaySavings.lean)。大きい側で再生開始後に一度も動かない可能性があるのは $e$ だけである。この場合は、3本杭移送の枚数を1枚増やして省略分を補うか、$e$ が最後の杭に入る1手を残す。後者では $e$ を大きい側で最小の円盤として扱い、以後の手がその杭を避けることを使う。[場合分け](../lean/HanoiReplayRoute.lean)には、途中と最後で使用可能な2杭に重なりがない場合も含まれる。

こうして `observation_price → mixed_price → right_price → qFive` が成立し、[両主定理](../lean/HanoiReplayFiveExact.lean)を得る。直前の傾きの下界がすべての枚数で使えるため、原稿の強い補助命題にある再生枚数の上限は不要である。6本以上の全枚数への拡張はこの証明の範囲外である。

## 指定した2本への退避

[解説PDF](../output/pdf/five-peg-final-proof-ja.pdf)の25〜26ページでは、5本杭の塔 $m$ 枚を指定した2本に退避する最少手数が $\min_{a+b=m}(F_5(a)+F_4(b))$ であることを示す。[`five_parking_exact`](../lean/HanoiParkingExtension.lean) は、2回の分割手順で達成でき、同じ2本を使う任意の退避がその手数以上となることを証明する。途中は全ての杭を使ってよい。

例えば23枚の退避に $D$ 手かかるとする。下に4枚追加して退避し、空いた3本で4枚の塔を15手で移す。出発杭と移送先を交換して退避を逆再生すると $223=H_5(27)\le2D+15$。従って $D\ge104$ であり、17枚と6枚に分けて移すと達成する。[一般の式の導出](six-through-72.md)と[検証用の定理一覧](../checks/CheckParkingExtension.lean)を参照。5本の結果は6本で使う探索を必要としない。

~~~sh
lake build
lake env lean checks/CheckParkingExtension.lean
lake env lean --run checks/ReplayFiveKernel.lean general
~~~

## 同じ枚数で直接比べる

[日本語の解説「27枚を222手で移せない理由」](../output/pdf/five-peg-proof-guide-ja.pdf)は、6枚の配置から始めて、同じ枚数で二つの等式を結ぶ。傾きの帰納法から得る下界、塔から取り出した全円盤移動、FS 構成の順に並べると、$n\ge4$ で

$$
F_5(n)+9\le 4\Gamma_5(n)\le H_5(n)+9\le F_5(n)+9.
$$

[この結び方の Lean 検証](../checks/CheckFiveDirect.lean)では、`same_n` が両等式と達成例、`tower` が0枚からの塔移送、`twenty_seven` が傾き4の下界だけで27枚の最適性を導く。既存の5本杭の最終等式を使わず、`qFive` から得た下界を用いる。

~~~sh
lake build HanoiTowerClip
lake env lean checks/CheckFiveDirect.lean
~~~

[解説PDF](../output/pdf/five-peg-final-proof-ja.pdf)の27〜28ページでは別の結び方を紹介する。[`same_size`](../lean/HanoiTowerClip.lean) は $p\ge3$ で $H_p(n)\ge4\Gamma_p(n)-2p+1$ を与える。例えば $\Gamma_5(27)\ge4\cdot27-50=58$ だけで $H_5(27)\ge223$ となる。本文で42枚を経由した証明はこの結果に依存しない。[直接比較の議論](free-slots.md)も参照。

## 連続退避への応用

$L$ 枚の経路で、始点と終点を含む4時点で順に $(0,4),(0,3),(0,2),(0,1)$ を空ける最少手数を $R_5(L)$ とする。時刻が重なってもよい。どの杭も一度は空くので、元の円盤はすべて動く。さらに大きい4枚を杭0の下に足し、各時点でそのうち杭0に残る最小の1枚をもう一つの空き杭へ送る。元の円盤の手順は妨げられない。よって

$$
F_5(L+4)+9=4\Gamma_5(L+4)\le4R_5(L)+16.
$$

[Lean の系](../lean/HanoiReplaySuccessive.lean)は、0枚を含むすべての $L$ で $F_5(L+4)\le4R_5(L)+7$ を証明する。`lake build HanoiReplaySuccessive` で検証できる。
