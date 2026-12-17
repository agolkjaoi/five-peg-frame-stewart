# 任意の杭数に対する Frame–Stewart 予想の Lean 証明

[English](README.md) · **日本語**

[**主証明の読み方**](docs/potential-lean.md) ・ [最終定理](lean/HanoiPotentialExact.lean) ・ [検証用ソース ZIP](output/review/frame_stewart_potential_lean.zip) ・ [定理の型と公理](checks/CheckPotential.lean) ・ [カーネルでの再検査](checks/ReplayPotentialKernel.lean)

**任意の $p\ge3$ 本、$n\ge0$ 枚**で、指定した異なる2杭の間で塔全体を移す最少手数 $H_p(n)$ が Frame–Stewart の漸化式で与えられることを Lean で証明した。始形と終形を自由に選んで全円盤を少なくとも1回動かす最少手数 $\Gamma_p(n)$ も求まる。

$$
H_p(n)=F_p(n),\qquad
\Gamma_p(n)=
\begin{cases}
n & n<p-1,\\
(F_p(n)+2p-1)/4 & n\ge p-1.
\end{cases}
$$

## 主証明の鍵は最小円盤の最初と最後の移動

各手が使う杭の対を順に並べた列を $W$ とする。重み $v=2^t$ を固定し、列の分割ごとに手数と補正量を足して、最小の値を $\Phi(W)$ とする。最小円盤が一度以上動いたとき、その円盤の手をすべて消した列 $W'$ について、[中心の補題 `phi_drop`](lean/HanoiPotential.lean) は次を示す。

$$
\Phi(W')+2v\le\Phi(W).
$$

消去前の最適分割を一つ選び、最小円盤が最初に動く区間と最後に動く区間から $v$ ずつ回収する。両方が同じ区間でもよい。消去後には、その分割で得た値が新しい最小値の上界になる。[解説](docs/potential-lean.md)では、この不等式から全円盤移動の下界の重みを倍にするまでを追える。

[`Hanoi.Replay.AllPegWitness.Potential`](lean/HanoiPotentialExact.lean) の `frame_stewart_exact` と `grosu_exact` は、等号を達成する合法手順と全ての合法手順に対する下界を与える。[$F_p$ の定義と漸化式の一意性](lean/HanoiAllExact.lean)は両証明で共通である。

## 主証明を検証する

[Lean 4.19.0](lean-toolchain) を使い、リポジトリまたは[主証明の ZIP](output/review/frame_stewart_potential_lean.zip) を展開したディレクトリのルートで実行する。

~~~sh
lake build HanoiPotentialExact HanoiPotentialFormula
lake env lean checks/CheckPotential.lean
lake env lean --run checks/ReplayPotentialKernel.lean
~~~

両最終定理の公理は `propext`、`Classical.choice`、`Quot.sound` のみ。[カーネル再検査](checks/ReplayPotentialKernel.lean)は漸化式と一意性、ポテンシャルの式、最終定理を含む925宣言を `Init` と `Std` の上で検証する。旧版の倍増定理・境界の支払い・最終定理への依存があれば検査は失敗する。有限探索は使わない。

リポジトリで `python checks/pack-all-lean.py --potential --check` を実行すると、ZIP の全ファイルをソースと照合できる。`--check` を外すと ZIP を再作成する。

## 旧版の区間帰納法と引用情報

下の DOI は区間帰納法による公開版を指す。ポテンシャル版は別の [検証用 ZIP](output/review/frame_stewart_potential_lean.zip) に収録した。

**検証済みの版を引用する** ・ [Zenodo v1.0.0 · DOI 10.5281/zenodo.25256920](https://doi.org/10.5281/zenodo.25256920) ・ [全バージョン共通の DOI](https://doi.org/10.5281/zenodo.25256919) ・ [引用情報](CITATION.cff)

[**最終定理**](lean/HanoiAllExact.lean) ・ [証明の読み方](docs/all-peg-lean.md) ・ [検証用ソース ZIP](output/review/frame_stewart_all_lean.zip) ・ [定理の型と公理](checks/CheckAllExact.lean) ・ [カーネルでの再検査](checks/ReplayAllKernel.lean)

[原稿と検算一式](output/review/frame_stewart_all_proofs.zip) ・ [原稿の検討と Lean での変更点](docs/all-peg-witness-review.md) ・ [中間補題の検査](checks/CheckAllPegWitness.lean) ・ [検証用 ZIP の作成](checks/pack-all-lean.py)

## 杭数を固定した以前の証明

**6本杭の Lean 証明** ・ [全枚数の定理](lean/HanoiSixExact.lean) ・ [証明と検証手順](docs/replay-switch.md) ・ [先行する原稿](docs/six-replay-five.md) ・ [原稿の検証用資料](output/review/START-HERE.md)

**以前の7本杭の証明案** ・ [主稿と別紙](docs/seven/README.md) ・ [検証範囲と共有円盤の等号例](docs/seven-proof-review.md) ・ [条件付きの Lean 証明](checks/CheckSevenManuscript.lean) ・ [検算一式付きの原本 ZIP](output/review/frame_stewart_seven_proofs.zip)

[**5本杭の証明**](lean/HanoiReplayFiveExact.lean)では、異なる2本の杭の間で塔全体を移す最少手数が、**すべての枚数**で $H_5(n)=F_5(n)$ となることを Lean で証明した。始形と終形を自由に選んで全円盤を少なくとも1回動かす最少手数についても、$n\ge4$ で $4\Gamma_5(n)=F_5(n)+9$ を証明した。

| `Hanoi.Replay` の定理 | 内容 |
| --- | --- |
| `five_exact` | 任意の異なる2杭について、ちょうど $F_5(n)$ 手の合法な塔移送が存在し、どの合法な塔移送もそれ以上かかる。 |
| `five_essential_exact` | 全円盤を動かす任意の手順の下界と、等号を達成する手順の存在を示す。 |
| `five_distance` | プロジェクトの一般の記法で `Propagation.distance 2 n = frameFive n` が成り立つ。添字は杭数から3を引いた値。 |

### 以前の5本杭の証明の検証

新しく取得したリポジトリのルートで [Lean 4.19.0](lean-toolchain) を使って実行する。

~~~sh
lake build HanoiReplayFiveExact
lake env lean checks/CheckFivePeg.lean
lake env lean --run checks/ReplayFiveKernel.lean
~~~

[定理の確認](checks/CheckFivePeg.lean)では合法手の定義と定理の型を表示し、分割費用が通常の最小化漸化式を満たすことも証明する。両主定理が使う公理は `propext`、`Classical.choice`、`Quot.sound` のみ。[カーネルでの再検査](checks/ReplayFiveKernel.lean)は `Init` と `Std` を読み込んだ新しい環境で行う。有限探索・数値上界・外部の数学的仮定はいずれも不要。

[**全枚数証明の図解PDF（24ページ）**](output/pdf/five-peg-proof-guide-ja.pdf)・[伝播を使う別の解説（28ページ）](output/pdf/five-peg-final-proof-ja.pdf)・[**証明の読み方**](docs/five-exact.md)・[数学的な議論](docs/grosu-replay.md)・[4本杭の結果](lean/HanoiReplayFourExact.lean)

経路を左右に切り、使った杭の組を順番どおりに選んで再生する。下界の傾きに関する帰納法を使うと、再生する枚数に制限を課さずに済む。原稿では枚数にも制限を課す強い形を別途扱う。定理の定式化と原稿について第三者の確認を歓迎する。

**連続退避の系。** [`five_successive`](lean/HanoiReplaySuccessive.lean) は大きい円盤を4枚加えて、すべての $L\ge0$ で $4R_5(L)\ge F_5(L+4)-7$ を示す。検証には `lake build HanoiReplaySuccessive` を使う。

**同じ枚数で完結する別証明。** [24ページの図解](output/pdf/five-peg-proof-guide-ja.pdf)と[対応する Lean 証明](checks/CheckFiveDirect.lean)では、全円盤移動の下界と[任意の杭数での比較](lean/HanoiTowerClip.lean)を組み合わせる。$n\ge4$ で次の両端が一致する。

$$
F_5(n)+9\le 4\Gamma_5(n)\le H_5(n)+9\le F_5(n)+9.
$$

例えば $\Gamma_5(27)\ge58$ から $H_5(27)\ge223$ が出る。この経路は `lake build HanoiTowerClip` と `lake env lean checks/CheckFiveDirect.lean` で検証できる。5本杭で[指定した2本に退避する最少手数](docs/five-exact.md)も全枚数で証明した。

## 6本杭以降の以前の結果

以下の枚数制限や計算機による検査は以前の証明方法に関するもの。冒頭の一般定理はこれらの杭数でも全枚数を扱う。

[6本杭の Lean 証明](lean/HanoiFreeConclusion.lean)は全枚数を扱う。[経路の分解、コピー操作、正の添字の全段の再生不等式](docs/replay-switch.md)には標準公理だけを使う。起点の下界には[5本杭21枚の証明書](docs/free-slots.md)を `native_decide` で検査した結果を使う。[カーネルによる再検査](checks/ReplaySixKernel.lean)の対象は、正の全段の再生不等式と、任意の証明書の検査成功から両結論を導く証明である。独立の査読はまだ受けていない。

~~~sh
lake build HanoiSixExact
lake env lean checks/CheckSixPeg.lean
lake env lean checks/CheckReplaySwitchComplete.lean
lake env lean --run checks/ReplaySixKernel.lean
~~~

| 問題 | 到達点 | 検証の範囲 |
| --- | --- | --- |
| 6本杭の塔移送 | 全ての $n\ge0$ で $H_6(n)=F_6(n)$。 | [`Replay.six_exact`](lean/HanoiSixExact.lean) が指定した2杭間の達成経路と全ての合法な塔移送の下界を与える。 |
| 6本杭の全円盤移動 | $n<5$ で $\Gamma_6(n)=n$、$n\ge5$ で $4\Gamma_6(n)=F_6(n)+11$。 | [`Replay.six_essential_exact`](lean/HanoiSixExact.lean) が始形・終形自由の下界と同じ手数の合法経路を与える。 |
| 7本杭の塔移送と全円盤移動 | 126枚まで | [2通りの探索と Lean での含意](docs/offset-six.md) |
| 7本杭の証明案 | 全枚数で $H_7=F_7$、$n\ge6$ で $4\Gamma_7=F_7+13$ | [検証メモ](docs/seven-proof-review.md)では、既存の有限検査と $Q_7(4)$ を仮定して252枚まで、さらに高い重みの再生不等式を仮定して全枚数への含意を Lean で確認した。再生不等式の証明は査読前。 |
| 任意の $p\ge5$ | $\binom{p+1}{3}+9$ 枚までの塔移送 | [原稿、有限検査、LRAT 証明書](docs/offset-nine.md) |

### 部分列再生と関連する結果

[**6本杭の正の添字の全段**](lean/HanoiReplaySwitchComplete.lean)は、[コピーを終える時刻を順にさかのぼる方法](docs/replay-switch.md)と大きな傾きでの一様な評価から従う。[先行する原稿](docs/six-replay-five.md)とは高い段階の証明が異なる。[任意の杭数での順位ごとの更新](docs/replay-profile.md)では、複数の観測を組み合わせる別の方法を示した。

[**6本杭の共有3枚**](docs/replay-triple.md)では、共有3枚で $l\ge5$ の再生不等式を扱う。有限検査は小物3枚の高々4手、431通りである。[第0段](docs/six-price-zero.md)と共有2枚以下の原稿を合わせると、再生不等式の反例には共有4枚以上が必要になる。この部分は Lean 未検証。

[**6本杭の共有2枚**](docs/replay-detour.md)では、左右の両方で動く円盤が2枚の場合に全段の再生不等式を示す証明原稿をまとめた。[Lean で証明した出発点](lean/HanoiReplayDetour.lean)は、任意の杭数で円盤が既に訪れた杭に戻るたびに $2n-\binom p2$ へ1手加えられるという下界である。

[**7本杭126枚までの最適性**](docs/offset-six.md)を計算機援用で示した。$\Gamma_7(n)\ge4n-133$ が全枚数で成り立ち、$H_7(126)=1{,}471,\ \Gamma_7(126)=371$ となる。5本杭11枚の有限命題を2通りの全探索で確認し、そこからの含意を [Lean](lean/HanoiClearPairs.lean) で証明した。

[**3回以内で動く円盤の枚数**](docs/middle-triple.md)が $\binom{p+1}3$ 枚を超えるには、異なる4本を $A\to B\to C\to D$ と動く円盤が必要である。その円盤の渡った各対をより大きな円盤も渡り、さらに $AC,AD,BC,BD$ の少なくとも1対を1回移動の円盤が渡らない。[Lean での必要枚数の証明](lean/HanoiShortSupport.lean)

[**6本杭で72枚までの塔移送**](docs/six-through-72.md)では、退避先を2本に制限した下界と小物の追跡により $H_6(71)=801,\ H_6(72)=833$ を得た。追加分は証明原稿と有限検査による。5本杭の指定2本への退避の最少手数 $\min_{a+b=m}(F_5(a)+F_4(b))$ は全枚数で Lean 検証済み。

[**6本杭の検算例**](checks/CheckReplaySwitchComplete.lean)には $H_6(3060)=18{,}808{,}833$、$\Gamma_6(3060)=4{,}702{,}211$ がある。[段階8の議論](docs/replay-switch.md#段階8)からは $H_6(495)=65{,}537$、$\Gamma_6(495)=16{,}387$ が従う。

[**6本杭70枚までの計算機援用証明**](docs/free-slots.md)では、5本杭21枚の除外を証明書と `native_decide` で検証した。$H_6(70)=769,\ \Gamma_6(70)=195$ を含む結論と、任意の杭数での $H_p(n)\ge4\Gamma_p(n)-2p+1$ を Lean で証明した。

| 問い | 現状 |
| --- | --- |
| 有限範囲の別の問題に帰着できるか | [前案 P](docs/grosu-subwords.md) で扱うのは**片側で動く円盤が212枚以下**の補助問題。P 自体は未証明。 |
| 杭数を増やしても使えるか | [一般の十分条件 $Q_p$](docs/general-peg-replay.md) を提案した。少ない杭数での評価を仮定すると、[共有円盤の投影](docs/replay-layers.md)で左右の両方で動く円盤が0枚か1枚の場合を扱える。補題 $V_3$ の無条件版には反例がある。 |
| 以前の6本杭の塔移送の上界は何枚か | [上界の証明原稿](docs/six-peg-cutoff.md)と[数値検算](checks/verify-six-peg-cutoff.py)により **186,229,582枚以下**。空き杭対の補題、全円盤移動の初期下界、仮定付きの総枚数への換算は Lean で検証済み。 |
| 6本杭で独立に確認したい点は何か | [定理の型](checks/CheckReplaySwitchComplete.lean)とパズルの規則が一致するか、[証明書の検査](docs/free-slots.md)が再現できるかを確認したい。[第0段の証明稿](docs/six-price-zero.md)での43通りの除外はこの経路には不要。 |

## 以前の最小反例の上界と有限探索

以下は全枚数の証明に至るまでに別の方法で得た結果である。検証状況は個々の証明方法について記す。

始形と終形が自由な $\Gamma_5$ に関する Grosu 予想の最小反例は、あれば **1,140枚以下**。[計算機を併用した証明稿](docs/grosu-gaps.md)でこの上界を示した。切断と最小円盤の戻し方は Lean で検証した。今回の全枚数定理はこの範囲も含む。

$(0,4),(0,3),(0,2),(0,1)$ を順に空ける距離 $R_5(L)$ の予想 $4R_5(L)\ge F_5(L+4)-7$ の最小反例は、あれば **1,326枚以下**。[証明稿](docs/gap-bounds.md)・[検算](checks/verify-gap-bounds.py)・[前稿の5,843枚](docs/r5-cutoff.md)

$p\ge5$ を固定し、$p-1$ 本での最適性を仮定すると、$p$ 本での最小反例の枚数に上限があることを原稿で示した。一般の $p$ に対する上限の数値化は未完。準備・追跡・固定杭を除く射影は Lean で検証した。[固定した杭数での有限還元（英語）](docs/en/general-peg-essential.md)

すべての杭数での予想を、杭数を $m+3$ として増やす一列の盤面での相対下界に還元した。反例が一つあれば、この列では十分大きなすべての盤面で FS より一定割合だけ短くできる。有限の盤面間での節約手数の伝播と、$\Gamma_5(42)\ge146$ ならば $H_5(27)=223$ という含意を Lean で検証した。極限への移行は原稿に記載した。現在は冒頭の一般定理からこの列でも等号が従う。42枚は[今回の証明](checks/CheckFivePeg.lean)で $\Gamma_5(42)=146$ と確定した。[一般の杭数への還元と27枚の例（英語）](docs/en/general-peg-propagation.md)

[**任意の杭数で境界から9枚先まで**](docs/offset-nine.md)　$J=\binom{p+1}3$ と置くと、$p\ge4$ で $\Gamma_p(J+t)\ge2J-\binom p2+3t+\min(t,9)$ が成り立つ。$p\ge5,\ 0\le t\le9$ では等号となり、塔の移送も $J+9$ 枚まで最適となる。例えば8本杭93枚は689手。[印のない対が一つのときの割り当て](docs/single-gap.md)と、5本以下の全探索、空き三つ組の列挙、計35件の不充足証明書を使う計算機援用の証明である。[8枚先までの証明](docs/offset-eight.md)・[7枚先までの証明](docs/offset-seven.md)・[6枚先までの証明](docs/offset-six.md)・[5枚先までの別証明](docs/offset-five.md)・[3枚先と欠けが互いに交わらない場合（英語）](docs/en/general-peg-short-trips.md)

任意の $p\ge3$ について、**$\binom{p+1}{3}$ 枚まで** FS の最適性を Lean で証明した。退避先を $q$ 本に指定したときの手数の下界を使う。また、全杭数を通じて枚数が最小の反例があるなら、その短い退避経路は次の条件を満たす。退避先の各杭 $C$ について、最後に $C$ にいない円盤だけで出発杭以外の全杭を同時に占める時刻がある。時刻は $C$ ごとに異なってよい。[退避の下界と最小反例の必要条件（英語）](docs/en/general-peg-evacuation.md)

以前の別証明では、任意の $p\ge3$ について FS 最適性の範囲を **$\binom{p+1}{3}+5$ 枚まで**広げた。たとえば6本杭40枚は289手、7本杭61枚は431手となる。$J=\binom{p+1}{3}$ とすると、すべての $e\ge0$ で $H_p(J+e)\ge F_p(J)+12e+4\min(e,5)$ を得た。帰納法の出発点に Bousch の4本杭の定理と本リポジトリの5本杭の結果を使う。複数の円盤が同じ杭を一時的に経由するとき、その杭を消した盤面で各円盤の2手を1手に置き換えられる条件を Lean で検証した。追跡経路の数え上げと最終的な帰納法は原稿での証明である。[5枚先の証明と任意の段での分割条件（英語）](docs/en/general-peg-fifth-disk.md)・[4枚先までの証明（英語）](docs/en/general-peg-outside-intervals.md)

| 対象 | 結果と検証範囲 |
| --- | --- |
| **35枚までの最適性** | 4本杭11枚の不充足証明書と前回の一般不等式から、**27枚で223手、35枚で351手** を得た。経路を論理式に変換する部分は原稿での証明。[証明と再現手順](docs/five-peg-through-35.md)・[証明書一式](checks/fs-through-35/) |
| 21〜26枚 | 研究ノートと有限探索で得た最少手数は順に **127、143、159、175、191、207**。26枚では、小さい25枚を103手で退避する構成と、102手以内を除く下界を組み合わせる。[計算研究ノート](docs/README.md)・[26枚の証明と再現手順](docs/five-peg-two-largest.md) |
| 最小反例の上限 **11,478,429,700枚** | **外部の数学的仮定なしで Lean 検証済み**。最短退避の印の個数と費用を経路から導出した。この上限まで全枚数の下界を確認すれば、任意の枚数に結論が及ぶ。[上限定理と有限範囲への還元](lean/HanoiReplayCutoff.lean)・[証明の要点](docs/five-peg-explicit-cutoff.md#interior-marks-lean) |
| **36枚と37枚の最適性** | 原稿で得た最少手数は **383手、415手**。整数部分と高々3枚の追跡モデルを検査した。経路の縮約の形式検証は残っている。[36枚の証明](docs/five-peg-36.md)・[一般の追跡補題と37枚の証明](docs/five-peg-37.md) |
| **38枚の最適性** | 原稿で **447手** を得た。高々5枚の追跡を有限検査し、最後に残る20枚の退避を杭の組から排除する。[証明と検算](docs/five-peg-38.md) |
| **39枚以降の下界** | 原稿と整数検算で **39枚は479手**、$n\ge39$ では $H_5(n)\ge24n-457$。[区切りの存在と手数下界の一般式](lean/HanoiSnapshots.lean)、5本杭で6時点の場合を Lean 検証。独立の査読と証明全体の形式化は未完。[証明と検算](docs/five-peg-snapshots.md) |
| **全枚数の再帰下界** | $H_5(n)\ge\max(24n-489,32n-889)$。4本杭3枚の移動の一部を取り出し、杭の外にいる円盤を追跡して得た。[証明と次の課題](docs/five-peg-slope24.md) |
| 当時の最小反例の候補 **40〜23,652枚** | 原稿と整数検算による範囲。上限の Lean 証明は未完。[39枚の証明](docs/five-peg-snapshots.md)・[上限の計算](docs/five-peg-certified-levels.md#combined-cutoff) |

今回の $\Gamma_5(n)\ge4n-50$ を、最小の底円盤が出発した後で大物の往復を消す議論と組み合わせると、従来の上限23,653枚をさらに1枚下げられる。[整数検算コード](checks/verify-five-peg-cutoff.cjs)

前回の一般不等式 $H_p(n)\ge4\Gamma_p(n)-2p+1$ は、今回の $\Gamma_5(27)=58$ をそのまま27枚の最適性に結び付ける。[一般不等式の原稿](checks/research-2026-12-12/five_peg_research_2026-12-12_ja.md)・[実験記録](checks/research-2026-12-12/)

全枚数の問題では、ある終着杭を一度でも訪れた円盤が全てその杭に終わる最短退避を見つければ十分である。別稿には、最大占有枚数を使う下界への188手の反例と、固定した6種類のブロック手順を全サイズで排除する議論もある。[全枚数の研究ノート](checks/global-routes/five_peg_global_routes_ja.md)・[実験の案内](checks/global-routes/five_peg_global_README.md)

ある杭で大円盤の移動を終えるために、どの手を先に行う必要があるかを調べた。別々の杭を使う手を後回しにすると、その間使わずに済む複数の杭に仮想円盤を分けて退避できる。このときの大円盤の手数の下界を任意の杭数で Lean 検証した。6本杭41枚でも一部の候補を排除できる。[一般の不等式と41枚の例（英語）](docs/en/general-peg-move-order.md)

## 以前の上界証明をレビューする方へ

[図解PDF「十分大きな最小反例をどう排除するか」](output/pdf/five-peg-large-cutoff-guide-ja.pdf) は、当初の上界11,478,429,700枚を導く議論を17ページで解説する。各節から当時の Lean ソースを参照できる。後の数値改善は[有限レベルの検算](docs/five-peg-certified-levels.md)にまとめた。

最小反例の候補となる退避経路について、小円盤の実際の手数に見合うまで塔から何枚取り除くかを $z$ とし、その打ち切り値を $Z$ とする。手数の不足が $40\cdot2^L$ を超える候補では $z\ge41$ となる。最小の底の円盤を選ぶと、その初出発後に必要な手数から $z\le\lfloor5L^2/12\rfloor+L+2<Z$ が従う。[飽和する場合の証明](docs/five-peg-explicit-cutoff.md#quadratic-essential)

**$41\le z<400$ では有限表から $j$ を選び、$400\le z<Z$ では $j=z+1$ と置く。** どちらでも、退避経路を印で区切った区間数 $B$ に対し、$(B+1)F_4(j)\le(j-z)2^{L-1}$ を証明した。[経路上の費用](lean/HanoiInteriorMarks.lean)

以前の上限定理では **Bousch の定理2.9** を外部から使った。現在は[部分列再生による別証明](lean/HanoiReplayFourExact.lean)で必要な4本杭の結果を直接導いている。定理2.9は次の内容である。終点で2本の杭が空く経路について、始点でその一方に積まれていた円盤の番号から手数の下界を与える。この定理を前提に、4本杭の塔移送下界、Grosu の4本杭の全円盤移動下界（全ての $y\ge3$）、上限に使う5本杭の下界を Lean で導いた。定理2.9自体の証明は、リポジトリでまだ形式化していない。[仮定の定義](lean/HanoiBousch.lean)・[Grosu の下界の証明](lean/HanoiGrosuFour.lean)・[解説](docs/five-peg-explicit-cutoff.md#bousch-distance-lean)

## 以前の計算の再現方法

[Grosu 予想の上界1,140枚](docs/grosu-gaps.md)の検算には、リポジトリのルートで次のコマンドを実行する。最初の2本は前稿の切断と重みの評価、最後の1本は[旧上界1,771枚](docs/grosu-levels.md)の検算を先に行ってから新しい上界を検査する。経路に関する議論と無限範囲の評価は証明稿に記載した。

~~~sh
python checks/verify-grosu-cut.py
python checks/verify-grosu-switch.py
python checks/verify-grosu-gaps.py
~~~

[連続空けの上界](docs/gap-bounds.md)は `python checks/verify-gap-bounds.py` で検算できる。このコマンドには[旧上界5,843枚](docs/r5-cutoff.md)の検算を含む。補助表で最後に下界が届かない $N=1330$ から、$L=N-4=1326$ を得る。

部分列再生の検査は Python 3.10 の標準ライブラリで実行した。アサーションを有効にし、リポジトリのルートで次を実行する。[各原稿と検査内容の対応](docs/README.md)も参照。

~~~sh
python checks/verify-grosu-subwords.py
python checks/verify-grosu-replay.py
python checks/verify-general-replay.py
python checks/verify-replay-layers.py
python checks/verify-virtual-obstruction.py
python checks/verify-two-shared.py
python -S checks/verify-replay-detour.py
python -S checks/verify-replay-triple.py
python -S checks/verify-replay-excursion.py
python -S checks/verify-replay-excursion-alt.py
~~~

35枚までの検証には Python 3 と指定版の drat-trim を使う。続く検算は Python 3 の標準ライブラリで動く。[検証範囲と手順](docs/five-peg-through-35.md)

~~~sh
python checks/verify-through-35.py --checker /path/to/drat-trim
python checks/verify-five-peg-36-37.py
python checks/verify-five-peg-slope24.py
python checks/verify-five-peg-38.py
python checks/verify-five-peg-39.py
python checks/verify-five-peg-snapshots.py
~~~

リポジトリのルートで実行する。Lean は [lean-toolchain](lean-toolchain) で 4.19.0 に固定している。JavaScript の検算には Node.js と標準ライブラリを使う。

```sh
lake build
node checks/verify26-witness.cjs
node checks/verify-five-peg-cutoff.cjs 52 52
```

`lake build` は [lakefile.toml](lakefile.toml) に登録された全 Lean ファイルを検証する。2番目のコマンドは103手の具体例を再生する。3番目は52段を検算し、50・51段を使った枚数上限も再計算する。52〜4095段の全検算には引数を省く。26枚の下界を追試する方法は、保存済みの親集合から始める手順と、親集合を生成し直す手順の両方を記載した。[26枚の再現手順](docs/five-peg-two-largest.md)

| ディレクトリ | 内容 |
| --- | --- |
| [docs/](docs/) | 日本語の研究ノート、証明稿、計算の再現手順。詳しい全体像は [計算研究ノート](docs/README.md) にある。 |
| [lean/](lean/) | 合法手・退避経路の定義、分割漸化式、4本杭・5本杭の全枚数証明、以前の上限定理。 |
| [checks/](checks/) | Lean の定理・公理の検査、整数検算、有限探索、4本杭の補助計算。原稿中の検算コマンドはこのディレクトリで実行する。 |
| [data/](data/) | 24〜26枚の最終探索に使う圧縮親集合と、4本杭の距離表。 |

証明の考案、実装、原稿の執筆には AI を使用した。計算と原稿は第三者による追試・査読を受けていない。[研究ノートと AI 使用についての記載](docs/README.md)
