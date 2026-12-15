# 7本杭の証明案をどこまで確認できたか

[主稿と別紙](seven/README.md) ・ [66件の SHA-256](../output/review/seven-checks.sha256)

[English](en/seven-proof-review.md) ・ [Lean の検証ファイル](../checks/CheckSevenManuscript.lean) ・ [既存の126枚までの結果](offset-six.md)

2026年12月15日。対象は [`frame_stewart_seven_proofs.zip`](../output/review/frame_stewart_seven_proofs.zip) の主稿 [`frame_stewart_seven_ja.md`](seven/frame_stewart_seven_ja.md) と参照先。基準コミットは `42f5548eb859c59157ea4616e24a90e2f2e935ce`。ZIP の SHA-256 は `26b2db051e17317b33765c2c8f89d42042a63665222b7f3f51613e31fe76cad5`。

**判定**　7本の全枚数を対象とする証明案である。主稿第6節の結論への接続は条件付きで Lean を通った。第3〜5節と高い重みの各稿が供給する二腕の再生不等式は、依然として仮定に残っている。以下の検算結果だけでは全経路に対する証明を確定できない。

## 結論までの距離

同じ盤面から出てそれぞれ異なる杭を避ける二手順を $L,R$、少なくとも一方で動く円盤を $m$ 枚とする。$J_v$ は手順の無向杭対の部分列を合法に再生したときの、重み $v$ での最大利得。再生の枚数に元の活動枚数による制限は置かない。最初の新しい入力は

$$
Q_7(4)\qquad 8m-|L|-|R|-J_4(L)-J_4(R)\le370.
$$

[既存の定義](../lean/HanoiReplaySupport.lean) では `PairPrice 7 4 370` に当たる。両側で静止する円盤は消してよい。Lean は最大値を取る代わりに、不等式を満たす二つの再生の存在を要求する。

| 仮定 | Lean で確認した帰結 |
|---|---|
| なし | $n<6$ で $\Gamma_7(n)=n$ |
| 既存の `FiveTest` | 全枚数で $\Gamma_7(n)\ge4n-133$ |
| 上に $Q_7(4)$ を追加 | 全枚数で $\Gamma_7(n)\ge8n-637$、252枚以下で塔移送は FS 最適 |
| さらに `Higher` を追加 | 全枚数で $H_7=F_7$、$n\ge6$ で $4\Gamma_7=F_7+13$ |

二腕への切断で1手だけ重複し得るので $637=2\cdot133+370+1$。特に $0\le e\le126$ で

$$
\Gamma_7(126+e)=371+8e,\qquad H_7(126+e)=1471+32e.
$$

この区間の検証に高い重みは不要である。`Higher` は順に $v=8,16,32,64,128$ で右辺 $1378,K_6(32)+5,15298,46978,138498$ と、$v\ge256$ の全二冪についての再生不等式を要求する。全枚数の帰結にはこれらが必要になる。

## 共有円盤の処理

[`chain10_ja.md`](seven/chain10_ja.md) 第2、4節では、消した共有円盤 $G$ を元の本体 $\widehat T$ にだけ残す。$g=|G|$、$\ell_G$ は本体における $G$ の手数。準備中の手は含めない。補正した控除は

$$
J^*=J_v(\widehat T)-vg+\ell_G .
$$

消去後の本体 $T$ について $J^*\ge J_v(T)$ を仮定する必要はない。必要なのは後半の上位 $Y_R$ の再生だけである。

1. **再挿入**　記録した後半に $G$ と実際の下位 $r$ 枚が全員現れ、全員が上位より小さいとする。上位の再生にこれらの実手を戻すと、追加手数は $\ell_G+L_R$ 以下。従って $J^*\ge vr-L_R+J_v(Y_R)$。`recorded_replay` はこの構成を任意の杭数と重みについて証明する。
2. **収支**　切った側の私有始発を $k$ 枚、下位の前後の手数を $L_0,L_1$ とする。元の手数から少なくとも $L_0+L_1+\ell_G-1$ 手が消え、切った側で $v(k+g)-L_1$ 以上を上位再生に上乗せできれば、控除後の利得の増分は $vk-L_0+1$ 以下。`cut_account` はこの代数を証明する。重複が0手の場合も含む。
3. **残る構成**　実際にこの切断を選べること、反対側の準備を伸ばした後も記録の順序条件を保てること、短い列の上限を示すことは別途必要である。今回の最初の切断では、原稿の塔の初出発下界を適用すると $4k-L_0+1\le36$。短い列が $280+140-86=334$ 以下なら $Q_7(4)$ が従う。

## 補足結果　記録を捨てると最大で何手ずれるか

**任意の整数 $v\ge1$ と $g\ge1$ に対し、$2g+2$ 本以上の杭で次の上限に達する。**

$$
J_v(T)-J^*\le vg-\ell_G\le (v-1)g.
$$

上限は $T$ が $\widehat T$ の部分列で、共有円盤が記録中に各1回以上動くことから直ちに従う。以下はこの検証で得た等号例である。

私有杭を $z,z'$、共通杭を $x_i,y_i$ とする。$1\le i\le g$ とし、円盤の大小順は $Z_1<G_1<Z_2<G_2<\cdots<Z_g<G_g$。初め $Z_i$ は全て $z$、$G_i$ は各 $y_i$ に置く。

* 一方の腕では $i$ の降順で各 $G_i$ を $y_i$ から $z'$ へ1回ずつ動かす。
* 記録側では $i$ の昇順で $Z_i$ を $z$ から $x_i$ に動かす。次に $i$ の降順で、各組について $G_i:y_i\to z$、$Z_i:x_i\to y_i$、$Z_i:y_i\to z$ と動かす。$z$ には大きい順に着くので合法である。私有杭からの最後の初出発は第 $g$ 手、最初の最終移動は第 $g+1$ 手になる。

記録の先頭 $g$ 手に続く各3手は、第1手と第3手の無向対が同じである。3手を全て選んで別々の3枚を動かすことはできない。第1手の円盤はその対の一端に残り、第3手の円盤は最初から同じ対の一端にいた。小さい方がもう一方の移動を妨げる。従って部分列の再生も各組で高々2枚、全体で高々 $3g$ 枚が活動し、利得は $3g(v-1)$ 以下。

一方、$G_i$ を消した列は $3g$ 手全てを別の円盤で再生できる。各群内は添字順に大きく、群の大小は $B<A<C$ とする。$A_i$ は $z$、$B_i,C_i$ は $y_i$ から始める。最初に昇順で $A_i:z\to x_i$、次に降順で $B_i:y_i\to x_i$ と $C_i:y_i\to z$ を組ごとに行う。よって

$$
J_v(T)=J_v(\widehat T)=3g(v-1),\qquad J^*=2g(v-1).
$$

7本の $v=4,g=2$ なら再生値18に対して控除は12。原稿が避けている仮定 $J^*\ge J_v(T)$ が6手分破れる。これは原稿の再挿入不等式と両立する。

Lean の `Example.path`、`Example.both_maxima` は $g=1$ の記録側を使用杭3本に絞り、合法性と任意の $v\ge1$ での両方の最大値を証明した。一般の $g$ の証明は上記の通り。[構成の検算](../checks/verify-replay-record.py) では $g=1,\ldots,64$ で両腕と射影と再生を実行した。

## 原稿で特に確認したい箇所

* **矢印が未定のときの規約**　主稿第4節に「片側専属がなければ一律に右向き」と明記するとよい。[`frame_stewart_chain_ja.md`](seven/frame_stewart_chain_ja.md) 第3.2節と、そこを参照する [`chain2_ja.md`](seven/chain2_ja.md) が既にこの規約を与える。旧稿 [`frame_stewart_marked_ja.md`](seven/frame_stewart_marked_ja.md) 第4節の「任意」を各境界で独立に使うと、両隣に専属がなくても内側の区間が出元になれる。すると [`pair4_ja.md`](seven/pair4_ja.md) 第2節の「少なくとも片方の $f_i$ は有限」が規約だけからは出ない。右向きに統一すればその区間には左から矢印が入る。
* **共有が高々1枚の分岐**　[`common_towers_ja.md`](seven/common_towers_ja.md) 第1節の導入は幅が等しく私有杭が各1本の場合。主稿第5.1節の幅6と4への適用では、共通3本だけで準備し、補助塔を各専属の直下かつ記録中の小円盤より大きく置くことが要点になる。両腕には各々の印を付けた1区間の評価を適用する。これを明記すると $24+7=31$ の利用範囲が分かりやすい。
* **有限探索の入口**　[`interval11_ja.md`](seven/interval11_ja.md) 第2節の $129+140-8m'\le215$ は $m'\ge7$ で成立する。残る6枚は切れ目の両側で動く特定の上位群の上限。元の円盤数に上限を課していない。[`dual10_ja.md`](seven/dual10_ja.md) 第2節の1手の改善と第4節の探索の両方が必要である。

## 再現方法

リポジトリのルートで次を実行する。

~~~sh
lake build HanoiClearPairs HanoiReplayTailSupport
lake env lean checks/CheckSevenManuscript.lean
python checks/verify-replay-record.py
~~~

Lean 4.19.0 で実行。表示した定理の依存公理は `propext`、`Classical.choice`、`Quot.sound` の範囲内である。`FiveTest`、`PairPrice`、`Higher` は定理の引数なので、この公理一覧には現れない。

ZIP の展開先での標準の検算は次の4本。

~~~sh
bash check_seven.sh
bash check_bridge.sh
bash check_merge.sh
bash check_balance.sh
~~~

今回の環境では各スクリプト相当の処理を個別に実行し、重複を除く50件が改行の正規化後に同梱出力と一致した。Python 3.10.10、NumPy 2.2.6、MSVC 2022 の C++17 を使用。C++ は補助ヘッダで `<cstdint>` と `__builtin_popcount` の `__popcnt` への読み替えを追加し、検査用の assert を有効にした。`dual10` では $j=u=6$ の終状態122,478件中24件で補正前の差が4を超え、最大値は補正で5から4になった。`seven4.py` の793枚までの照合は FS 漸化式と支持線の算術に限られる。

旧稿の [`marked_README_ja.md`](seven/marked_README_ja.md)、[`signed_README_ja.md`](seven/signed_README_ja.md)、[`arm_README_ja.md`](seven/arm_README_ja.md) にある出力も照合した。以上を合わせ、ZIP 直下の `*_checks.txt` は **66件全て一致**。別途 `chain_cutoff.py`、`chain_verify.py`、`chain_schedule.py` も正常終了した。

既存の [探索 A](../checks/clear-pairs.c) と [探索 B](../checks/clear-pairs-alt.c) も再コンパイルした。5本で各円盤が2〜3回動き所定の杭対を空けられる11枚の例を、各々1,910,640、2,127,728状態の展開で除外した。これが `FiveTest` の計算機援用部分で、探索の網羅性は Lean の外にある。
