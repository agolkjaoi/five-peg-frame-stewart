# Seven-peg Frame–Stewart proof candidate · 7本杭の証明案

[English review](../en/seven-proof-review.md) · [日本語の検証メモ](../seven-proof-review.md) · [主稿 / Manuscript](frame_stewart_seven_ja.md) · [Lean](../../checks/CheckSevenManuscript.lean) · [Original ZIP with programs / 原本と検算](../../output/review/frame_stewart_seven_proofs.zip)

**Status on 15 December 2026**

The manuscript proposes $H_7(n)=F_7(n)$ for all $n$ and $4\Gamma_7(n)=F_7(n)+13$ for $n\ge6$. The [previous result through 126 disks](../en/offset-six.md) uses two independent finite searches. The new Lean file verifies how the claimed replay inequalities imply the two formulas. Proving the inequalities for every legal path remains the key review task.

**2026年12月15日時点**

全枚数についての査読前の証明案です。[従来の126枚までの結果](../offset-six.md)に使った有限検査と $Q_7(4)$ を仮定すると、252枚までの塔移送の最適性が Lean で従います。全枚数には高い重みの再生不等式も使います。これらの不等式を任意の合法経路で示す議論は原稿にあります。

## Reading order · 読む順序

| Question · 確認する点 | Manuscript sections · 原稿 |
|---|---|
| What are the required bounds? · 何を示せばよいか | [Main text / 主稿](frame_stewart_seven_ja.md), §§1–3, 6 |
| Why keep a record of the shared disks? · 共有円盤の記録が必要な理由 | [Cut and replay / 切断と再生](chain10_ja.md), §§1–4, 7 · [Sharp example](../en/seven-proof-review.md) · [等号例](../seven-proof-review.md) |
| How does induction on interval chains work? · 区間列の帰納 | [Ordinary / 通常](frame_stewart_chain_ja.md) · [Marked / 印つき](chain2_ja.md) · [Single private peg / 私有1本](pair4_ja.md) · [Active](small4_ja.md) · [Stationary](static4_ja.md) |
| Which cases remain at width six? · 幅6の分岐 | [Cost at least two](dual9_ja.md) · [Four common pegs](anchor13_ja.md) · [Three common pegs](interval10_ja.md) · [Private waiting peg](interval11_ja.md) |
| Where is the finite search used? · 復元の有限探索 | [One-move saving / 1手の改善](dual10_ja.md) · [First departure order / 初出発順](anchor14_ja.md) · [Recovery / 復元](recover6_ja.md) |
| Which earlier arguments supply the higher weights? · 高い重みの出典 | [$v=8$](frame_stewart_bridge_ja.md) · [$v=16$](frame_stewart_merge_ja.md) · [$v=32,64,128$](frame_stewart_balance_ja.md) · [$v\ge256$](frame_stewart_marked_ja.md) |
| What might extend to more pegs? · 一般化 | [Main text / 主稿](frame_stewart_seven_ja.md), §7 · [Repeated cuts / 切断の反復](chain10_ja.md), §7 |

## Reproduction · 再現方法

The pages in this folder are reading copies of the top-level Japanese notes. Navigation and links between notes have been added. The [original ZIP](../../output/review/frame_stewart_seven_proofs.zip) contains the unmodified notes, earlier drafts, source programs and expected outputs. Extract it before following the [instructions](README_ja.md). For the Lean checks use the repository root and the [English review](../en/seven-proof-review.md).

このフォルダには ZIP 直下の原稿に相互リンクを加えた閲覧版を収録しています。過去の各稿の未解決範囲は執筆時点の記録です。有限検査は [ZIP](../../output/review/frame_stewart_seven_proofs.zip) の展開先で[同梱の手順](README_ja.md)に従い、Lean の検証はリポジトリ直下で[検証メモ](../seven-proof-review.md)に従ってください。

[SHA-256 for the 66 reference outputs · 同梱の比較用出力66件のハッシュ](../../output/review/seven-checks.sha256)
