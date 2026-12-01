module

public import LinearVolumeBound.KnotPremises
public import LinearVolumeBound.CuspGeometry

/-!
# 第三批：第 9 节第二、三步的顶层、深部、网覆盖与 Delaunay 桥接

原稿第 704 行（顶层极限球间距）、第 706 行（顶层网点个数的指数）、第 714 行（网的覆盖）、第 716、718 行（Delaunay 胞与支撑球）、
第 782 行（深部不交）转写成定理。提升与图卡之间的桥接给定在 `ConstructionFacts`（`chart_isometry`、`chart_height`、`region_mem` 等），
高度函数的几何在 `GeomStandard`（`horo_lip`、`other_top_height`）。陈述照 `KnotPremises.lean` 里的给定与定义；证明体留 `sorry`，由后续填。
-/

@[expose] public section

namespace LinearVolumeBound

open Real

namespace KnotData

variable (D : KnotData)

/-- 原稿第 704 行「普适覆盖中不同顶层极限球间距至少为 $s$」：不同顶层极限球的提升之间距离至少为 $s$。
用到的给定：`GeomStandard.other_top_height`（以腰长 $We^{s/2}$ 的嵌入为前件）、`GeomStandard.horo_lip`、`ConstructionFacts.horo_pos`。 -/
theorem top_separated (std : GeomStandard D) (con : ConstructionFacts D) (hP : D.hypM D.drillCount)
    (hembed : D.cuspEmbeds (D.waist * Real.exp (sepS / 2))) : D.TopSep := by
  sorry

/-- 原稿第 714 行「对深度超过 $z_+$ 的尖点区域……」之前的一句「网点高度不超过 $1$」（第 720 行「在高度不超过 $1$ 的网点处」所用）：
每个网点提升在每个尖点的高度都不超过 $1$。用到的给定：`nontop_height`、`top_on_sphere`、`GeomStandard.other_top_height`。 -/
theorem net_height_le_one (std : GeomStandard D) (con : ConstructionFacts D) (hP : D.hypM D.drillCount)
    (hembed : D.cuspEmbeds (D.waist * Real.exp (sepS / 2))) :
    ∀ (c : D.Cusp), ∀ x ∈ D.NetLift, D.horoHeight c x ≤ 1 := by
  sorry

/-- 原稿第 714 行「在 $z_-,z_+$ 处……整个高度带 $[z_-,z_+]$ 被顶层开 $s$-球覆盖，而紧部覆盖由网的极大性保证」：
网覆盖除深部以外的全部空间。用到的给定：`region_decomp`、`compact_maximal`、`region_mem`、`chart_height`、`top_lattice_lift`、
`chart_isometry`，以及 `BandCovered`（由 `band_covered` 证出）。 -/
theorem net_covers (con : ConstructionFacts D) (hband : D.BandCovered) : D.NetCovers := by
  sorry

/-- 原稿第 716 行「每个紧三维胞均有半径不超过 $s$ 的空外接球……非紧胞……（取球心在平坦空圆心正上方高度 $z_+$ 处，结合前文覆盖估计
即得半径小于 $s$ 且底端在 $z_-$ 以上的空球）」。紧胞：`delaunay_center_not_deep`（作者断言）、`NetCovers`、`DelaunayExists`。
非紧胞：`noncompact_cell`（构造）给出球心与半径，`noncompact_ball` 给出半径小于 $s$、晶格内最近、底端高于 $z_-$；空性由
`horo_lip`、`region_mem`、`chart_isometry`、`nontop_height`、`top_on_sphere`、`top_lattice_lift` 与 `other_top_height` 推出。 -/
theorem delaunay_small (std : GeomStandard D) (con : ConstructionFacts D) (asr : AuthorAssertions D)
    (hP : D.hypM D.drillCount) (hembed : D.cuspEmbeds (D.waist * Real.exp (sepS / 2)))
    (hnet : D.NetCovers) (hdel : D.DelaunayExists)
    (hcov : ∀ c : D.Cusp, D.planarCovSq c < 2 * zPlus * Real.cosh sepS - zPlus ^ 2 - 1) :
    D.DelaunaySmall := by
  sorry

/-- 原稿第 718 行「由此得到兼含有限顶点与理想顶点的混合剖分，其中每条有限边的两端点均共处于某颗半径至多为 $s$ 的空支撑球上」。
用到的给定：`nbr_in_cell`（取锥只在同一胞的顶点之间连边）、`DelaunayExists`、`DelaunaySmall`；非紧胞的顶点在球面上由
`noncompact_cell`、`region_mem`、`chart_height`、`chart_isometry` 推出。 -/
theorem support_balls (con : ConstructionFacts D) (hlo : D.leftOrd) (hdel : D.DelaunayExists)
    (hsmall : D.DelaunaySmall) : D.SupportBalls := by
  sorry

/-- 原稿第 782 行「各尖点高度大于 $z_+$ 的深部与所有核心球均内部不交（顶层球顶至多 $e^L<z_+$，非顶层网点高度至多 $z_-$，
其 $L$-球亦不及 $z_+$）」。用到的给定：`core_in_ball`、`deep_proj`、`proj_eq_iff`、`horo_lip`、`nontop_height`、`top_on_sphere`、
`other_top_height`。 -/
theorem deep_disjoint (std : GeomStandard D) (con : ConstructionFacts D) (hP : D.hypM D.drillCount)
    (hembed : D.cuspEmbeds (D.waist * Real.exp (sepS / 2)))
    (hz1 : Real.exp lenL < zPlus) (hz2 : zMinus * Real.exp lenL < zPlus) : D.DeepDisjoint := by
  sorry

/-- 原稿第 706 行「每个尖点商截面含 $3n$ 个网点」的计数：超晶格对尖点平移格的指数是 $3n$。$(W,0)=3(p,0)$，
$(\tau,H)=n\cdot((\tau+ip)/n,H/n)-i(p,0)$，基变换矩阵的行列式为 $3n$（`AddSubgroup.relIndex_eq_natAbs_det`）。 -/
theorem top_index (c : D.Cusp) (hW : 0 < D.waist) (hH : 0 < D.latH c) (hn : 1 ≤ (⌊D.latH c / latA⌋).toNat) :
    (D.cuspLat c).relIndex (D.superLat c) = 3 * (⌊D.latH c / latA⌋).toNat := by
  sorry

end KnotData

end LinearVolumeBound
