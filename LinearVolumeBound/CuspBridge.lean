module

public import LinearVolumeBound.KnotPremises

/-!
# 第三批：第 9 节第二至五步的顶层、深部与网覆盖桥接

原稿第 704 行（顶层极限球间距）、第 714 行（网的覆盖与 Delaunay 胞）、第 782 行（深部不交）转写成定理。
这里的论证依赖图卡与提升之间的桥接给定 `ConstructionFacts.chart_isometry`。
陈述照 `KnotPremises.lean` 里的给定与定义；证明体留 `sorry`，由后续填。
-/

@[expose] public section

namespace LinearVolumeBound

open Real

namespace KnotData

variable (D : KnotData)

/-- 原稿第 704 行「普适覆盖中不同顶层极限球间距至少为 $s$」：不同顶层极限球的提升之间距离至少为 $s$。
用到的给定：`ConstructionFacts.other_top_height`（构造，由嵌入加内缩推出）与 `GeomStandard`、`chart_isometry`。 -/
theorem top_separated (con : ConstructionFacts D)
    (hembed : D.cuspEmbeds (D.waist * Real.exp (sepS / 2))) : D.TopSep := by
  sorry

/-- 原稿第 714 行「而紧部覆盖由网的极大性保证。对深度超过 $z_+$ 的尖点区域，最近网点必属本顶层」：
网覆盖除深部以外的全部空间。用到的给定：`BandCovered` 的覆盖（由 `band_covered` 证出），以及 `chart_isometry`、
`nontop_height`。 -/
theorem net_covers (con : ConstructionFacts D) (hband : D.BandCovered) : D.NetCovers := by
  sorry

/-- 原稿第 716 行「每个紧三维胞均有半径不超过 $s$ 的空外接球……非紧胞……」：Delaunay 胞的空外接球半径界。
用到的给定：`DelaunayExists`、`NetCovers`、`delaunay_center_not_deep`（作者断言）与 `planarCovSq` 的界。 -/
theorem delaunay_small (asr : AuthorAssertions D) (hnet : D.NetCovers) (hdel : D.DelaunayExists)
    (hcov : ∀ c : D.Cusp, D.planarCovSq c < 2 * zPlus * Real.cosh sepS - zPlus ^ 2 - 1) :
    D.DelaunaySmall := by
  sorry

/-- 原稿第 782 行「各尖点高度大于 $z_+$ 的深部与所有核心球均内部不交（顶层球顶至多 $e^L<z_+$，非顶层网点高度至多 $z_-$，
其 $L$-球亦不及 $z_+$）」。用到的给定：`nontop_height`、`core_in_ball`、`deep_proj`、`proj_eq_iff`，以及 `height_lt_of_uhsDist_lt`。 -/
theorem deep_disjoint (con : ConstructionFacts D) (std : GeomStandard D)
    (hz1 : Real.exp lenL < zPlus) (hz2 : zMinus * Real.exp lenL < zPlus) : D.DeepDisjoint := by
  sorry

end KnotData

end LinearVolumeBound
