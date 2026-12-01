module

public import LinearVolumeBound.KnotPremises

/-!
# 第三批：第 9 节第四步的核心体积与体积可加性

原稿第 720 至 726 行（核心体积的下界与顶层网点的完整核心）、第 784 行（核心体积与深部体积之和不超过 $\mathrm{vol}\,P$）
转写成定理。陈述照 `KnotPremises.lean` 里的给定与定义；证明体留 `sorry`，由后续填。
-/

@[expose] public section

namespace LinearVolumeBound

open Real

namespace KnotData

variable (D : KnotData)

/-- 原稿第 720 行「因此 $D_v\cap B(v,L)$ 至多被两个距 $v$ 至少 $L/2$ 的垂直平分面各切去一个球缺。在距心 $x\ge L/2$ 的球面上，
单球缺所占立体角至多为 $2\pi(1-\tanh(L/2)/\tanh x)$」：核心体积不小于整球减两个这样的球缺。
用到的给定：`GeomStandard.core_polar`、`GeomStandard.solid_angle_bound`，以及 `ShortCyclic` 给出的近邻结构。 -/
theorem core_ge_integral (std : GeomStandard D) (hsep : D.NetSeparated) (hsys : D.Systole) (hcyc : D.ShortCyclic)
    (v : D.NetPt) :
    (∫ x in (0 : ℝ)..lenL, 4 * π * Real.sinh x ^ 2) -
        2 * ∫ x in lenL / 2..lenL, 2 * π * (1 - Real.tanh (lenL / 2) / Real.tanh x) * Real.sinh x ^ 2 ≤
      D.coreVol v := by
  sorry

/-- 原稿第 726 行「对顶层网点，改变该极限球的覆盖变换位移亦至少为 $s$，故其半径 $L$ 的整球 $B(v,L)$ 完整落于 $D_v$ 内」。
用到的给定：`TopSep`（由 `ConstructionFacts.other_top_height` 与 `top_separated` 推出），以及 `GeomStandard.core_polar`。 -/
theorem top_core_full (std : GeomStandard D) (htop : D.TopSep) (v : D.NetPt) (hv : (D.topCusp v).isSome) :
    D.coreVol v = ∫ x in (0 : ℝ)..lenL, 4 * π * Real.sinh x ^ 2 := by
  sorry

/-- 原稿第 784 行「不同 Dirichlet 胞与各深尖点两两内部不交」：核心体积与深尖点体积之和不超过 $P$ 的体积。
用到的给定：`ConstructionFacts` 的测度字段（`core_measure`、`deep_measure`、`vol_measure`、`core_ae_disjoint`），
以及 `DeepDisjoint`。 -/
theorem volume_disjoint (con : ConstructionFacts D) (hdd : D.DeepDisjoint) :
    ∑ v, D.coreVol v + ∑ c, D.deepVol c ≤ D.vol D.drillCount := by
  sorry

end KnotData

end LinearVolumeBound
