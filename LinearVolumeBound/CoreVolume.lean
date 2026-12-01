module

public import LinearVolumeBound.Step4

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
用到的给定：`core_polar`、`solid_angle_bound`（取 $T=\{gv,g^{-1}v\}$，$v$ 本身除外）、`solid_angle_integrable`，
`ShortCyclic`、`NetSeparated`（近邻只有 $g^{\pm1}v$）、`trans_disp` 与 `Systole`（$d(v,g^{\pm1}v)\ge L$）。 -/
theorem core_ge_integral (std : GeomStandard D) (hP : D.hypM D.drillCount) (hsep : D.NetSeparated)
    (hsys : D.Systole) (hcyc : D.ShortCyclic) (v : D.NetPt) :
    (∫ x in (0 : ℝ)..lenL, 4 * π * Real.sinh x ^ 2) -
        2 * ∫ x in lenL / 2..lenL, 2 * π * (1 - Real.tanh (lenL / 2) / Real.tanh x) * Real.sinh x ^ 2 ≤
      D.coreVol v := by
  sorry

/-- 原稿第 726 行「对顶层网点，改变该极限球的覆盖变换位移亦至少为 $s$，故其半径 $L$ 的整球 $B(v,L)$ 完整落于 $D_v$ 内」。
用到的给定：`top_on_sphere`、`NetSeparated`（别的网点）、`TopSep`（改变极限球的元素）、`stab_parabolic` 与 `parabolic_disp_ge`
（保持极限球的元素，原文没写的另一半）、`solid_angle_bound`（$T=\varnothing$）、`solid_angle_le`、`core_polar`。 -/
theorem top_core_full (std : GeomStandard D) (con : ConstructionFacts D) (hP : D.hypM D.drillCount)
    (hembed : D.cuspEmbeds (D.waist * Real.exp (sepS / 2))) (hw : latA ≤ D.waist) (hsep : D.NetSeparated)
    (htop : D.TopSep) (v : D.NetPt) (hv : (D.topCusp v).isSome) :
    D.coreVol v = ∫ x in (0 : ℝ)..lenL, 4 * π * Real.sinh x ^ 2 := by
  sorry

/-- 原稿第 784 行「不同 Dirichlet 胞与各深尖点两两内部不交」：核心体积与深尖点体积之和不超过 $P$ 的体积。
用到的给定：`core_measure`、`deep_measure`、`vol_measure`、`core_meas`、`deep_meas`、`core_ae_disjoint`、`deep_ae_disjoint`，
以及 `DeepDisjoint`（`measure_biUnion_finset₀`）。$\mathrm{vol}\,P\ge0$ 由调用处给出（Adams）。 -/
theorem volume_disjoint (con : ConstructionFacts D) (hdd : D.DeepDisjoint) (hvol : 0 ≤ D.vol D.drillCount) :
    ∑ v, D.coreVol v + ∑ c, D.deepVol c ≤ D.vol D.drillCount := by
  sorry

end KnotData

end LinearVolumeBound
