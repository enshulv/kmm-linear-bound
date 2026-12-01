module

public import LinearVolumeBound.KnotPremises
public import LinearVolumeBound.UpperHalfSpace

@[expose] public section

namespace LinearVolumeBound

variable (D : KnotData)

/-- 标准积分：$\int_{z_+}^\infty z^{-3}\,dz=\frac1{2z_+^2}$（原稿第 782 行的积分）。 -/
theorem integral_Ioi_zPlus : ∫ z in Set.Ioi zPlus, z ^ (-3 : ℝ) = 1 / (2 * zPlus ^ 2) := by
  sorry

/-- 原稿第 782 行：「因平坦晶格面积至少为 $\sqrt3W^2/2$，高度 $z_+$ 以上的深尖点体积至少为 $Q=\sqrt3W^2/(4z_+^2)$」。 -/
theorem deep_cusp_vol (std : GeomStandard D) (c : D.Cusp) :
    Real.sqrt 3 * D.waist ^ 2 / (4 * zPlus ^ 2) ≤ D.deepVol c := by
  sorry

/-- 原稿第 714 行「点 $(w,z')$ 到顶层点 $(w_0,1)$ 距离不超过 $s$ 等价于 $|w-w_0|^2\le2z'\cosh s-z'^2-1$……知整个高度带 $[z_-,z_+]$ 被顶层开 $s$-球覆盖」。 -/
theorem band_covered (std : GeomStandard D)
    (hcov : ∀ c : D.Cusp, ∀ z : ℝ, zMinus ≤ z → z ≤ zPlus →
      D.planarCovSq c < 2 * z * Real.cosh sepS - z ^ 2 - 1) : D.BandCovered := by
  sorry

/-- 原稿第 704 行括号：「由 [8, 定理 1.5] 可用 Margulis 数 $\log3$ 将同时嵌入的腰长提至 $2/\sqrt3$」。 -/
theorem margulis_embedding (std : GeomStandard D)
    (hM : MargulisSub D (⊤ : Subgroup D.ΓP) (Real.log 3)) : D.cuspEmbeds (2 / Real.sqrt 3) := by
  sorry

/-- 原稿第 716 行括号：「取球心在平坦空圆心正上方高度 $z_+$ 处，结合前文覆盖估计即得半径小于 $s$ 且底端在 $z_-$ 以上的空球」。 -/
theorem noncompact_ball (std : GeomStandard D) (c : D.Cusp)
    (hcov : D.planarCovSq c < 2 * zPlus * Real.cosh sepS - zPlus ^ 2 - 1)
    (wc w₀ : ℝ × ℝ) (hw₀ : w₀ ∈ D.topLattice c)
    (hempty : ∀ w ∈ D.topLattice c,
      (w₀.1 - wc.1) ^ 2 + (w₀.2 - wc.2) ^ 2 ≤ (w.1 - wc.1) ^ 2 + (w.2 - wc.2) ^ 2) :
    uhsDist (wc, zPlus) (w₀, 1) < sepS ∧
    (∀ w ∈ D.topLattice c, uhsDist (wc, zPlus) (w₀, 1) ≤ uhsDist (wc, zPlus) (w, 1)) ∧
    (∀ q : (ℝ × ℝ) × ℝ, 0 < q.2 → uhsDist (wc, zPlus) q < uhsDist (wc, zPlus) (w₀, 1) → zMinus < q.2) := by
  sorry

/-- 换位子 $A_lB_mA_l^{-1}B_m^{-1}$ 的迹减 $2$ 等于 $l^2m^2$（直接展开 $2\times2$ 矩阵乘积）。 -/
theorem jorgComm_trace (l m : ℝ) : (jorgComm l m).trace - 2 = l ^ 2 * m ^ 2 := by
  sorry

/-- 原稿第 704 行「由 Jørgensen 不等式 [12]，腰长为 $1$ 的尖点邻域总可同时嵌入」。
证明：若未嵌入，由 `jorgensen_pair` 得 $|lm|<1$ 的离散非初等抛物对，`jorgensen_ineq` 给出 $|l^2m^2|\ge1$，矛盾。 -/
theorem jorgensen_embedding (lit : GeomLiterature D) : D.cuspEmbeds 1 := by
  sorry

end LinearVolumeBound
