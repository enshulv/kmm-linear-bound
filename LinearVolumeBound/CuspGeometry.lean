module

public import LinearVolumeBound.KnotPremises
public import LinearVolumeBound.UpperHalfSpace

@[expose] public section

namespace LinearVolumeBound

variable (D : KnotData)

/-- 标准积分：$\int_{z_+}^\infty z^{-3}\,dz=\frac1{2z_+^2}$（原稿第 782 行的积分）。 -/
theorem integral_Ioi_zPlus : ∫ z in Set.Ioi zPlus, z ^ (-3 : ℝ) = 1 / (2 * zPlus ^ 2) := by
  sorry

/-- 原稿第 714 行公式的等价形式：$D$ 的高度带覆盖（`BandCovered`）等价于每个高度 $z\in[z_-,z_+]$ 处存在顶层晶格点 $w_0$，
使 $|w-w_0|^2<2z\cosh s-z^2-1$。由 `uhsDist_lt_iff_height_one` 一步得到。 -/
theorem bandCovered_iff : D.BandCovered ↔ ∀ (c : D.Cusp) (w : ℝ × ℝ) (z : ℝ), zMinus ≤ z → z ≤ zPlus →
    ∃ w₀ ∈ D.topLattice c, (w.1 - w₀.1) ^ 2 + (w.2 - w₀.2) ^ 2 < 2 * z * Real.cosh sepS - z ^ 2 - 1 := by
  have hs : 0 ≤ sepS := by
    unfold sepS
    exact Real.log_nonneg (by norm_num)
  unfold KnotData.BandCovered
  constructor
  · intro h c w z h0 h1
    obtain ⟨w₀, hw₀, hd⟩ := h c w z h0 h1
    exact ⟨w₀, hw₀, (uhsDist_lt_iff_height_one (lt_of_lt_of_le (by norm_num [zMinus]) h0) hs).1 hd⟩
  · intro h c w z h0 h1
    obtain ⟨w₀, hw₀, hd⟩ := h c w z h0 h1
    exact ⟨w₀, hw₀, (uhsDist_lt_iff_height_one (lt_of_lt_of_le (by norm_num [zMinus]) h0) hs).2 hd⟩

/-- 原稿第 782 行：「因平坦晶格面积至少为 $\sqrt3W^2/2$，高度 $z_+$ 以上的深尖点体积至少为 $Q=\sqrt3W^2/(4z_+^2)$」。
以 $P$ 双曲为条件（`deep_vol` 的前提）。 -/
theorem deep_cusp_vol (std : GeomStandard D) (hP : D.hypM D.drillCount) (c : D.Cusp) :
    Real.sqrt 3 * D.waist ^ 2 / (4 * zPlus ^ 2) ≤ D.deepVol c := by
  have hH : Real.sqrt 3 * D.waist / 2 ≤ D.latH c := (std.reduced_basis c).2
  have hA : 0 < latA := by
    rw [latA_eq]
    positivity
  have hW : 0 ≤ D.waist := by
    unfold KnotData.waist waistOf
    split_ifs <;> linarith
  have hc : 0 ≤ 1 / (2 * zPlus ^ 2) := by
    have hz : 0 < zPlus := by norm_num [zPlus]
    positivity
  have key : Real.sqrt 3 * D.waist ^ 2 / (4 * zPlus ^ 2) =
      D.waist * (Real.sqrt 3 * D.waist / 2) * (1 / (2 * zPlus ^ 2)) := by
    ring
  rw [std.deep_vol hP c, integral_Ioi_zPlus, key]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH hW) hc

/-- 原稿第 714 行「点 $(w,z')$ 到顶层点 $(w_0,1)$ 距离不超过 $s$ 等价于 $|w-w_0|^2\le2z'\cosh s-z'^2-1$……知整个高度带 $[z_-,z_+]$ 被顶层开 $s$-球覆盖」。
证明经 `bandCovered_iff` 化为高度上的逐点陈述；逐点的覆盖论证（由 `hcov` 与平面覆盖半径）留作 `sorry`。 -/
theorem band_covered (std : GeomStandard D)
    (hcov : ∀ c : D.Cusp, ∀ z : ℝ, zMinus ≤ z → z ≤ zPlus →
      D.planarCovSq c < 2 * z * Real.cosh sepS - z ^ 2 - 1) : D.BandCovered :=
  (bandCovered_iff D).2 fun c w z h0 h1 => by
    sorry

/-- 原稿第 704 行括号：「由 [8, 定理 1.5] 可用 Margulis 数 $\log3$ 将同时嵌入的腰长提至 $2/\sqrt3$」。
以 $P$ 双曲为条件（`horoball_overlap` 的前提）；`horoball_overlap` 在 `AuthorAssertions` 里，这里检验的只是数值换算。 -/
theorem margulis_embedding (asr : AuthorAssertions D) (hP : D.hypM D.drillCount)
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

/-- 换位子 $A_lB_mA_l^{-1}B_m^{-1}$ 的迹减 $2$ 等于 $l^2m^2$（直接展开 $2\times2$ 矩阵乘积），$l,m\in\mathbb C$。 -/
theorem jorgComm_trace (l m : ℂ) : (jorgComm l m).trace - 2 = l ^ 2 * m ^ 2 := by
  simp [jorgComm, jorgA, jorgB, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- 原稿第 704 行「由 Jørgensen 不等式 [12]，腰长为 $1$ 的尖点邻域总可同时嵌入」。
证明：若未嵌入，由 `AuthorAssertions.jorgensen_pair` 得 $|lm|<1$ 的抛物对，`jorgensen_ineq` 给出 $|\operatorname{tr}[A,B]-2|\ge1$；
$\operatorname{tr}A_l=2$，由 `jorgComm_trace` 这一行迹是 $l^2m^2$，故 $|lm|^2\ge1$，矛盾。以 $P$ 双曲为条件。 -/
theorem jorgensen_embedding (lit : GeomLiterature D) (asr : AuthorAssertions D) (hP : D.hypM D.drillCount) :
    D.cuspEmbeds 1 := by
  by_contra hn
  obtain ⟨l, m, hlm, hJ⟩ := asr.jorgensen_pair hP hn
  have h1 := lit.jorgensen_ineq l m hJ
  have htA : (jorgA l).trace = 2 := by
    norm_num [jorgA, Matrix.trace_fin_two]
  have h0 : ‖(2 : ℂ) ^ 2 - 4‖ = 0 := by
    norm_num
  have hsq : l ^ 2 * m ^ 2 = (l * m) ^ 2 := by
    ring
  rw [htA, h0, zero_add, jorgComm_trace, hsq, norm_pow] at h1
  nlinarith [norm_nonneg (l * m)]

end LinearVolumeBound
