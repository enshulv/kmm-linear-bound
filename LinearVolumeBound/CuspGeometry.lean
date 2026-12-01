module

public import LinearVolumeBound.KnotPremises
public import LinearVolumeBound.UpperHalfSpace

@[expose] public section

namespace LinearVolumeBound

variable (D : KnotData)

/-- 标准积分：$\int_{z_+}^\infty z^{-3}\,dz=\frac1{2z_+^2}$（原稿第 782 行的积分）。 -/
theorem integral_Ioi_zPlus : ∫ z in Set.Ioi zPlus, z ^ (-3 : ℝ) = 1 / (2 * zPlus ^ 2) := by
  have hz : 0 < zPlus := by norm_num [zPlus]
  rw [integral_Ioi_rpow_of_lt (a := -3) (by norm_num) hz]
  rw [show (-3 : ℝ) + 1 = -2 by norm_num, Real.rpow_neg hz.le, Real.rpow_two]
  field_simp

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

theorem exists_within_of_covRadSq_lt {S : Set (ℝ × ℝ)} (hS : ∃ R2, 0 ≤ R2 ∧ CoversWithin S R2) {R : ℝ}
    (h : covRadSq S < R) (z : ℝ × ℝ) : ∃ y ∈ S, (z.1 - y.1) ^ 2 + (z.2 - y.2) ^ 2 < R := by
  obtain ⟨R0, h0, hc⟩ := hS
  have hne : {R2 : ℝ | 0 ≤ R2 ∧ CoversWithin S R2}.Nonempty := ⟨R0, h0, hc⟩
  obtain ⟨R2, ⟨_, hcov⟩, hlt⟩ := exists_lt_of_csInf_lt hne h
  obtain ⟨y, hy, hd⟩ := hcov z
  exact ⟨y, hy, lt_of_le_of_lt hd hlt⟩

theorem covers_of_det_ne (std : GeomStandard D) (b₁ b₂ : ℝ × ℝ) (h : b₁.1 * b₂.2 - b₁.2 * b₂.1 ≠ 0) :
    ∃ R2, 0 ≤ R2 ∧ CoversWithin (latticeOf b₁ b₂) R2 :=
  ⟨triCircumRadSq b₁ b₂, by unfold triCircumRadSq; positivity, std.lattice_cover b₁ b₂ h⟩

theorem topLattice_covers (std : GeomStandard D) (c : D.Cusp) :
    ∃ R2, 0 ≤ R2 ∧ CoversWithin (D.topLattice c) R2 := by
  have hA : 0 < latA := by
    rw [latA_eq]
    positivity
  have hW : 3 * latA ≤ D.waist := by
    unfold KnotData.waist waistOf
    split_ifs <;> linarith
  have hH : Real.sqrt 3 * D.waist / 2 ≤ D.latH c := (std.reduced_basis c).2
  have hn : (2 : ℤ) ≤ ⌊D.latH c / latA⌋ := (row_count_and_spacing hA hW hH).1
  have hn' : (2 : ℝ) ≤ (((⌊D.latH c / latA⌋).toNat : ℕ) : ℝ) := by
    have h : (2 : ℤ) ≤ ((⌊D.latH c / latA⌋).toNat : ℤ) := le_trans hn (Int.self_le_toNat _)
    exact_mod_cast h
  have hWpos : 0 < D.waist := by linarith
  have hHpos : 0 < D.latH c :=
    lt_of_lt_of_le (div_pos (mul_pos (Real.sqrt_pos.2 (by norm_num)) hWpos) (by norm_num)) hH
  unfold KnotData.topLattice
  apply covers_of_det_ne D std
  dsimp only
  simp only [zero_mul, sub_zero]
  exact mul_ne_zero (div_ne_zero hWpos.ne' (by norm_num))
    (div_ne_zero hHpos.ne' (lt_of_lt_of_le (by norm_num) hn').ne')

/-- 原稿第 714 行「点 $(w,z')$ 到顶层点 $(w_0,1)$ 距离不超过 $s$ 等价于 $|w-w_0|^2\le2z'\cosh s-z'^2-1$……知整个高度带 $[z_-,z_+]$ 被顶层开 $s$-球覆盖」。
证明经 `bandCovered_iff` 化为高度上的逐点陈述；逐点的覆盖论证由 `hcov` 与平面覆盖半径经 `exists_within_of_covRadSq_lt` 给出。 -/
theorem band_covered (std : GeomStandard D)
    (hcov : ∀ c : D.Cusp, ∀ z : ℝ, zMinus ≤ z → z ≤ zPlus →
      D.planarCovSq c < 2 * z * Real.cosh sepS - z ^ 2 - 1) : D.BandCovered :=
  (bandCovered_iff D).2 fun c w z h0 h1 =>
    exists_within_of_covRadSq_lt (topLattice_covers D std c) (hcov c z h0 h1) w

/-- $\sinh(\frac12\log3)=\frac1{\sqrt3}$：由 $e^{\frac12\log3}=\sqrt3$ 代入 $\sinh x=\frac{e^x-e^{-x}}2$ 展开。 -/
theorem sinh_half_log_three : Real.sinh (Real.log 3 / 2) = 1 / Real.sqrt 3 := by
  have hu0 : 0 < Real.exp (Real.log 3 / 2) := Real.exp_pos _
  have huu : Real.exp (Real.log 3 / 2) * Real.exp (Real.log 3 / 2) = 3 := by
    rw [← Real.exp_add, add_halves, Real.exp_log (show (0 : ℝ) < 3 by norm_num)]
  have hs : Real.sqrt 3 = Real.exp (Real.log 3 / 2) := by
    rw [← Real.sqrt_mul_self hu0.le, huu]
  rw [Real.sinh_eq, Real.exp_neg, hs]
  field_simp
  nlinarith [huu]

/-- 原稿第 704 行括号：「由 [8, 定理 1.5] 可用 Margulis 数 $\log3$ 将同时嵌入的腰长提至 $2/\sqrt3$」。
括号整段在作者断言 `AuthorAssertions.horoball_overlap` 里（以 $P$ 双曲为条件）。本定理检验的只是数值换算：由 $2\sinh(d/2)<2/\sqrt3$ 推出 $d<\log3$，其中 $\sinh(\frac12\log3)=1/\sqrt3$（`sinh_half_log_three`）。 -/
theorem margulis_embedding (asr : AuthorAssertions D) (hP : D.hypM D.drillCount)
    (hM : MargulisSub D (⊤ : Subgroup D.ΓP) (Real.log 3)) : D.cuspEmbeds (2 / Real.sqrt 3) := by
  by_contra hn
  obtain ⟨g, h, x, hgh, hg, hh⟩ := asr.horoball_overlap hP hn
  have hbound : ∀ k : D.ΓP, 2 * Real.sinh (dist (k • x) x / 2) < 2 / Real.sqrt 3 →
      dist (k • x) x < Real.log 3 := by
    intro k hk
    have hs : 2 / Real.sqrt 3 = 2 * (1 / Real.sqrt 3) := by ring
    rw [hs] at hk
    have h1 : Real.sinh (dist (k • x) x / 2) < Real.sinh (Real.log 3 / 2) := by
      rw [sinh_half_log_three]
      linarith
    have h2 := Real.sinh_lt_sinh.mp h1
    linarith
  have hmax := hM ⟨g, Subgroup.mem_top g⟩ ⟨h, Subgroup.mem_top h⟩ x hgh
  exact lt_irrefl _ (lt_of_le_of_lt hmax (max_lt (hbound g hg) (hbound h hh)))

/-- 原稿第 716 行括号：「取球心在平坦空圆心正上方高度 $z_+$ 处，结合前文覆盖估计即得半径小于 $s$ 且底端在 $z_-$ 以上的空球」。
结论不依赖 $w_0$ 属于晶格，参数保留以表达球经过网点。本定理由 `KnotData.delaunay_small` 的非紧胞分支使用（结论 (1)(2)）。 -/
theorem noncompact_ball (std : GeomStandard D) (c : D.Cusp)
    (hcov : D.planarCovSq c < 2 * zPlus * Real.cosh sepS - zPlus ^ 2 - 1)
    (wc w₀ : ℝ × ℝ) (_hw₀ : w₀ ∈ D.topLattice c)
    (hempty : ∀ w ∈ D.topLattice c,
      (w₀.1 - wc.1) ^ 2 + (w₀.2 - wc.2) ^ 2 ≤ (w.1 - wc.1) ^ 2 + (w.2 - wc.2) ^ 2) :
    uhsDist (wc, zPlus) (w₀, 1) < sepS ∧
    (∀ w ∈ D.topLattice c, uhsDist (wc, zPlus) (w₀, 1) ≤ uhsDist (wc, zPlus) (w, 1)) ∧
    (∀ q : (ℝ × ℝ) × ℝ, 0 < q.2 → uhsDist (wc, zPlus) q < uhsDist (wc, zPlus) (w₀, 1) → zMinus < q.2) := by
  have hzp : 0 < zPlus := by norm_num [zPlus]
  have hs : 0 ≤ sepS := by
    unfold sepS
    exact Real.log_nonneg (by norm_num)
  have hlt : uhsDist (wc, zPlus) (w₀, 1) < sepS := by
    rw [uhsDist_lt_iff_height_one hzp hs]
    obtain ⟨y, hy, hyd⟩ := exists_within_of_covRadSq_lt (topLattice_covers D std c) hcov wc
    have h1 := hempty y hy
    linarith
  have hzm : zMinus = zPlus * Real.exp (-sepS) := by
    have he : Real.exp sepS * Real.exp (-sepS) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [zPlus_eq]
    linear_combination (-zMinus) * he
  refine ⟨hlt, ?_, ?_⟩
  · intro w hw
    have hw' := hempty w hw
    have hX : 0 < uhsCosh (wc, zPlus) (w₀, 1) := lt_of_lt_of_le one_pos (one_le_uhsCosh hzp one_pos)
    have hY : 0 < uhsCosh (wc, zPlus) (w, 1) := lt_of_lt_of_le one_pos (one_le_uhsCosh hzp one_pos)
    unfold uhsDist
    rw [Real.arcosh_le_arcosh hX hY]
    unfold uhsCosh
    have hdiv : ((wc.1 - w₀.1) ^ 2 + (wc.2 - w₀.2) ^ 2 + (zPlus - 1) ^ 2) / (2 * zPlus * 1)
        ≤ ((wc.1 - w.1) ^ 2 + (wc.2 - w.2) ^ 2 + (zPlus - 1) ^ 2) / (2 * zPlus * 1) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  · intro q hq hqlt
    have hd := height_lt_of_uhsDist_lt hzp hq hqlt
    have hd2 : zPlus * Real.exp (-uhsDist (wc, zPlus) (w₀, 1)) < q.2 := hd.2
    have ht : Real.exp (-sepS) < Real.exp (-uhsDist (wc, zPlus) (w₀, 1)) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hm := mul_lt_mul_of_pos_left ht hzp
    linarith

/-- 换位子 $A_lB_mA_l^{-1}B_m^{-1}$ 的迹减 $2$ 等于 $l^2m^2$（直接展开 $2\times2$ 矩阵乘积），$l,m\in\mathbb C$。 -/
theorem jorgComm_trace (l m : ℂ) : (jorgComm l m).trace - 2 = l ^ 2 * m ^ 2 := by
  simp [jorgComm, jorgA, jorgB, Matrix.trace_fin_two]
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
