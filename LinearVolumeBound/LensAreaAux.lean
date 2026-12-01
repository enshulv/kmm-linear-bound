module

public import LinearVolumeBound.PremisesToy

/-!
# 透镜公式的辅助论证（只为保证作者的透镜公式成立）

本文件是辅助论证，只为保证作者的透镜公式 `lensFormula`（`PremisesToy.lean`）确实成立。它不在主链上：
`LinearVolumeBound.lean` 不导入它，`PremisesToy.lean` 与见证不依赖它。它也不是作者的论证路线。

作者的路线（原稿第 744 行）：透镜被两冠心所在大圆分成对称两半，用 Gauss–Bonnet 与球面等腰三角形得出
两小圆弧张角各 $2\arccos t$、两角点外转角各 $2\arcsin v_0$，代入即得 `lensFormula`。Mathlib 没有曲面上的
Gauss–Bonnet，本文件的单调性部分因此不走面积：直接对公式求导，证出它在 $[0,2\alpha]$ 上不增，并在 $2\alpha$ 处为 $0$。
面积部分的进展与显式假设见交回报告，不在本文件里。
-/

@[expose] public section

namespace LinearVolumeBound

open Real

noncomputable def lensAuxG (α ϑ : ℝ) : ℝ :=
  2 * π - 4 * Real.cos α * Real.arccos (Real.tan (ϑ / 2) / Real.tan α) -
    4 * Real.arcsin (Real.sin (ϑ / 2) / Real.sin α)

theorem lensFormula_eq_lensAuxG {α ϑ : ℝ} (h : ϑ < 2 * α) : lensFormula α ϑ = lensAuxG α ϑ := by
  unfold lensFormula lensAuxG
  simp [h]

theorem lensFormula_eq_zero_of_le {α ϑ : ℝ} (h : 2 * α ≤ ϑ) : lensFormula α ϑ = 0 := by
  unfold lensFormula
  simp [not_lt.2 h]

theorem lensAux_tan_bounds {α u : ℝ} (hα1 : α < π / 2) (hu0 : 0 < u) (hu1 : u < α) :
    0 < Real.tan u ∧ Real.tan u < Real.tan α := by
  have hpi := Real.pi_pos
  exact ⟨Real.tan_pos_of_pos_of_lt_pi_div_two hu0 (by linarith),
    Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) hα1 hu1⟩

theorem lensAux_sin_lt {α u : ℝ} (hα1 : α < π / 2) (hu1 : u < α) (hu0 : 0 < u) :
    Real.sin u < Real.sin α := by
  have hpi := Real.pi_pos
  exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hα1.le hu1

theorem lensAux_sqrt_identity {α ϑ : ℝ} (hsα : Real.sin α ≠ 0) (hcu : 0 < Real.cos (ϑ / 2)) :
    Real.sqrt (1 - (Real.sin (ϑ / 2) / Real.sin α) ^ 2) =
      Real.cos (ϑ / 2) * Real.sqrt (1 - (Real.tan (ϑ / 2) / Real.tan α) ^ 2) := by
  have hpy : 1 - (Real.sin (ϑ / 2) / Real.sin α) ^ 2 =
      Real.cos (ϑ / 2) ^ 2 * (1 - (Real.tan (ϑ / 2) / Real.tan α) ^ 2) := by
    rw [Real.tan_eq_sin_div_cos (ϑ / 2), Real.tan_eq_sin_div_cos α, div_div_eq_mul_div]
    have hsc := Real.sin_sq_add_cos_sq (ϑ / 2)
    have hsc' := Real.sin_sq_add_cos_sq α
    have hS : Real.sin α * (Real.sin α)⁻¹ = 1 := mul_inv_cancel₀ hsα
    have hc : Real.cos (ϑ / 2) * (Real.cos (ϑ / 2))⁻¹ = 1 := mul_inv_cancel₀ hcu.ne'
    linear_combination (-1 : ℝ) * hsc + (Real.sin (ϑ / 2) ^ 2 * (Real.sin α)⁻¹ ^ 2) * hsc'
      + (-(Real.sin (ϑ / 2) ^ 2) * (1 + Real.sin α * (Real.sin α)⁻¹)) * hS
      + (Real.sin (ϑ / 2) ^ 2 * (Real.sin α)⁻¹ ^ 2 * Real.cos α ^ 2 *
          (Real.cos (ϑ / 2) * (Real.cos (ϑ / 2))⁻¹ + 1)) * hc
  rw [hpy, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcu.le]

theorem lensAuxG_hasDerivAt {α ϑ : ℝ} (hα0 : 0 < α) (hα1 : α < π / 2)
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 2 * α) :
    HasDerivAt (lensAuxG α)
      (2 * (Real.cos α ^ 2 - Real.cos (ϑ / 2) ^ 2) /
        (Real.sin α * Real.cos (ϑ / 2) ^ 2 * Real.sqrt (1 - (Real.tan (ϑ / 2) / Real.tan α) ^ 2))) ϑ := by
  have hpi := Real.pi_pos
  have hu0 : 0 < ϑ / 2 := by linarith
  have hu1 : ϑ / 2 < α := by linarith
  obtain ⟨ht0, ht1⟩ := lensAux_tan_bounds hα1 hu0 hu1
  have hcu : 0 < Real.cos (ϑ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsu : 0 < Real.sin (ϑ / 2) := Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith)
  have hsα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)
  have hcα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα1⟩
  have htα : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα0 hα1
  have hx1 : Real.tan (ϑ / 2) / Real.tan α < 1 := (div_lt_one htα).2 ht1
  have hx0 : 0 < Real.tan (ϑ / 2) / Real.tan α := div_pos ht0 htα
  have hy1 : Real.sin (ϑ / 2) / Real.sin α < 1 :=
    (div_lt_one hsα).2 (lensAux_sin_lt hα1 hu1 hu0)
  have hxm : Real.tan (ϑ / 2) / Real.tan α ≠ -1 := by intro h; linarith
  have hym : Real.sin (ϑ / 2) / Real.sin α ≠ -1 := by
    intro h
    have : 0 < Real.sin (ϑ / 2) / Real.sin α := div_pos hsu hsα
    linarith
  have hu : HasDerivAt (fun ϑ : ℝ => ϑ / 2) (1 / 2) ϑ := (hasDerivAt_id' ϑ).div_const 2
  have ht := (Real.hasDerivAt_tan hcu.ne').comp ϑ hu
  have hx := ht.div_const (Real.tan α)
  have harc := (Real.hasDerivAt_arccos hxm hx1.ne).comp ϑ hx
  have hs := hu.sin
  have hys := hs.div_const (Real.sin α)
  have harcs := (Real.hasDerivAt_arcsin hym hy1.ne).comp ϑ hys
  have hcomb := ((hasDerivAt_const ϑ (2 * π)).sub (harc.const_mul (4 * Real.cos α))).sub
    (harcs.const_mul 4)
  have ha_pos : 0 < Real.sqrt (1 - (Real.tan (ϑ / 2) / Real.tan α) ^ 2) :=
    Real.sqrt_pos.2 (by nlinarith)
  refine hcomb.congr_deriv ?_
  rw [lensAux_sqrt_identity hsα.ne' hcu]
  generalize Real.sqrt (1 - (Real.tan (ϑ / 2) / Real.tan α) ^ 2) = a at ha_pos ⊢
  rw [Real.tan_eq_sin_div_cos α]
  have hsα' := hsα.ne'
  have hcα' := hcα.ne'
  have hcu' := hcu.ne'
  have ha' := ha_pos.ne'
  field_simp
  ring

theorem lensAuxG_antitoneOn {α : ℝ} (hα0 : 0 < α) (hα1 : α < π / 2) :
    AntitoneOn (lensAuxG α) (Set.Icc 0 (2 * α)) := by
  have hcont : ContinuousOn (lensAuxG α) (Set.Icc 0 (2 * α)) := by
    have hpi := Real.pi_pos
    have hmaps : Set.MapsTo (fun ϑ : ℝ => ϑ / 2) (Set.Icc 0 (2 * α)) {x : ℝ | Real.cos x ≠ 0} := by
      intro ϑ hϑ
      exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hϑ.1], by linarith [hϑ.2]⟩).ne'
    have htan : ContinuousOn (fun ϑ : ℝ => Real.tan (ϑ / 2)) (Set.Icc 0 (2 * α)) :=
      Real.continuousOn_tan.comp (continuous_id.div_const 2).continuousOn hmaps
    have hsin : ContinuousOn (fun ϑ : ℝ => Real.sin (ϑ / 2)) (Set.Icc 0 (2 * α)) :=
      (Real.continuous_sin.comp (continuous_id.div_const 2)).continuousOn
    have harccos : ContinuousOn (fun ϑ : ℝ => Real.arccos (Real.tan (ϑ / 2) / Real.tan α))
        (Set.Icc 0 (2 * α)) :=
      Real.continuous_arccos.comp_continuousOn (htan.div_const _)
    have harcsin : ContinuousOn (fun ϑ : ℝ => Real.arcsin (Real.sin (ϑ / 2) / Real.sin α))
        (Set.Icc 0 (2 * α)) :=
      Real.continuous_arcsin.comp_continuousOn (hsin.div_const _)
    exact (continuousOn_const.sub (continuousOn_const.mul harccos)).sub
      (continuousOn_const.mul harcsin)
  have hdiff : DifferentiableOn ℝ (lensAuxG α) (interior (Set.Icc 0 (2 * α))) := by
    rw [interior_Icc]
    intro ϑ hϑ
    exact (lensAuxG_hasDerivAt hα0 hα1 hϑ.1 hϑ.2).differentiableAt.differentiableWithinAt
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (2 * α)) hcont hdiff ?_
  intro ϑ hϑ
  rw [interior_Icc] at hϑ
  rw [(lensAuxG_hasDerivAt hα0 hα1 hϑ.1 hϑ.2).deriv]
  have hsα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
  have hcα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα1⟩
  have hle : Real.cos α < Real.cos (ϑ / 2) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by linarith [hϑ.1]) hα1.le (by linarith [hϑ.2])
  apply div_nonpos_of_nonpos_of_nonneg
  · nlinarith
  · exact mul_nonneg (mul_nonneg hsα.le (sq_nonneg _)) (Real.sqrt_nonneg _)

theorem lensAuxG_two_alpha {α : ℝ} (hα0 : 0 < α) (hα1 : α < π / 2) : lensAuxG α (2 * α) = 0 := by
  have htα : Real.tan α ≠ 0 := (Real.tan_pos_of_pos_of_lt_pi_div_two hα0 hα1).ne'
  have hsα : Real.sin α ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])).ne'
  unfold lensAuxG
  rw [show 2 * α / 2 = α by ring, div_self htα, div_self hsα, Real.arccos_one, Real.arcsin_one]
  ring

theorem lensFormula_antitone {α : ℝ} (hα0 : 0 < α) (hα1 : α < π / 2) {ϑ₁ ϑ₂ : ℝ}
    (h1 : 0 ≤ ϑ₁) (h12 : ϑ₁ ≤ ϑ₂) :
    lensFormula α ϑ₂ ≤ lensFormula α ϑ₁ := by
  have hpi := Real.pi_pos
  have hanti := lensAuxG_antitoneOn hα0 hα1
  by_cases hc : ϑ₂ < 2 * α
  · have hc1 : ϑ₁ < 2 * α := lt_of_le_of_lt h12 hc
    rw [lensFormula_eq_lensAuxG hc, lensFormula_eq_lensAuxG hc1]
    exact hanti ⟨h1, hc1.le⟩ ⟨h1.trans h12, hc.le⟩ h12
  · rw [lensFormula_eq_zero_of_le (not_lt.1 hc)]
    by_cases hc1 : ϑ₁ < 2 * α
    · rw [lensFormula_eq_lensAuxG hc1]
      have h := hanti ⟨h1, hc1.le⟩ ⟨by linarith, le_rfl⟩ (by linarith)
      rw [lensAuxG_two_alpha hα0 hα1] at h
      exact h
    · exact (lensFormula_eq_zero_of_le (not_lt.1 hc1)).ge

theorem lensFormula_eq_two_sector_minus_girard {α ϑ : ℝ} (h : ϑ < 2 * α) :
    lensFormula α ϑ = 2 * (2 * Real.arccos (Real.tan (ϑ / 2) / Real.tan α) * (1 - Real.cos α) -
      (2 * Real.arccos (Real.tan (ϑ / 2) / Real.tan α) +
        2 * Real.arcsin (Real.sin (ϑ / 2) / Real.sin α) - π)) := by
  rw [lensFormula_eq_lensAuxG h]
  unfold lensAuxG
  ring

theorem lens_antitone_fact : ∀ α : ℝ, 0 < α → α < π / 2 → ∀ ϑ₁ ϑ₂ : ℝ, 0 ≤ ϑ₁ → ϑ₁ ≤ ϑ₂ → ϑ₂ ≤ π →
    lensFormula α ϑ₂ ≤ lensFormula α ϑ₁ :=
  fun _ hα0 hα1 _ _ h1 h12 _ => lensFormula_antitone hα0 hα1 h1 h12

end LinearVolumeBound
