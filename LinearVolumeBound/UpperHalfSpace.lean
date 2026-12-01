module

public import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# 上半空间模型的距离公式

点写成 $((x,y),z)$，$z>0$。距离由 $\cosh d=1+\dfrac{|w-w'|^2+(z-z')^2}{2zz'}$ 定义（Poincaré 上半空间模型，
Ratcliffe, *Foundations of Hyperbolic Manifolds*，第 4.5 节，节号待查）。

本文件只依赖 Mathlib。它不给出度量空间实例：坐标计算只用上面的公式，不用三角不等式。
-/

@[expose] public section

namespace LinearVolumeBound

/-- 上半空间模型里 $\cosh d$ 的公式 $1+\frac{|w-w'|^2+(z-z')^2}{2zz'}$，点写成 $((x,y),z)$。 -/
noncomputable def uhsCosh (p q : (ℝ × ℝ) × ℝ) : ℝ :=
  1 + ((p.1.1 - q.1.1) ^ 2 + (p.1.2 - q.1.2) ^ 2 + (p.2 - q.2) ^ 2) / (2 * p.2 * q.2)

/-- 上半空间模型的双曲距离 $\operatorname{arcosh}(\cosh d)$。 -/
noncomputable def uhsDist (p q : (ℝ × ℝ) × ℝ) : ℝ := Real.arcosh (uhsCosh p q)

theorem one_le_uhsCosh {p q : (ℝ × ℝ) × ℝ} (hp : 0 < p.2) (hq : 0 < q.2) : 1 ≤ uhsCosh p q := by
  unfold uhsCosh
  have h : 0 ≤ ((p.1.1 - q.1.1) ^ 2 + (p.1.2 - q.1.2) ^ 2 + (p.2 - q.2) ^ 2) / (2 * p.2 * q.2) :=
    div_nonneg (by positivity) (by positivity)
  linarith

theorem cosh_uhsDist {p q : (ℝ × ℝ) × ℝ} (hp : 0 < p.2) (hq : 0 < q.2) :
    Real.cosh (uhsDist p q) = uhsCosh p q := by
  unfold uhsDist
  exact Real.cosh_arcosh (one_le_uhsCosh hp hq)

theorem uhsDist_lt_iff {p q : (ℝ × ℝ) × ℝ} (hp : 0 < p.2) (hq : 0 < q.2) {t : ℝ} (ht : 0 ≤ t) :
    uhsDist p q < t ↔ uhsCosh p q < Real.cosh t := by
  unfold uhsDist
  have hX : 0 < uhsCosh p q := lt_of_lt_of_le one_pos (one_le_uhsCosh hp hq)
  have hC : 0 < Real.cosh t := Real.cosh_pos t
  have key := Real.arcosh_lt_arcosh hX hC
  rw [Real.arcosh_cosh ht] at key
  exact key

/-- 原稿第 714 行「点 $(w,z')$ 到顶层点 $(w_0,1)$ 距离不超过 $s$ 等价于 $|w-w_0|^2\le2z'\cosh s-z'^2-1$」（严格版）。 -/
theorem uhsDist_lt_iff_height_one {w w₀ : ℝ × ℝ} {z t : ℝ} (hz : 0 < z) (ht : 0 ≤ t) :
    uhsDist (w, z) (w₀, 1) < t ↔ (w.1 - w₀.1) ^ 2 + (w.2 - w₀.2) ^ 2 < 2 * z * Real.cosh t - z ^ 2 - 1 := by
  rw [uhsDist_lt_iff hz one_pos ht]
  unfold uhsCosh
  have hD : (0 : ℝ) < 2 * z * 1 := by positivity
  constructor
  · intro h
    have h1 : ((w.1 - w₀.1) ^ 2 + (w.2 - w₀.2) ^ 2 + (z - 1) ^ 2) / (2 * z * 1) < Real.cosh t - 1 := by
      linarith
    rw [div_lt_iff₀ hD] at h1
    linarith
  · intro h
    have h1 : ((w.1 - w₀.1) ^ 2 + (w.2 - w₀.2) ^ 2 + (z - 1) ^ 2) / (2 * z * 1) < Real.cosh t - 1 := by
      rw [div_lt_iff₀ hD]
      linarith
    linarith

theorem log_ratio_le_uhsDist {p q : (ℝ × ℝ) × ℝ} (hp : 0 < p.2) (hq : 0 < q.2) :
    |Real.log (p.2 / q.2)| ≤ uhsDist p q := by
  have hr : 0 < p.2 / q.2 := div_pos hp hq
  have hd : 0 ≤ uhsDist p q := Real.arcosh_nonneg (one_le_uhsCosh hp hq)
  have hlog : Real.cosh (Real.log (p.2 / q.2)) ≤ uhsCosh p q := by
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hr]
    unfold uhsCosh
    have hp0 : p.2 ≠ 0 := hp.ne'
    have hq0 : q.2 ≠ 0 := hq.ne'
    have key : 1 + ((p.1.1 - q.1.1) ^ 2 + (p.1.2 - q.1.2) ^ 2 + (p.2 - q.2) ^ 2) / (2 * p.2 * q.2)
        - (p.2 / q.2 + (p.2 / q.2)⁻¹) / 2
        = ((p.1.1 - q.1.1) ^ 2 + (p.1.2 - q.1.2) ^ 2 + (p.2 - q.2) ^ 2 - (p.2 - q.2) ^ 2) / (2 * p.2 * q.2) := by
      field_simp
      ring
    have hnn : 0 ≤ ((p.1.1 - q.1.1) ^ 2 + (p.1.2 - q.1.2) ^ 2 + (p.2 - q.2) ^ 2 - (p.2 - q.2) ^ 2) / (2 * p.2 * q.2) :=
      div_nonneg (by nlinarith [sq_nonneg (p.1.1 - q.1.1), sq_nonneg (p.1.2 - q.1.2)]) (by positivity)
    linarith
  have hcc : Real.cosh (Real.log (p.2 / q.2)) ≤ Real.cosh (uhsDist p q) := by
    rw [cosh_uhsDist hp hq]
    exact hlog
  have habs := Real.cosh_le_cosh.mp hcc
  rwa [abs_of_nonneg hd] at habs

theorem height_lt_of_uhsDist_lt {p q : (ℝ × ℝ) × ℝ} (hp : 0 < p.2) (hq : 0 < q.2) {t : ℝ}
    (h : uhsDist p q < t) : q.2 < p.2 * Real.exp t ∧ p.2 * Real.exp (-t) < q.2 := by
  have hr : 0 < p.2 / q.2 := div_pos hp hq
  have hlt : |Real.log (p.2 / q.2)| < t := lt_of_le_of_lt (log_ratio_le_uhsDist hp hq) h
  rw [abs_lt] at hlt
  obtain ⟨h1, h2⟩ := hlt
  have e1 : p.2 / q.2 < Real.exp t := (Real.log_lt_iff_lt_exp hr).mp h2
  have e2 : Real.exp (-t) < p.2 / q.2 := (Real.lt_log_iff_exp_lt hr).mp h1
  have hm : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have f1 : p.2 < Real.exp t * q.2 := (div_lt_iff₀ hq).mp e1
  have f2 : Real.exp (-t) * q.2 < p.2 := (lt_div_iff₀ hq).mp e2
  constructor
  · have g := mul_lt_mul_of_pos_right f2 (Real.exp_pos t)
    have hq' : Real.exp (-t) * q.2 * Real.exp t = q.2 := by linear_combination q.2 * hm
    linarith
  · have g := mul_lt_mul_of_pos_right f1 (Real.exp_pos (-t))
    have hq' : Real.exp t * q.2 * Real.exp (-t) = q.2 := by linear_combination q.2 * hm
    linarith

/-- 锚点：$(0,0,1)$ 与 $(0,0,e)$ 的距离为 $1$。 -/
theorem uhsDist_anchor_exp :
    uhsDist (((0 : ℝ), (0 : ℝ)), (1 : ℝ)) (((0 : ℝ), (0 : ℝ)), Real.exp 1) = 1 := by
  have h : uhsCosh (((0 : ℝ), (0 : ℝ)), (1 : ℝ)) (((0 : ℝ), (0 : ℝ)), Real.exp 1) = Real.cosh 1 := by
    unfold uhsCosh
    rw [Real.cosh_eq, Real.exp_neg]
    have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    field_simp
    ring
  unfold uhsDist
  rw [h, Real.arcosh_cosh zero_le_one]

/-- 锚点：$(0,0,1)$ 与 $(1,0,1)$ 的距离为 $\operatorname{arcosh}(3/2)$。 -/
theorem uhsDist_anchor_unit :
    uhsDist (((0 : ℝ), (0 : ℝ)), (1 : ℝ)) (((1 : ℝ), (0 : ℝ)), (1 : ℝ)) = Real.arcosh (3 / 2) := by
  unfold uhsDist uhsCosh
  norm_num

end LinearVolumeBound
