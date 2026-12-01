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
  sorry

theorem cosh_uhsDist {p q : (ℝ × ℝ) × ℝ} (hp : 0 < p.2) (hq : 0 < q.2) :
    Real.cosh (uhsDist p q) = uhsCosh p q := by
  sorry

theorem uhsDist_lt_iff {p q : (ℝ × ℝ) × ℝ} (hp : 0 < p.2) (hq : 0 < q.2) {t : ℝ} (ht : 0 ≤ t) :
    uhsDist p q < t ↔ uhsCosh p q < Real.cosh t := by
  sorry

/-- 原稿第 714 行「点 $(w,z')$ 到顶层点 $(w_0,1)$ 距离不超过 $s$ 等价于 $|w-w_0|^2\le2z'\cosh s-z'^2-1$」（严格版）。 -/
theorem uhsDist_lt_iff_height_one {w w₀ : ℝ × ℝ} {z t : ℝ} (hz : 0 < z) (ht : 0 ≤ t) :
    uhsDist (w, z) (w₀, 1) < t ↔ (w.1 - w₀.1) ^ 2 + (w.2 - w₀.2) ^ 2 < 2 * z * Real.cosh t - z ^ 2 - 1 := by
  sorry

theorem log_ratio_le_uhsDist {p q : (ℝ × ℝ) × ℝ} (hp : 0 < p.2) (hq : 0 < q.2) :
    |Real.log (p.2 / q.2)| ≤ uhsDist p q := by
  sorry

theorem height_lt_of_uhsDist_lt {p q : (ℝ × ℝ) × ℝ} (hp : 0 < p.2) (hq : 0 < q.2) {t : ℝ}
    (h : uhsDist p q < t) : q.2 < p.2 * Real.exp t ∧ p.2 * Real.exp (-t) < q.2 := by
  sorry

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
