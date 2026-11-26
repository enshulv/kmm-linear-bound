module

public import LinearVolumeBound.Section5Defs
public import Mathlib.Algebra.Polynomial.RuleOfSigns

/-!
# 第 5 节：命题 5.1(1) 的内部驻点（原稿第 369 至 383 行）

内部驻点的两个偏导为零化成四次方程，四次方程的两个正根区间与符号，驻点的 $s_0$、$t_0$ 表示。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Set Polynomial

/-! ### 命题 5.1(1) 的证明：内部驻点（第 369 至 383 行） -/

/-- $\partial_sG=-3\log\lvert2\sin s\rvert+6\log\lvert2\sin(s+t)\rvert+3u$。 -/
theorem hasDerivAt_GFn_fst {s t : ℝ} (hs : Real.sin s ≠ 0) (hst : Real.sin (s + t) ≠ 0) :
    HasDerivAt (fun s' => GFn s' t)
      (-3 * Real.log |2 * Real.sin s| + 6 * Real.log |2 * Real.sin (s + t)| + 3 * uConst) s := by
  sorry

/-- $\partial_tG=-2\log\lvert2\sin t\rvert+6\log\lvert2\sin(s+t)\rvert+4u$。 -/
theorem hasDerivAt_GFn_snd {s t : ℝ} (ht : Real.sin t ≠ 0) (hst : Real.sin (s + t) ≠ 0) :
    HasDerivAt (fun t' => GFn s t')
      (-2 * Real.log |2 * Real.sin t| + 6 * Real.log |2 * Real.sin (s + t)| + 4 * uConst) t := by
  sorry

/-- 「$(s,t)$ 为 $G$ 的内部驻点且 $s+t\ne\pi$」（第 369 行）：两个坐标都在 $(0,\pi)$ 内、不在直线 $s+t=\pi$ 上、
两个偏导（`hasDerivAt_GFn_fst`、`hasDerivAt_GFn_snd`）为零。 -/
def IsInteriorStationaryG (s t : ℝ) : Prop :=
  s ∈ Ioo 0 π ∧ t ∈ Ioo 0 π ∧ s + t ≠ π ∧
    -3 * Real.log |2 * Real.sin s| + 6 * Real.log |2 * Real.sin (s + t)| + 3 * uConst = 0 ∧
    -2 * Real.log |2 * Real.sin t| + 6 * Real.log |2 * Real.sin (s + t)| + 4 * uConst = 0

/-- 第 369 行：「令 $x=\lvert\sin(s+t)\rvert$，偏导为零给出 $\sin s=2ax^2$ 与 $\sin t=4a^2x^3$。记 $B=2ax$……三边之比均为
$B:B^2:1$」。写成 $\sin s=Bx$、$\sin t=B^2x$。 -/
theorem stationary_sin_eq {s t : ℝ} (h : IsInteriorStationaryG s t) :
    Real.sin s = 2 * aConst * |Real.sin (s + t)| ^ 2 ∧
      Real.sin t = 4 * aConst ^ 2 * |Real.sin (s + t)| ^ 3 ∧
      Real.sin s = (2 * aConst * |Real.sin (s + t)|) * |Real.sin (s + t)| ∧
      Real.sin t = (2 * aConst * |Real.sin (s + t)|) ^ 2 * |Real.sin (s + t)| := by
  sorry

/-- 第 371 行：「令 $Z=B^2$，由余弦定理，第三角余弦为 $(Z+Z^2-1)/(2Z^{3/2})$」。第三角在 $s+t<\pi$ 时是 $\pi-s-t$，
在 $s+t>\pi$ 时是 $s+t-\pi$，两种情形的余弦都是 $-\cos(s+t)$。 -/
theorem stationary_neg_cos_eq {s t : ℝ} (h : IsInteriorStationaryG s t) :
    -Real.cos (s + t) =
      ((2 * aConst * |Real.sin (s + t)|) ^ 2 + ((2 * aConst * |Real.sin (s + t)|) ^ 2) ^ 2 - 1) /
        (2 * (2 * aConst * |Real.sin (s + t)|) ^ 2 * (2 * aConst * |Real.sin (s + t)|)) := by
  sorry

/-- 四次式 $(1+a^{-2})Z^4-2Z^3-Z^2-2Z+1$（第 374 行；第 577 行写作 $1+e^{-2u}$，同一个数）。 -/
noncomputable def quarticZ (Z : ℝ) : ℝ :=
  (1 + aConst⁻¹ ^ 2) * Z ^ 4 - 2 * Z ^ 3 - Z ^ 2 - 2 * Z + 1

/-- 同一个四次式作为多项式，供 Descartes 符号法则（Mathlib `Polynomial.roots_countP_pos_le_signVariations`）使用。 -/
noncomputable def quarticPoly : ℝ[X] :=
  C (1 + aConst⁻¹ ^ 2) * X ^ 4 - C 2 * X ^ 3 - X ^ 2 - C 2 * X + 1

/-- `quarticPoly` 在 $Z$ 处的值就是 `quarticZ Z`。 -/
theorem eval_quarticPoly (Z : ℝ) : quarticPoly.eval Z = quarticZ Z := by
  sorry

/-- 第 371 至 374 行：「其正弦为 $x=\sqrt Z/(2a)$。由正余弦平方和为 $1$ 消去分母，得四次方程」。 -/
theorem stationary_quartic {s t : ℝ} (h : IsInteriorStationaryG s t) :
    quarticZ ((2 * aConst * |Real.sin (s + t)|) ^ 2) = 0 := by
  sorry

/-- 第 377 行：「按降幂排列系数仅有两次变号」。 -/
theorem signVariations_quarticPoly : quarticPoly.signVariations = 2 := by
  sorry

/-- 第 377 行：「故正根至多两个」（Descartes 符号法则，按重数计）。 -/
theorem quarticPoly_pos_roots_le : quarticPoly.roots.countP (0 < ·) ≤ 2 := by
  sorry

/-- 第 377、387 至 390 行：「下表所列两不相交区间两端异号」。四个端点处的符号：
$Z=0.38637$ 处为正、$0.38639$ 处为负、$1.79172$ 处为负、$1.79174$ 处为正（值约为 $2.6\times10^{-5}$、
$-4.0\times10^{-5}$、$-1.4\times10^{-4}$、$1.4\times10^{-4}$）。 -/
theorem quarticZ_endpoint_signs :
    0 < quarticZ (38637 / 100000) ∧ quarticZ (38639 / 100000) < 0 ∧
      quarticZ (179172 / 100000) < 0 ∧ 0 < quarticZ (179174 / 100000) := by
  sorry

/-- 第 377 行：「从而囊括全部正根」。每个正根落在两个区间之一。 -/
theorem quarticZ_pos_root_mem {Z : ℝ} (hZ : 0 < Z) (h : quarticZ Z = 0) :
    Z ∈ Ioo (38637 / 100000) (38639 / 100000) ∨ Z ∈ Ioo (179172 / 100000) (179174 / 100000) := by
  sorry

/-- 两个区间里各恰有一个根（介值定理给存在，`quarticPoly_pos_roots_le` 给唯一）。 -/
theorem quarticZ_root_unique :
    (∃! Z, Z ∈ Ioo (38637 / 100000 : ℝ) (38639 / 100000) ∧ quarticZ Z = 0) ∧
      (∃! Z, Z ∈ Ioo (179172 / 100000 : ℝ) (179174 / 100000) ∧ quarticZ Z = 0) := by
  sorry

/-- $s_0=\arccos\frac{Z^2+1-Z}{2Z}$（第 380 行）。 -/
noncomputable def s0Of (Z : ℝ) : ℝ :=
  Real.arccos ((Z ^ 2 + 1 - Z) / (2 * Z))

/-- $t_0=\arccos\frac{Z+1-Z^2}{2\sqrt Z}$（第 380 行）。 -/
noncomputable def t0Of (Z : ℝ) : ℝ :=
  Real.arccos ((Z + 1 - Z ^ 2) / (2 * Real.sqrt Z))

/-- 第 383 行：「补角点 $G(\pi-s_0,\pi-t_0)=\pi u-G(s_0,t_0)$」，对一切 $s,t$ 成立。 -/
theorem GFn_pi_sub_pi_sub (s t : ℝ) : GFn (π - s) (π - t) = π * uConst - GFn s t := by
  sorry

/-- 第 383 行：「内部驻点取值只能是 $G(s_0,t_0)$ 或其补角点」。$s+t<\pi$ 时是 $(s_0,t_0)$，$s+t>\pi$ 时是补角点，
$Z=B^2$ 是四次方程的正根。 -/
theorem stationary_eq_s0_t0 {s t : ℝ} (h : IsInteriorStationaryG s t) :
    ∃ Z, 0 < Z ∧ quarticZ Z = 0 ∧
      ((s + t < π ∧ s = s0Of Z ∧ t = t0Of Z) ∨ (π < s + t ∧ s = π - s0Of Z ∧ t = π - t0Of Z)) := by
  sorry

end LinearVolumeBound
