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

/-- 辅助：$\sin(s+t)\ne0$，前提 $0<s,t<\pi$、$s+t\ne\pi$（$0<s+t<2\pi$，其中 $\sin$ 的零点只有 $\pi$）。 -/
theorem s5b_sin_add_ne_zero {s t : ℝ} (hs0 : 0 < s) (hsπ : s < π) (ht0 : 0 < t) (htπ : t < π)
    (hst : s + t ≠ π) : Real.sin (s + t) ≠ 0 := by
  intro h0
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h0
  have hp := Real.pi_pos
  have h1 : (0 : ℝ) < n := by nlinarith
  have h2 : (n : ℝ) < 2 := by nlinarith
  have h1' : (0 : ℤ) < n := by exact_mod_cast h1
  have h2' : n < 2 := by exact_mod_cast h2
  have hn1 : n = 1 := by omega
  subst hn1
  apply hst
  rw [← hn]
  simp

/-- 辅助：$\exp(2\log q+u)=q^2a$。 -/
theorem s5b_exp_two_log {q : ℝ} (hq : 0 < q) :
    Real.exp (2 * Real.log q + uConst) = q ^ 2 * aConst := by
  rw [Real.exp_add, show 2 * Real.log q = Real.log q + Real.log q by ring, Real.exp_add,
    Real.exp_log hq]
  unfold aConst
  ring

/-- 辅助：$\exp(3\log q+2u)=q^3a^2$。 -/
theorem s5b_exp_three_log {q : ℝ} (hq : 0 < q) :
    Real.exp (3 * Real.log q + 2 * uConst) = q ^ 3 * aConst ^ 2 := by
  rw [Real.exp_add, show 3 * Real.log q = Real.log q + Real.log q + Real.log q by ring,
    Real.exp_add, Real.exp_add, Real.exp_log hq, show 2 * uConst = uConst + uConst by ring,
    Real.exp_add]
  unfold aConst
  ring

/-- 辅助：$\sin^2(s+t)=\sin^2s+\sin^2t+2\sin s\sin t\cos(s+t)$（余弦定理的正弦形式）。 -/
theorem s5b_law_sq (s t : ℝ) :
    Real.sin (s + t) ^ 2 =
      Real.sin s ^ 2 + Real.sin t ^ 2 + 2 * Real.sin s * Real.sin t * Real.cos (s + t) := by
  rw [Real.sin_add, Real.cos_add]
  linear_combination (Real.sin t ^ 2) * Real.sin_sq_add_cos_sq s +
    (Real.sin s ^ 2) * Real.sin_sq_add_cos_sq t

/-- 辅助：$\cos s\cdot2\sin t\sin(s+t)=\sin^2t+\sin^2(s+t)-\sin^2s$（余弦定理求 $\cos s$）。 -/
theorem s5b_law_cos_s (s t : ℝ) :
    Real.cos s * (2 * Real.sin t * Real.sin (s + t)) =
      Real.sin t ^ 2 + Real.sin (s + t) ^ 2 - Real.sin s ^ 2 := by
  rw [Real.sin_add]
  linear_combination (Real.sin t ^ 2) * Real.sin_sq_add_cos_sq s -
    (Real.sin s ^ 2) * Real.sin_sq_add_cos_sq t

/-- 辅助：$\cos t\cdot2\sin s\sin(s+t)=\sin^2s+\sin^2(s+t)-\sin^2t$（余弦定理求 $\cos t$）。 -/
theorem s5b_law_cos_t (s t : ℝ) :
    Real.cos t * (2 * Real.sin s * Real.sin (s + t)) =
      Real.sin s ^ 2 + Real.sin (s + t) ^ 2 - Real.sin t ^ 2 := by
  rw [Real.sin_add]
  linear_combination (Real.sin s ^ 2) * Real.sin_sq_add_cos_sq t -
    (Real.sin t ^ 2) * Real.sin_sq_add_cos_sq s

/-- $\partial_sG=-3\log\lvert2\sin s\rvert+6\log\lvert2\sin(s+t)\rvert+3u$。 -/
theorem hasDerivAt_GFn_fst {s t : ℝ} (hs : Real.sin s ≠ 0) (hst : Real.sin (s + t) ≠ 0) :
    HasDerivAt (fun s' => GFn s' t)
      (-3 * Real.log |2 * Real.sin s| + 6 * Real.log |2 * Real.sin (s + t)| + 3 * uConst) s := by
  exact s5b_hasDerivAt_GFn_fst hs hst

/-- $\partial_tG=-2\log\lvert2\sin t\rvert+6\log\lvert2\sin(s+t)\rvert+4u$。 -/
theorem hasDerivAt_GFn_snd {s t : ℝ} (ht : Real.sin t ≠ 0) (hst : Real.sin (s + t) ≠ 0) :
    HasDerivAt (fun t' => GFn s t')
      (-2 * Real.log |2 * Real.sin t| + 6 * Real.log |2 * Real.sin (s + t)| + 4 * uConst) t := by
  exact s5b_hasDerivAt_GFn_snd ht hst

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
  have hs0 : 0 < s := h.1.1
  have hsπ : s < π := h.1.2
  have ht0 : 0 < t := h.2.1.1
  have htπ : t < π := h.2.1.2
  have hst : s + t ≠ π := h.2.2.1
  have E1 := h.2.2.2.1
  have E2 := h.2.2.2.2
  have hsin_s : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs0 hsπ
  have hsin_t : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htπ
  have hsp : Real.sin (s + t) ≠ 0 := s5b_sin_add_ne_zero hs0 hsπ ht0 htπ hst
  have hq : 0 < 2 * |Real.sin (s + t)| := mul_pos two_pos (abs_pos.mpr hsp)
  have hab2 : |2 * Real.sin (s + t)| = 2 * |Real.sin (s + t)| := by rw [abs_mul, abs_two]
  have hab_s : |2 * Real.sin s| = 2 * Real.sin s := abs_of_pos (by linarith)
  have hab_t : |2 * Real.sin t| = 2 * Real.sin t := abs_of_pos (by linarith)
  rw [hab2, hab_s] at E1
  rw [hab2, hab_t] at E2
  have L1 : Real.log (2 * Real.sin s) = 2 * Real.log (2 * |Real.sin (s + t)|) + uConst := by
    linarith
  have L2 : Real.log (2 * Real.sin t) = 3 * Real.log (2 * |Real.sin (s + t)|) + 2 * uConst := by
    linarith
  have hs2 : 2 * Real.sin s = (2 * |Real.sin (s + t)|) ^ 2 * aConst := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < 2 * Real.sin s), L1, s5b_exp_two_log hq]
  have ht2 : 2 * Real.sin t = (2 * |Real.sin (s + t)|) ^ 3 * aConst ^ 2 := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < 2 * Real.sin t), L2, s5b_exp_three_log hq]
  have e1 : Real.sin s = 2 * aConst * |Real.sin (s + t)| ^ 2 := by
    linear_combination (1 / 2 : ℝ) * hs2
  have e2 : Real.sin t = 4 * aConst ^ 2 * |Real.sin (s + t)| ^ 3 := by
    linear_combination (1 / 2 : ℝ) * ht2
  exact ⟨e1, e2, by linear_combination e1, by linear_combination e2⟩

/-- 第 371 行：「令 $Z=B^2$，由余弦定理，第三角余弦为 $(Z+Z^2-1)/(2Z^{3/2})$」。第三角在 $s+t<\pi$ 时是 $\pi-s-t$，
在 $s+t>\pi$ 时是 $s+t-\pi$，两种情形的余弦都是 $-\cos(s+t)$。 -/
theorem stationary_neg_cos_eq {s t : ℝ} (h : IsInteriorStationaryG s t) :
    -Real.cos (s + t) =
      ((2 * aConst * |Real.sin (s + t)|) ^ 2 + ((2 * aConst * |Real.sin (s + t)|) ^ 2) ^ 2 - 1) /
        (2 * (2 * aConst * |Real.sin (s + t)|) ^ 2 * (2 * aConst * |Real.sin (s + t)|)) := by
  obtain ⟨e1, e2, e3, e4⟩ := stationary_sin_eq h
  have hs0 : 0 < s := h.1.1
  have hsπ : s < π := h.1.2
  have ht0 : 0 < t := h.2.1.1
  have htπ : t < π := h.2.1.2
  have hst : s + t ≠ π := h.2.2.1
  have hsp : Real.sin (s + t) ≠ 0 := s5b_sin_add_ne_zero hs0 hsπ ht0 htπ hst
  obtain ⟨x, hxdef⟩ : ∃ x, |Real.sin (s + t)| = x := ⟨_, rfl⟩
  have hx : 0 < x := by rw [← hxdef]; exact abs_pos.mpr hsp
  rw [hxdef] at e3 e4 ⊢
  have law := s5b_law_sq s t
  rw [e3, e4] at law
  have hsq : Real.sin (s + t) ^ 2 = x ^ 2 := by rw [← hxdef, sq_abs]
  rw [hsq] at law
  have hB : 0 < 2 * aConst * x := mul_pos (mul_pos two_pos s5b_aConst_pos) hx
  have key : x ^ 2 * (1 - ((2 * aConst * x) ^ 2 + ((2 * aConst * x) ^ 2) ^ 2 +
      2 * (2 * aConst * x) ^ 3 * Real.cos (s + t))) = 0 := by
    linear_combination law
  have hk := (mul_eq_zero.mp key).resolve_left (pow_ne_zero 2 hx.ne')
  have hden : 2 * (2 * aConst * x) ^ 2 * (2 * aConst * x) ≠ 0 :=
    (mul_pos (mul_pos two_pos (pow_pos hB 2)) hB).ne'
  rw [eq_div_iff hden]
  linear_combination hk

/-- 四次式 $(1+a^{-2})Z^4-2Z^3-Z^2-2Z+1$（第 374 行；第 577 行写作 $1+e^{-2u}$，同一个数）。 -/
noncomputable def quarticZ (Z : ℝ) : ℝ :=
  (1 + aConst⁻¹ ^ 2) * Z ^ 4 - 2 * Z ^ 3 - Z ^ 2 - 2 * Z + 1

/-- 同一个四次式作为多项式，供 Descartes 符号法则（Mathlib `Polynomial.roots_countP_pos_le_signVariations`）使用。 -/
noncomputable def quarticPoly : ℝ[X] :=
  C (1 + aConst⁻¹ ^ 2) * X ^ 4 - C 2 * X ^ 3 - X ^ 2 - C 2 * X + 1

/-- `quarticPoly` 在 $Z$ 处的值就是 `quarticZ Z`。 -/
theorem eval_quarticPoly (Z : ℝ) : quarticPoly.eval Z = quarticZ Z := by
  simp [quarticPoly, quarticZ]

/-- 第 371 至 374 行：「其正弦为 $x=\sqrt Z/(2a)$。由正余弦平方和为 $1$ 消去分母，得四次方程」。 -/
theorem stationary_quartic {s t : ℝ} (h : IsInteriorStationaryG s t) :
    quarticZ ((2 * aConst * |Real.sin (s + t)|) ^ 2) = 0 := by
  have hs0 : 0 < s := h.1.1
  have hsπ : s < π := h.1.2
  have ht0 : 0 < t := h.2.1.1
  have htπ : t < π := h.2.1.2
  have hst : s + t ≠ π := h.2.2.1
  have hsp : Real.sin (s + t) ≠ 0 := s5b_sin_add_ne_zero hs0 hsπ ht0 htπ hst
  have hc := stationary_neg_cos_eq h
  obtain ⟨x, hxdef⟩ : ∃ x, |Real.sin (s + t)| = x := ⟨_, rfl⟩
  have hx : 0 < x := by rw [← hxdef]; exact abs_pos.mpr hsp
  rw [hxdef] at hc ⊢
  have hsq : Real.sin (s + t) ^ 2 = x ^ 2 := by rw [← hxdef, sq_abs]
  have hcs : Real.cos (s + t) ^ 2 = 1 - x ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (s + t)]
  have hB : 0 < 2 * aConst * x := mul_pos (mul_pos two_pos s5b_aConst_pos) hx
  have hden : 2 * (2 * aConst * x) ^ 2 * (2 * aConst * x) ≠ 0 :=
    (mul_pos (mul_pos two_pos (pow_pos hB 2)) hB).ne'
  have hc2 : Real.cos (s + t) * (2 * (2 * aConst * x) ^ 3) =
      -((2 * aConst * x) ^ 2 + ((2 * aConst * x) ^ 2) ^ 2 - 1) := by
    rw [eq_div_iff hden] at hc
    linear_combination (-1 : ℝ) * hc
  have hc3 : Real.cos (s + t) ^ 2 * (4 * (2 * aConst * x) ^ 6) =
      ((2 * aConst * x) ^ 2 + ((2 * aConst * x) ^ 2) ^ 2 - 1) ^ 2 := by
    linear_combination (Real.cos (s + t) * (2 * (2 * aConst * x) ^ 3) -
      ((2 * aConst * x) ^ 2 + ((2 * aConst * x) ^ 2) ^ 2 - 1)) * hc2
  rw [hcs] at hc3
  have hai : aConst * aConst⁻¹ = 1 := mul_inv_cancel₀ s5b_aConst_pos.ne'
  have hx2 : 4 * x ^ 2 = (2 * aConst * x) ^ 2 * aConst⁻¹ ^ 2 := by
    linear_combination (-4 * x ^ 2 * (aConst * aConst⁻¹ + 1)) * hai
  unfold quarticZ
  linear_combination (-1 : ℝ) * hc3 + (-(2 * aConst * x) ^ 6) * hx2

/-- 第 377 行：「按降幂排列系数仅有两次变号」。 -/
theorem signVariations_quarticPoly : quarticPoly.signVariations = 2 := by
  have hc4 : (0 : ℝ) < 1 + aConst⁻¹ ^ 2 := by positivity
  have hdeg : quarticPoly.natDegree = 4 := by
    unfold quarticPoly
    compute_degree!
    all_goals exact (by positivity : (0 : ℝ) < 1 + (aConst ^ 2)⁻¹).ne'
  have hne : quarticPoly ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have c4 : quarticPoly.coeff 4 = 1 + aConst⁻¹ ^ 2 := by
    simp only [quarticPoly, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
    try norm_num
  have c3 : quarticPoly.coeff 3 = -2 := by
    simp only [quarticPoly, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
    try norm_num
  have c2 : quarticPoly.coeff 2 = -1 := by
    simp only [quarticPoly, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
    try norm_num
  have c1 : quarticPoly.coeff 1 = -2 := by
    simp only [quarticPoly, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
    try norm_num
  have c0 : quarticPoly.coeff 0 = 1 := by
    simp only [quarticPoly, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
    try norm_num
  have hcl : quarticPoly.coeffList = [1 + aConst⁻¹ ^ 2, -2, -1, -2, 1] := by
    rw [Polynomial.coeffList_of_ne_zero hne, hdeg]
    simp [List.range_succ, c4, c3, c2, c1, c0]
  unfold Polynomial.signVariations
  rw [hcl]
  have hmap : ([1 + aConst⁻¹ ^ 2, -2, -1, -2, 1] : List ℝ).map SignType.sign =
      ([1, -1, -1, -1, 1] : List ℤ).map SignType.sign := by
    have hs1 : SignType.sign (1 + aConst⁻¹ ^ 2) = 1 := sign_pos hc4
    have hs2 : SignType.sign (-2 : ℝ) = -1 := sign_neg (by norm_num)
    have hs3 : SignType.sign (-1 : ℝ) = -1 := sign_neg (by norm_num)
    have hz1 : SignType.sign (1 : ℤ) = 1 := sign_pos (by norm_num)
    have hz2 : SignType.sign (-1 : ℤ) = -1 := sign_neg (by norm_num)
    have hr1 : SignType.sign (1 : ℝ) = 1 := sign_pos one_pos
    simp only [List.map_cons, List.map_nil, hs1, hs2, hs3, hr1, hz1, hz2]
  rw [List.signVariations_congr hmap]
  decide

/-- 第 377 行：「故正根至多两个」（Descartes 符号法则，按重数计）。 -/
theorem quarticPoly_pos_roots_le : quarticPoly.roots.countP (0 < ·) ≤ 2 := by
  have h := Polynomial.roots_countP_pos_le_signVariations quarticPoly
  rw [signVariations_quarticPoly] at h
  exact h

/-- 第 377、387 至 390 行：「下表所列两不相交区间两端异号」。四个端点处的符号：
$Z=0.38637$ 处为正、$0.38639$ 处为负、$1.79172$ 处为负、$1.79174$ 处为正（值约为 $2.6\times10^{-5}$、
$-4.0\times10^{-5}$、$-1.4\times10^{-4}$、$1.4\times10^{-4}$）。 -/
theorem quarticZ_endpoint_signs :
    0 < quarticZ (38637 / 100000) ∧ quarticZ (38639 / 100000) < 0 ∧
      quarticZ (179172 / 100000) < 0 ∧ 0 < quarticZ (179174 / 100000) := by
  have h := s5c_exp_u_bounds
  unfold quarticZ
  exact s5c_quartic_signs_of_bounds (a := aConst) h.1 h.2

/-- 辅助：端点异号的连续函数在开区间内有零点（介值定理）。 -/
theorem s5b_quarticZ_root_of_sign_change {a b : ℝ} (hab : a ≤ b)
    (hsign : (0 < quarticZ a ∧ quarticZ b < 0) ∨ (quarticZ a < 0 ∧ 0 < quarticZ b)) :
    ∃ c ∈ Ioo a b, quarticZ c = 0 := by
  have hcont : Continuous quarticZ := by
    unfold quarticZ
    fun_prop
  rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hm : (0 : ℝ) ∈ Ioo (quarticZ b) (quarticZ a) := ⟨h2, h1⟩
    obtain ⟨c, hc, hcq⟩ := intermediate_value_Ioo' hab hcont.continuousOn hm
    exact ⟨c, hc, hcq⟩
  · have hm : (0 : ℝ) ∈ Ioo (quarticZ a) (quarticZ b) := ⟨h1, h2⟩
    obtain ⟨c, hc, hcq⟩ := intermediate_value_Ioo hab hcont.continuousOn hm
    exact ⟨c, hc, hcq⟩

/-- 辅助：两个区间各有一个根（由 `quarticZ_endpoint_signs` 的端点异号与介值定理）。 -/
theorem s5b_quarticZ_endpoint_roots :
    (∃ c ∈ Ioo (38637 / 100000 : ℝ) (38639 / 100000), quarticZ c = 0) ∧
      (∃ c ∈ Ioo (179172 / 100000 : ℝ) (179174 / 100000), quarticZ c = 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := quarticZ_endpoint_signs
  exact ⟨s5b_quarticZ_root_of_sign_change (by norm_num) (Or.inl ⟨h1, h2⟩),
    s5b_quarticZ_root_of_sign_change (by norm_num) (Or.inr ⟨h3, h4⟩)⟩

/-- 辅助：四次式不可能有三个两两不同的正根（Descartes 给出至多两个正根，按重数计）。 -/
theorem s5b_no_three_pos_roots {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (pa : 0 < a) (pb : 0 < b) (pc : 0 < c)
    (qa : quarticZ a = 0) (qb : quarticZ b = 0) (qc : quarticZ c = 0) : False := by
  have hne : quarticPoly ≠ 0 := by
    intro h0
    have h1 := eval_quarticPoly 0
    rw [h0, Polynomial.eval_zero] at h1
    simp [quarticZ] at h1
  have mem : ∀ r : ℝ, quarticZ r = 0 → r ∈ quarticPoly.roots := by
    intro r hr
    rw [Polynomial.mem_roots hne]
    show quarticPoly.eval r = 0
    rw [eval_quarticPoly]
    exact hr
  have hS : ({a, b, c} : Finset ℝ) ⊆ (quarticPoly.roots.filter (fun x => 0 < x)).toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Multiset.mem_filter]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨mem _ qa, pa⟩
    · exact ⟨mem _ qb, pb⟩
    · exact ⟨mem _ qc, pc⟩
  have hcard : ({a, b, c} : Finset ℝ).card = 3 :=
    Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
  have h1 := Finset.card_le_card hS
  rw [hcard] at h1
  have h2 : (quarticPoly.roots.filter (fun x => 0 < x)).toFinset.card ≤
      quarticPoly.roots.countP (fun x => 0 < x) := by
    rw [Multiset.countP_eq_card_filter]
    exact Multiset.toFinset_card_le _
  have h3 := quarticPoly_pos_roots_le
  omega

/-- 第 377 行：「从而囊括全部正根」。每个正根落在两个区间之一。 -/
theorem quarticZ_pos_root_mem {Z : ℝ} (hZ : 0 < Z) (h : quarticZ Z = 0) :
    Z ∈ Ioo (38637 / 100000) (38639 / 100000) ∨ Z ∈ Ioo (179172 / 100000) (179174 / 100000) := by
  obtain ⟨⟨r1, hr1, hq1⟩, ⟨r2, hr2, hq2⟩⟩ := s5b_quarticZ_endpoint_roots
  by_contra hcon
  have hn1 : Z ∉ Ioo (38637 / 100000 : ℝ) (38639 / 100000) := fun hh => hcon (Or.inl hh)
  have hn2 : Z ∉ Ioo (179172 / 100000 : ℝ) (179174 / 100000) := fun hh => hcon (Or.inr hh)
  have hr1pos : 0 < r1 := lt_trans (by norm_num) hr1.1
  have hr2pos : 0 < r2 := lt_trans (by norm_num) hr2.1
  have hr12 : r1 ≠ r2 := fun e => by linarith [hr1.2, hr2.1]
  have hZr1 : Z ≠ r1 := fun e => hn1 (by rw [e]; exact hr1)
  have hZr2 : Z ≠ r2 := fun e => hn2 (by rw [e]; exact hr2)
  exact s5b_no_three_pos_roots hZr1 hZr2 hr12 hZ hr1pos hr2pos h hq1 hq2

/-- 两个区间里各恰有一个根（介值定理给存在，`quarticPoly_pos_roots_le` 给唯一）。 -/
theorem quarticZ_root_unique :
    (∃! Z, Z ∈ Ioo (38637 / 100000 : ℝ) (38639 / 100000) ∧ quarticZ Z = 0) ∧
      (∃! Z, Z ∈ Ioo (179172 / 100000 : ℝ) (179174 / 100000) ∧ quarticZ Z = 0) := by
  obtain ⟨⟨r1, hr1, hq1⟩, ⟨r2, hr2, hq2⟩⟩ := s5b_quarticZ_endpoint_roots
  have hr1pos : 0 < r1 := lt_trans (by norm_num) hr1.1
  have hr2pos : 0 < r2 := lt_trans (by norm_num) hr2.1
  have hr12 : r1 ≠ r2 := fun e => by linarith [hr1.2, hr2.1]
  constructor
  · refine ⟨r1, ⟨hr1, hq1⟩, fun y hy => ?_⟩
    obtain ⟨hy1, hyq⟩ := hy
    by_contra hne'
    have hyr2 : y ≠ r2 := fun e => by linarith [hy1.2, hr2.1]
    have hypos : 0 < y := lt_trans (by norm_num) hy1.1
    exact s5b_no_three_pos_roots hne' hyr2 hr12 hypos hr1pos hr2pos hyq hq1 hq2
  · refine ⟨r2, ⟨hr2, hq2⟩, fun y hy => ?_⟩
    obtain ⟨hy2, hyq⟩ := hy
    by_contra hne'
    have hyr1 : y ≠ r1 := fun e => by linarith [hr1.2, hy2.1]
    have hypos : 0 < y := lt_trans (by norm_num) hy2.1
    exact s5b_no_three_pos_roots hne' hyr1 (Ne.symm hr12) hypos hr2pos hr1pos hyq hq2 hq1

/-- $s_0=\arccos\frac{Z^2+1-Z}{2Z}$（第 380 行）。 -/
noncomputable def s0Of (Z : ℝ) : ℝ :=
  Real.arccos ((Z ^ 2 + 1 - Z) / (2 * Z))

/-- $t_0=\arccos\frac{Z+1-Z^2}{2\sqrt Z}$（第 380 行）。 -/
noncomputable def t0Of (Z : ℝ) : ℝ :=
  Real.arccos ((Z + 1 - Z ^ 2) / (2 * Real.sqrt Z))

/-- 第 383 行：「补角点 $G(\pi-s_0,\pi-t_0)=\pi u-G(s_0,t_0)$」，对一切 $s,t$ 成立。 -/
theorem GFn_pi_sub_pi_sub (s t : ℝ) : GFn (π - s) (π - t) = π * uConst - GFn s t := by
  have h3 : lobachevsky (π - s + (π - t)) = -lobachevsky (s + t) := by
    rw [show π - s + (π - t) = -(s + t) + π + π by ring, lobachevsky_add_pi, lobachevsky_add_pi,
      lobachevsky_neg]
  unfold GFn
  rw [lobachevsky_pi_sub_neg s, lobachevsky_pi_sub_neg t, h3]
  ring

/-- 第 383 行：「内部驻点取值只能是 $G(s_0,t_0)$ 或其补角点」。$s+t<\pi$ 时是 $(s_0,t_0)$，$s+t>\pi$ 时是补角点，
$Z=B^2$ 是四次方程的正根。 -/
theorem stationary_eq_s0_t0 {s t : ℝ} (h : IsInteriorStationaryG s t) :
    ∃ Z, 0 < Z ∧ quarticZ Z = 0 ∧
      ((s + t < π ∧ s = s0Of Z ∧ t = t0Of Z) ∨ (π < s + t ∧ s = π - s0Of Z ∧ t = π - t0Of Z)) := by
  have hs0 : 0 < s := h.1.1
  have hsπ : s < π := h.1.2
  have ht0 : 0 < t := h.2.1.1
  have htπ : t < π := h.2.1.2
  have hst : s + t ≠ π := h.2.2.1
  have hsp : Real.sin (s + t) ≠ 0 := s5b_sin_add_ne_zero hs0 hsπ ht0 htπ hst
  obtain ⟨e1, e2, e3, e4⟩ := stationary_sin_eq h
  have hZ := stationary_quartic h
  obtain ⟨x, hxdef⟩ : ∃ x, |Real.sin (s + t)| = x := ⟨_, rfl⟩
  have hx : 0 < x := by rw [← hxdef]; exact abs_pos.mpr hsp
  rw [hxdef] at e3 e4 hZ
  have hB : 0 < 2 * aConst * x := mul_pos (mul_pos two_pos s5b_aConst_pos) hx
  have hZpos : 0 < (2 * aConst * x) ^ 2 := pow_pos hB 2
  have hsqrt : Real.sqrt ((2 * aConst * x) ^ 2) = 2 * aConst * x := Real.sqrt_sq hB.le
  refine ⟨(2 * aConst * x) ^ 2, hZpos, hZ, ?_⟩
  rcases lt_or_gt_of_ne hst with hlt | hgt
  · have hQ : Real.sin (s + t) = x := by
      rw [← hxdef]
      exact (abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) hlt)).symm
    have hlaw_s := s5b_law_cos_s s t
    rw [e3, e4, hQ] at hlaw_s
    have hcs_key : x ^ 2 * (Real.cos s * (2 * (2 * aConst * x) ^ 2) -
        (((2 * aConst * x) ^ 2) ^ 2 + 1 - (2 * aConst * x) ^ 2)) = 0 := by
      linear_combination hlaw_s
    have hcs : Real.cos s = (((2 * aConst * x) ^ 2) ^ 2 + 1 - (2 * aConst * x) ^ 2) /
        (2 * (2 * aConst * x) ^ 2) := by
      rw [eq_div_iff (mul_pos two_pos hZpos).ne']
      have := (mul_eq_zero.mp hcs_key).resolve_left (pow_ne_zero 2 hx.ne')
      linarith
    have hlaw_t := s5b_law_cos_t s t
    rw [e3, e4, hQ] at hlaw_t
    have hct_key : x ^ 2 * (Real.cos t * (2 * (2 * aConst * x)) -
        ((2 * aConst * x) ^ 2 + 1 - ((2 * aConst * x) ^ 2) ^ 2)) = 0 := by
      linear_combination hlaw_t
    have hct : Real.cos t = ((2 * aConst * x) ^ 2 + 1 - ((2 * aConst * x) ^ 2) ^ 2) /
        (2 * (2 * aConst * x)) := by
      rw [eq_div_iff (mul_pos two_pos hB).ne']
      have := (mul_eq_zero.mp hct_key).resolve_left (pow_ne_zero 2 hx.ne')
      linarith
    refine Or.inl ⟨hlt, ?_, ?_⟩
    · have h0 : s0Of ((2 * aConst * x) ^ 2) = s := by
        unfold s0Of
        rw [← hcs]
        exact Real.arccos_cos hs0.le hsπ.le
      exact h0.symm
    · have h0 : t0Of ((2 * aConst * x) ^ 2) = t := by
        unfold t0Of
        rw [hsqrt, ← hct]
        exact Real.arccos_cos ht0.le htπ.le
      exact h0.symm
  · have hneg : Real.sin (s + t) < 0 := by
      have h' := Real.sin_pos_of_pos_of_lt_pi (x := s + t - π) (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at h'
      linarith
    have hQ : Real.sin (s + t) = -x := by
      have h1 : |Real.sin (s + t)| = -Real.sin (s + t) := abs_of_neg hneg
      rw [hxdef] at h1
      linarith
    have hlaw_s := s5b_law_cos_s s t
    rw [e3, e4, hQ] at hlaw_s
    have hcs_pi : Real.cos (π - s) = (((2 * aConst * x) ^ 2) ^ 2 + 1 - (2 * aConst * x) ^ 2) /
        (2 * (2 * aConst * x) ^ 2) := by
      rw [Real.cos_pi_sub, eq_div_iff (mul_pos two_pos hZpos).ne']
      have hk : x ^ 2 * (-Real.cos s * (2 * (2 * aConst * x) ^ 2) -
          (((2 * aConst * x) ^ 2) ^ 2 + 1 - (2 * aConst * x) ^ 2)) = 0 := by
        linear_combination hlaw_s
      have := (mul_eq_zero.mp hk).resolve_left (pow_ne_zero 2 hx.ne')
      linarith
    have hlaw_t := s5b_law_cos_t s t
    rw [e3, e4, hQ] at hlaw_t
    have hct_pi : Real.cos (π - t) = ((2 * aConst * x) ^ 2 + 1 - ((2 * aConst * x) ^ 2) ^ 2) /
        (2 * (2 * aConst * x)) := by
      rw [Real.cos_pi_sub, eq_div_iff (mul_pos two_pos hB).ne']
      have hk : x ^ 2 * (-Real.cos t * (2 * (2 * aConst * x)) -
          ((2 * aConst * x) ^ 2 + 1 - ((2 * aConst * x) ^ 2) ^ 2)) = 0 := by
        linear_combination hlaw_t
      have := (mul_eq_zero.mp hk).resolve_left (pow_ne_zero 2 hx.ne')
      linarith
    refine Or.inr ⟨hgt, ?_, ?_⟩
    · have h0 : s0Of ((2 * aConst * x) ^ 2) = π - s := by
        unfold s0Of
        rw [← hcs_pi]
        exact Real.arccos_cos (by linarith) (by linarith)
      linarith
    · have h0 : t0Of ((2 * aConst * x) ^ 2) = π - t := by
        unfold t0Of
        rw [hsqrt, ← hct_pi]
        exact Real.arccos_cos (by linarith) (by linarith)
      linarith

/-! ### 辅助：一元函数的单调比较、余切与第 402 行的分式（供 Boundary、Strip、Band 共用） -/

/-- 辅助：闭区间上连续、开区间内导数非负，则 $f(a)\le f(b)$（中值定理）。 -/
theorem s5b_le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (h : ∀ x ∈ Ioo a b, 0 ≤ f' x) : f a ≤ f b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  obtain ⟨c, hc', hceq⟩ := exists_hasDerivAt_eq_slope f f' hlt hc hd
  have h1 := h c hc'
  rw [hceq, le_div_iff₀ (by linarith), zero_mul] at h1
  linarith

/-- 辅助：闭区间上连续、开区间内导数非正，则 $f(b)\le f(a)$。 -/
theorem s5b_le_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (h : ∀ x ∈ Ioo a b, f' x ≤ 0) : f b ≤ f a := by
  have := s5b_le_of_hasDerivAt_nonneg (f := fun x => -f x) (f' := fun x => -f' x) hab hc.neg
    (fun x hx => (hd x hx).neg) (fun x hx => by linarith [h x hx])
  linarith

/-- 辅助：同 `s5b_le_of_hasDerivAt_nonpos`，但允许开区间内一点 $p$ 处不可导（$f$ 在 $p$ 处仍连续）。 -/
theorem s5b_le_of_hasDerivAt_nonpos_off {f f' : ℝ → ℝ} {a b p : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, x ≠ p → HasDerivAt f (f' x) x)
    (h : ∀ x ∈ Ioo a b, x ≠ p → f' x ≤ 0) : f b ≤ f a := by
  by_cases hp : p ∈ Ioo a b
  · have h1 : f p ≤ f a :=
      s5b_le_of_hasDerivAt_nonpos hp.1.le (hc.mono (Icc_subset_Icc le_rfl hp.2.le))
        (fun x hx => hd x ⟨hx.1, hx.2.trans hp.2⟩ hx.2.ne)
        (fun x hx => h x ⟨hx.1, hx.2.trans hp.2⟩ hx.2.ne)
    have h2 : f b ≤ f p :=
      s5b_le_of_hasDerivAt_nonpos hp.2.le (hc.mono (Icc_subset_Icc hp.1.le le_rfl))
        (fun x hx => hd x ⟨hp.1.trans hx.1, hx.2⟩ hx.1.ne')
        (fun x hx => h x ⟨hp.1.trans hx.1, hx.2⟩ hx.1.ne')
    linarith
  · exact s5b_le_of_hasDerivAt_nonpos hab hc (fun x hx => hd x hx (fun e => hp (e ▸ hx)))
      (fun x hx => h x hx (fun e => hp (e ▸ hx)))

/-- 辅助：闭区间上连续、开区间内导数为正，则 $f(a)<f(b)$。 -/
theorem s5b_lt_of_hasDerivAt_pos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (h : ∀ x ∈ Ioo a b, 0 < f' x) : f a < f b := by
  obtain ⟨c, hc', hceq⟩ := exists_hasDerivAt_eq_slope f f' hab hc hd
  have h1 := h c hc'
  rw [hceq, lt_div_iff₀ (by linarith), zero_mul] at h1
  linarith

/-- 辅助：闭区间上连续、开区间内导数为负，则 $f(b)<f(a)$。 -/
theorem s5b_lt_of_hasDerivAt_neg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (h : ∀ x ∈ Ioo a b, f' x < 0) : f b < f a := by
  have := s5b_lt_of_hasDerivAt_pos (f := fun x => -f x) (f' := fun x => -f' x) hab hc.neg
    (fun x hx => (hd x hx).neg) (fun x hx => by linarith [h x hx])
  linarith

/-- 辅助：右侧 $(v,b)$ 内处处 $f(v)<f(v')$ 时，$v$ 不是 $f$ 的局部极大点。 -/
theorem s5b_not_isLocalMax_of_lt_right {f : ℝ → ℝ} {v b : ℝ} (hvb : v < b)
    (h : ∀ v' ∈ Ioo v b, f v < f v') : ¬ IsLocalMax f v := by
  intro hmax
  have hmax' : ∀ᶠ y in nhds v, f y ≤ f v := hmax
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hmax'
  have hη : 0 < min ε (b - v) / 2 := half_pos (lt_min hε (by linarith))
  have hdist : dist (v + min ε (b - v) / 2) v < ε := by
    rw [Real.dist_eq, show v + min ε (b - v) / 2 - v = min ε (b - v) / 2 by ring, abs_of_pos hη]
    linarith [min_le_left ε (b - v)]
  have h1 := hball hdist
  have h2 := h (v + min ε (b - v) / 2) ⟨by linarith, by linarith [min_le_right ε (b - v)]⟩
  linarith

/-- 辅助：$\sin v>0$ 时 $\sqrt{1+\cot^2v}=1/\sin v$。 -/
theorem s5b_sqrt_one_add_cot_sq {v : ℝ} (hv : 0 < Real.sin v) :
    Real.sqrt (1 + Real.cot v ^ 2) = (Real.sin v)⁻¹ := by
  have h : 1 + Real.cot v ^ 2 = ((Real.sin v)⁻¹) ^ 2 := by
    rw [Real.cot_eq_cos_div_sin]
    field_simp
    exact Real.sin_sq_add_cos_sq v
  rw [h, Real.sqrt_sq (inv_nonneg.mpr hv.le)]

/-- 辅助：$\sin v\ne0$ 时 $\cos t+\cot v\sin t=\sin(v+t)/\sin v$。 -/
theorem s5b_cos_add_cot_mul_sin {v t : ℝ} (hv : Real.sin v ≠ 0) :
    Real.cos t + Real.cot v * Real.sin t = Real.sin (v + t) / Real.sin v := by
  rw [Real.cot_eq_cos_div_sin, Real.sin_add]
  field_simp

/-- 辅助：余切在 $(0,\pi)$ 上严格递减。 -/
theorem s5b_cot_lt_cot {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < π) :
    Real.cot y < Real.cot x := by
  have sx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx (by linarith)
  have sy : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi (by linarith) hy
  have key : Real.cot x - Real.cot y = Real.sin (y - x) / (Real.sin x * Real.sin y) := by
    rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.sin_sub]
    field_simp
  have h1 : 0 < Real.sin (y - x) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h2 : 0 < Real.sin (y - x) / (Real.sin x * Real.sin y) := div_pos h1 (mul_pos sx sy)
  linarith

/-- 辅助：$\cot(\pi-t)=-\cot t$。 -/
theorem s5b_cot_pi_sub (t : ℝ) : Real.cot (π - t) = -Real.cot t := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub, neg_div]

/-- 辅助：$\log\frac{2a\sin^2(s+t)}{\sin s}=-\log\lvert2\sin s\rvert+2\log\lvert2\sin(s+t)\rvert+u$，前提 $\sin s>0$、$\sin(s+t)\ne0$。 -/
theorem s5b_log_bFn_form {s t : ℝ} (hs : 0 < Real.sin s) (hst : Real.sin (s + t) ≠ 0) :
    Real.log (2 * aConst * Real.sin (s + t) ^ 2 / Real.sin s) =
      -Real.log |2 * Real.sin s| + 2 * Real.log |2 * Real.sin (s + t)| + uConst := by
  have ha0 := s5b_aConst_pos
  have hA : Real.log aConst = uConst := Real.log_exp _
  have hsq : Real.sin (s + t) ^ 2 ≠ 0 := pow_ne_zero 2 hst
  rw [Real.log_div (mul_ne_zero (mul_ne_zero two_ne_zero ha0.ne') hsq) hs.ne',
    Real.log_mul (mul_ne_zero two_ne_zero ha0.ne') hsq, Real.log_mul two_ne_zero ha0.ne', hA,
    Real.log_pow, Real.log_abs, Real.log_abs, Real.log_mul two_ne_zero hs.ne',
    Real.log_mul two_ne_zero hst]
  push_cast
  ring

/-- 辅助：第 402 行分式 $\lvert c+dy\rvert^m/\sqrt{1+y^2}^{\,m-1}$ 恒非负，$c+dy\ne0$ 时为正。 -/
theorem s5b_ratio_pos {c d : ℝ} {m : ℕ} {y : ℝ} (hy : c + d * y ≠ 0) :
    0 < |c + d * y| ^ m / Real.sqrt (1 + y ^ 2) ^ (m - 1) := by
  have h1 : 0 < Real.sqrt (1 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
  exact div_pos (pow_pos (abs_pos.mpr hy) m) (pow_pos h1 _)

/-- 辅助：第 402 行，分式 $\lvert c+dy\rvert^m/\sqrt{1+y^2}^{\,m-1}$（$d>0$，$X=c/d$）在 $c+dy\ne0$ 处的对数导数为
$[y^2-(m-1)Xy+m]/[(X+y)(1+y^2)]$。 -/
theorem s5b_hasDerivAt_log_ratio {c d : ℝ} (hd : 0 < d) {m : ℕ} (hm : 1 ≤ m) {y : ℝ}
    (hy : c + d * y ≠ 0) :
    HasDerivAt (fun y' => Real.log (|c + d * y'| ^ m / Real.sqrt (1 + y' ^ 2) ^ (m - 1)))
      ((y ^ 2 - ((m : ℝ) - 1) * (c / d) * y + m) / ((c / d + y) * (1 + y ^ 2))) y := by
  have hcont : Continuous (fun y' : ℝ => c + d * y') := by fun_prop
  have hev : (fun y' => Real.log (|c + d * y'| ^ m / Real.sqrt (1 + y' ^ 2) ^ (m - 1))) =ᶠ[nhds y]
      (fun y' => (m : ℝ) * Real.log (c + d * y') - ((m : ℝ) - 1) / 2 * Real.log (1 + y' ^ 2)) := by
    filter_upwards [hcont.continuousAt.eventually_ne hy] with y' hy'
    have h1 : 0 < 1 + y' ^ 2 := by positivity
    have hsq : 0 < Real.sqrt (1 + y' ^ 2) := Real.sqrt_pos.mpr h1
    rw [Real.log_div (pow_ne_zero _ (abs_ne_zero.mpr hy')) (pow_ne_zero _ hsq.ne'),
      Real.log_pow, Real.log_pow, Real.log_abs, Real.log_sqrt h1.le, Nat.cast_sub hm, Nat.cast_one]
    ring
  have hA : HasDerivAt (fun y' => c + d * y') d y := by
    simpa using ((hasDerivAt_id y).const_mul d).const_add c
  have hB : HasDerivAt (fun y' => 1 + y' ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add 1
  have h1 : 0 < 1 + y ^ 2 := by positivity
  have hD := ((hA.log hy).const_mul (m : ℝ)).sub ((hB.log h1.ne').const_mul (((m : ℝ) - 1) / 2))
  refine (hD.congr_of_eventuallyEq hev).congr_deriv ?_
  have hX : c / d + y = (c + d * y) / d := by field_simp
  rw [hX]
  field_simp
  ring

/-- 辅助：$y_1<y_2$ 都在 $-X$ 右侧（$X=c/d$）、分子二次式在 $[y_1,y_2]$ 上为正时，分式严格递增。 -/
theorem s5b_ratio_lt_right {c d : ℝ} (hd : 0 < d) {m : ℕ} (hm : 1 ≤ m) {y1 y2 : ℝ} (h12 : y1 < y2)
    (hX : -(c / d) < y1)
    (hnum : ∀ y ∈ Icc y1 y2, 0 < y ^ 2 - ((m : ℝ) - 1) * (c / d) * y + m) :
    |c + d * y1| ^ m / Real.sqrt (1 + y1 ^ 2) ^ (m - 1) <
      |c + d * y2| ^ m / Real.sqrt (1 + y2 ^ 2) ^ (m - 1) := by
  have hne : ∀ y, -(c / d) < y → c + d * y ≠ 0 := by
    intro y hy
    have h0 : 0 < c / d + y := by linarith
    have he : c + d * y = d * (c / d + y) := by field_simp
    rw [he]
    exact (mul_pos hd h0).ne'
  have hder : ∀ y ∈ Icc y1 y2, HasDerivAt
      (fun y' => Real.log (|c + d * y'| ^ m / Real.sqrt (1 + y' ^ 2) ^ (m - 1)))
      ((y ^ 2 - ((m : ℝ) - 1) * (c / d) * y + m) / ((c / d + y) * (1 + y ^ 2))) y :=
    fun y hy => s5b_hasDerivAt_log_ratio hd hm (hne y (by linarith [hy.1]))
  have hlog := s5b_lt_of_hasDerivAt_pos h12
    (fun y hy => (hder y hy).continuousAt.continuousWithinAt)
    (fun y hy => hder y (Ioo_subset_Icc_self hy))
    (fun y hy => by
      have h1 := hnum y (Ioo_subset_Icc_self hy)
      have h2 : 0 < c / d + y := by linarith [hy.1]
      exact div_pos h1 (mul_pos h2 (by positivity)))
  exact (Real.log_lt_log_iff (s5b_ratio_pos (hne _ hX)) (s5b_ratio_pos (hne _ (by linarith)))).mp hlog

/-- 辅助：$y_1<y_2$ 都在 $-X$ 左侧、分子二次式在 $[y_1,y_2]$ 上为正时，分式严格递减。 -/
theorem s5b_ratio_lt_left {c d : ℝ} (hd : 0 < d) {m : ℕ} (hm : 1 ≤ m) {y1 y2 : ℝ} (h12 : y1 < y2)
    (hX : y2 < -(c / d))
    (hnum : ∀ y ∈ Icc y1 y2, 0 < y ^ 2 - ((m : ℝ) - 1) * (c / d) * y + m) :
    |c + d * y2| ^ m / Real.sqrt (1 + y2 ^ 2) ^ (m - 1) <
      |c + d * y1| ^ m / Real.sqrt (1 + y1 ^ 2) ^ (m - 1) := by
  have hne : ∀ y, y < -(c / d) → c + d * y ≠ 0 := by
    intro y hy
    have h0 : c / d + y < 0 := by linarith
    have he : c + d * y = d * (c / d + y) := by field_simp
    rw [he]
    exact (mul_neg_of_pos_of_neg hd h0).ne
  have hder : ∀ y ∈ Icc y1 y2, HasDerivAt
      (fun y' => Real.log (|c + d * y'| ^ m / Real.sqrt (1 + y' ^ 2) ^ (m - 1)))
      ((y ^ 2 - ((m : ℝ) - 1) * (c / d) * y + m) / ((c / d + y) * (1 + y ^ 2))) y :=
    fun y hy => s5b_hasDerivAt_log_ratio hd hm (hne y (by linarith [hy.2]))
  have hlog := s5b_lt_of_hasDerivAt_neg h12
    (fun y hy => (hder y hy).continuousAt.continuousWithinAt)
    (fun y hy => hder y (Ioo_subset_Icc_self hy))
    (fun y hy => by
      have h1 := hnum y (Ioo_subset_Icc_self hy)
      have h2 : c / d + y < 0 := by linarith [hy.2]
      exact div_neg_of_pos_of_neg h1 (mul_neg_of_neg_of_pos h2 (by positivity)))
  exact (Real.log_lt_log_iff (s5b_ratio_pos (hne _ hX)) (s5b_ratio_pos (hne _ (by linarith)))).mp hlog

end LinearVolumeBound
