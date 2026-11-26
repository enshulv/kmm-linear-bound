module

public import LinearVolumeBound.Section5Boundary

/-!
# 第 5 节：命题 5.1(3) 与 $S=4\pi$ 含大角分支（原稿第 413 至 439 行）
-/

@[expose] public section

namespace LinearVolumeBound

open Real Set Polynomial

/-- 辅助：$b(s,t)=b(t,s)$。 -/
theorem s5b_bFn_comm (s t : ℝ) : bFn s t = bFn t s := by
  unfold bFn
  rw [add_comm t s]
  ring

/-! ### 命题 5.1(3) 的证明：$b$ 关于 $s$ 的单峰性与表（第 413 至 420 行） -/

/-- 第 413 行：$\partial_sb=\log(2a\sin^2(s+t)/\sin s)$，符号同 $2a\sin^2(s+t)/\sin s-1$。 -/
theorem hasDerivAt_bFn_fst {s t : ℝ} (hs : s ∈ Ioo 0 π) (hst : Real.sin (s + t) ≠ 0) :
    HasDerivAt (fun s' => bFn s' t)
      (Real.log (2 * aConst * Real.sin (s + t) ^ 2 / Real.sin s)) s := by
  have hpos : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2
  exact (s5b_hasDerivAt_bFn_fst hpos.ne' hst).congr_deriv (s5b_log_bFn_form hpos hst).symm

/-- 第 413 行：「令 $y=\cot s$，……符号同 $2a(\cos t+y\sin t)^2/\sqrt{1+y^2}-1$」。 -/
theorem bFn_ratio_cot_form {s t : ℝ} (hs : s ∈ Ioo 0 π) :
    2 * aConst * Real.sin (s + t) ^ 2 / Real.sin s =
      2 * aConst * (Real.cos t + Real.cot s * Real.sin t) ^ 2 / Real.sqrt (1 + Real.cot s ^ 2) := by
  have hs' : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2
  rw [s5b_sqrt_one_add_cot_sq hs', s5b_cos_add_cot_mul_sin hs'.ne']
  field_simp

/-- 第 413 行：「当 $\cot^2t<8$ 时，前述对数导数分子 $y^2-y\cot t+2$ 恒正」。 -/
theorem cot_quadratic_pos {t : ℝ} (h8 : Real.cot t ^ 2 < 8) (y : ℝ) :
    0 < y ^ 2 - y * Real.cot t + 2 := by
  nlinarith [sq_nonneg (y - Real.cot t / 2)]

/-- 第 413 行：「故极大值仅可能取自 $s=\pi$ 或 $(0,\pi-t)$ 内的唯一驻点 $s_t$（满足 $2a\sin^2(s_t+t)=\sin s_t$；
$s=0$ 一侧导数为正）」。 -/
theorem bFn_le_max_of_cot_sq_lt {t : ℝ} (ht : t ∈ Ioo 0 π) (h8 : Real.cot t ^ 2 < 8) :
    ∃ st ∈ Ioo 0 (π - t), 2 * aConst * Real.sin (st + t) ^ 2 = Real.sin st ∧
      (∀ s' ∈ Ioo 0 (π - t), 2 * aConst * Real.sin (s' + t) ^ 2 = Real.sin s' → s' = st) ∧
      ∀ s ∈ Icc 0 π, bFn s t ≤ max (bFn π t) (bFn st t) := by
  have ha0 := s5b_aConst_pos
  have hπ := Real.pi_pos
  have hd : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hX : Real.cot t = Real.cos t / Real.sin t := Real.cot_eq_cos_div_sin _
  -- 分子 $y^2-y\cot t+2$ 恒正（`cot_quadratic_pos`）
  have hnum : ∀ y : ℝ,
      0 < y ^ 2 - (((2 : ℕ) : ℝ) - 1) * (Real.cos t / Real.sin t) * y + ((2 : ℕ) : ℝ) := by
    intro y
    rw [← hX]
    have := cot_quadratic_pos h8 y
    push_cast
    linarith
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ s, g s = 2 * aConst * Real.sin (s + t) ^ 2 / Real.sin s :=
    ⟨_, fun _ => rfl⟩
  have hform : ∀ s ∈ Ioo 0 π, g s = 2 * aConst *
      (|Real.cos t + Real.sin t * Real.cot s| ^ 2 / Real.sqrt (1 + Real.cot s ^ 2) ^ (2 - 1)) := by
    intro s hs
    rw [hg, bFn_ratio_cot_form hs, sq_abs, mul_comm (Real.sin t) (Real.cot s)]
    norm_num
    ring
  have hXc : ∀ s ∈ Ioo 0 π, s < π - t → -(Real.cos t / Real.sin t) < Real.cot s := by
    intro s hs hst
    rw [← hX, ← s5b_cot_pi_sub]
    exact s5b_cot_lt_cot hs.1 hst (by linarith [ht.1])
  have hXc' : ∀ s ∈ Ioo 0 π, π - t < s → Real.cot s < -(Real.cos t / Real.sin t) := by
    intro s hs hst
    rw [← hX, ← s5b_cot_pi_sub]
    exact s5b_cot_lt_cot (by linarith [ht.2]) hst hs.2
  -- $g$ 在 $(0,\pi-t)$ 上严格递减、在 $(\pi-t,\pi)$ 上严格递增（$y=\cot s$ 递减）
  have ganti : ∀ s1 ∈ Ioo 0 (π - t), ∀ s2 ∈ Ioo 0 (π - t), s1 < s2 → g s2 < g s1 := by
    intro s1 h1 s2 h2 h12
    have h1' : s1 ∈ Ioo 0 π := ⟨h1.1, by linarith [h1.2, ht.1]⟩
    have h2' : s2 ∈ Ioo 0 π := ⟨h2.1, by linarith [h2.2, ht.1]⟩
    rw [hform s1 h1', hform s2 h2']
    exact mul_lt_mul_of_pos_left (s5b_ratio_lt_right hd (by norm_num)
      (s5b_cot_lt_cot h1.1 h12 h2'.2) (hXc s2 h2' h2.2) (fun y _ => hnum y)) (by positivity)
  have gmono : ∀ s1 ∈ Ioo (π - t) π, ∀ s2 ∈ Ioo (π - t) π, s1 < s2 → g s1 < g s2 := by
    intro s1 h1 s2 h2 h12
    have h1' : s1 ∈ Ioo 0 π := ⟨by linarith [h1.1, ht.2], h1.2⟩
    have h2' : s2 ∈ Ioo 0 π := ⟨by linarith [h2.1, ht.2], h2.2⟩
    rw [hform s1 h1', hform s2 h2']
    exact mul_lt_mul_of_pos_left (s5b_ratio_lt_left hd (by norm_num)
      (s5b_cot_lt_cot h1'.1 h12 h2.2) (hXc' s1 h1' h1.1) (fun y _ => hnum y)) (by positivity)
  -- 偏导 $\partial_sb=\log g(s)$（$s\ne\pi-t$）
  have hsin : ∀ x ∈ Ioo 0 π, x + t ≠ π → Real.sin (x + t) ≠ 0 :=
    fun x hx hxt => s5b_sin_add_ne_zero hx.1 hx.2 ht.1 ht.2 hxt
  have hderb : ∀ x ∈ Ioo 0 π, x + t ≠ π → HasDerivAt (fun s' => bFn s' t) (Real.log (g x)) x := by
    intro x hx hxt
    rw [hg]
    exact hasDerivAt_bFn_fst hx (hsin x hx hxt)
  have gpos : ∀ x ∈ Ioo 0 π, x + t ≠ π → 0 < g x := by
    intro x hx hxt
    rw [hg]
    have := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
    have h2 : 0 < Real.sin (x + t) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (hsin x hx hxt)))
    positivity
  have hcont : ContinuousOn (fun s' => bFn s' t) (Icc 0 π) := (s5b_continuous_bFn_fst t).continuousOn
  -- 驻点：$h(s)=2a\sin^2(s+t)-\sin s$ 在 $s=0$ 处为正、$s=\pi-t$ 处为负
  have hh_cont : ContinuousOn (fun s => 2 * aConst * Real.sin (s + t) ^ 2 - Real.sin s)
      (Icc 0 (π - t)) := by fun_prop
  have hh0 : 0 < 2 * aConst * Real.sin (0 + t) ^ 2 - Real.sin 0 := by
    rw [zero_add, Real.sin_zero, sub_zero]
    have := pow_pos hd 2
    positivity
  have hh1 : 2 * aConst * Real.sin (π - t + t) ^ 2 - Real.sin (π - t) < 0 := by
    rw [show π - t + t = π by ring, Real.sin_pi, Real.sin_pi_sub]
    linarith
  obtain ⟨st, hst, hst0⟩ := intermediate_value_Ioo' (by linarith [ht.2]) hh_cont ⟨hh1, hh0⟩
  have hst_eq : 2 * aConst * Real.sin (st + t) ^ 2 = Real.sin st := by linarith [hst0]
  have hst' : st ∈ Ioo 0 π := ⟨hst.1, by linarith [hst.2, ht.1]⟩
  have hgst : g st = 1 := by
    rw [hg, hst_eq]
    exact div_self (Real.sin_pos_of_pos_of_lt_pi hst'.1 hst'.2).ne'
  refine ⟨st, hst, hst_eq, fun s' hs' heq => ?_, ?_⟩
  · -- 唯一性：$g$ 在 $(0,\pi-t)$ 上严格递减
    have hgs' : g s' = 1 := by
      rw [hg, heq]
      exact div_self (Real.sin_pos_of_pos_of_lt_pi hs'.1 (by linarith [hs'.2, ht.1])).ne'
    rcases lt_trichotomy s' st with h | h | h
    · have := ganti s' hs' st hst h
      linarith
    · exact h
    · have := ganti st hst s' hs' h
      linarith
  -- $[0,s_t]$ 上递增
  have reg1 : ∀ s ∈ Icc 0 st, bFn s t ≤ bFn st t := by
    intro s hs
    refine s5b_le_of_hasDerivAt_nonneg hs.2 (hcont.mono (Icc_subset_Icc hs.1 hst'.2.le))
      (fun x hx => hderb x ⟨by linarith [hx.1, hs.1], by linarith [hx.2, hst'.2]⟩
        (by linarith [hx.2, hst.2])) (fun x hx => ?_)
    have hxm : x ∈ Ioo 0 (π - t) := ⟨by linarith [hx.1, hs.1], by linarith [hx.2, hst.2]⟩
    exact Real.log_nonneg (by linarith [ganti x hxm st hst hx.2])
  -- $[s_t,\pi-t]$ 上递减
  have reg2 : ∀ s ∈ Icc st (π - t), bFn s t ≤ bFn st t := by
    intro s hs
    refine s5b_le_of_hasDerivAt_nonpos hs.1 (hcont.mono (Icc_subset_Icc hst'.1.le
      (by linarith [hs.2, ht.1]))) (fun x hx => hderb x ⟨by linarith [hx.1, hst.1],
        by linarith [hx.2, hs.2, ht.1]⟩ (by linarith [hx.2, hs.2])) (fun x hx => ?_)
    have hxm : x ∈ Ioo 0 (π - t) := ⟨by linarith [hx.1, hst.1], by linarith [hx.2, hs.2]⟩
    have hx' : x ∈ Ioo 0 π := ⟨hxm.1, by linarith [hxm.2, ht.1]⟩
    exact Real.log_nonpos (gpos x hx' (by linarith [hxm.2])).le
      (by linarith [ganti st hst x hxm hx.1])
  intro s hs
  rcases le_total s st with h1 | h1
  · exact (reg1 s ⟨hs.1, h1⟩).trans (le_max_right _ _)
  rcases le_or_gt s (π - t) with h2 | h2
  · exact (reg2 s ⟨h1, h2⟩).trans (le_max_right _ _)
  rcases hs.2.lt_or_eq with h3 | h3
  · -- $(\pi-t,\pi)$ 上 $g$ 严格递增：$b$ 先降后升，最大值在两端
    have hmem : s ∈ Ioo (π - t) π := ⟨h2, h3⟩
    rcases le_or_gt (g s) 1 with hgs | hgs
    · have hle : bFn s t ≤ bFn (π - t) t := by
        refine s5b_le_of_hasDerivAt_nonpos hmem.1.le (hcont.mono (Icc_subset_Icc
          (by linarith [ht.2]) hs.2)) (fun x hx => hderb x ⟨by linarith [hx.1, ht.2],
            by linarith [hx.2]⟩ (by linarith [hx.1])) (fun x hx => ?_)
        have hxm : x ∈ Ioo (π - t) π := ⟨hx.1, by linarith [hx.2]⟩
        have hx' : x ∈ Ioo 0 π := ⟨by linarith [hxm.1, ht.2], hxm.2⟩
        exact Real.log_nonpos (gpos x hx' (by linarith [hxm.1])).le
          (by linarith [gmono x hxm s hmem hx.2])
      have := reg2 (π - t) ⟨by linarith [hst.2], le_rfl⟩
      exact (hle.trans this).trans (le_max_right _ _)
    · have hle : bFn s t ≤ bFn π t := by
        refine s5b_le_of_hasDerivAt_nonneg hs.2 (hcont.mono (Icc_subset_Icc hs.1 le_rfl))
          (fun x hx => hderb x ⟨by linarith [hx.1, hs.1], hx.2⟩ (by linarith [hx.1, hmem.1]))
          (fun x hx => ?_)
        have hxm : x ∈ Ioo (π - t) π := ⟨by linarith [hx.1, hmem.1], hx.2⟩
        exact Real.log_nonneg (by linarith [gmono s hmem x hxm hx.1])
      exact hle.trans (le_max_left _ _)
  · rw [h3]
    exact le_max_left _ _

/-- 第 415 至 420 行表第一行：$t=\pi/8$，$\cot^2t<8$，$s_t\in(2.112,2.114)$，$b(s_t,t)\le1.63$（真值约 $2.112935$、$1.62343$）。 -/
theorem b_table_pi_div_eight :
    Real.cot (π / 8) ^ 2 < 8 ∧
      ∀ st ∈ Ioo 0 (π - π / 8), 2 * aConst * Real.sin (st + π / 8) ^ 2 = Real.sin st →
        st ∈ Ioo (2112 / 1000 : ℝ) (2114 / 1000) ∧ bFn st (π / 8) ≤ 163 / 100 := by
  sorry

/-- 表第二行：$t=\pi/6$，$s_t\in(1.951,1.952)$，$b(s_t,t)\le1.72$（真值约 $1.951341$、$1.71614$）。 -/
theorem b_table_pi_div_six :
    Real.cot (π / 6) ^ 2 < 8 ∧
      ∀ st ∈ Ioo 0 (π - π / 6), 2 * aConst * Real.sin (st + π / 6) ^ 2 = Real.sin st →
        st ∈ Ioo (1951 / 1000 : ℝ) (1952 / 1000) ∧ bFn st (π / 6) ≤ 172 / 100 := by
  sorry

/-- 表第三行：$t=\pi/3$，$s_t\in(1.403,1.404)$，$b(s_t,t)\le1.91$（真值约 $1.403480$、$1.90088$）。 -/
theorem b_table_pi_div_three :
    Real.cot (π / 3) ^ 2 < 8 ∧
      ∀ st ∈ Ioo 0 (π - π / 3), 2 * aConst * Real.sin (st + π / 3) ^ 2 = Real.sin st →
        st ∈ Ioo (1403 / 1000 : ℝ) (1404 / 1000) ∧ bFn st (π / 3) ≤ 191 / 100 := by
  sorry

/-- 表第四行：$t=5\pi/6$，$s_t\in(0.219,0.220)$，$b(s_t,t)\le1.37$（真值约 $0.219488$、$1.35755$）。 -/
theorem b_table_five_pi_div_six :
    Real.cot (5 * π / 6) ^ 2 < 8 ∧
      ∀ st ∈ Ioo 0 (π - 5 * π / 6), 2 * aConst * Real.sin (st + 5 * π / 6) ^ 2 = Real.sin st →
        st ∈ Ioo (219 / 1000 : ℝ) (220 / 1000) ∧ bFn st (5 * π / 6) ≤ 137 / 100 := by
  sorry

/-! ### 命题 5.1(3) 的证明：四个带（第 422 至 429 行） -/

/-- 第 422 行：「外边界由 $b(\pi,t)=J(t)+\pi u$ 与 $b(0,t)=J(t)$ 控制」。 -/
theorem bFn_outer_edges (t : ℝ) : bFn π t = JFn t + π * uConst ∧ bFn 0 t = JFn t := by
  constructor
  · unfold bFn JFn
    rw [show π + t = t + π by ring, lobachevsky_add_pi, lobachevsky_pi]
    ring
  · unfold bFn JFn
    rw [zero_add, lobachevsky_zero]
    ring

/-- 第 422 行：「若 $b$ 在某二维带内部取极值，则两偏导为零给出 $\sin s=\sin t$，排除 $s+t=\pi$ 后必有 $s=t$；
令 $x=\sin t$，驻点方程化为 $x(1-x^2)=1/(8a)$」。$\partial_tb$ 由 $b$ 的对称性与 `hasDerivAt_bFn_fst` 同式。 -/
theorem bFn_stationary_eq {s t : ℝ} (hs : s ∈ Ioo 0 π) (ht : t ∈ Ioo 0 π) (hst : s + t ≠ π)
    (h1 : Real.log (2 * aConst * Real.sin (s + t) ^ 2 / Real.sin s) = 0)
    (h2 : Real.log (2 * aConst * Real.sin (s + t) ^ 2 / Real.sin t) = 0) :
    s = t ∧ Real.sin t * (1 - Real.sin t ^ 2) = 1 / (8 * aConst) := by
  have ha0 := s5b_aConst_pos
  have hss : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2
  have hts : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hsin : Real.sin (s + t) ≠ 0 := s5b_sin_add_ne_zero hs.1 hs.2 ht.1 ht.2 hst
  have hsq : 0 < Real.sin (s + t) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hsin))
  -- 对数为零且自变量为正，故自变量为 $1$
  have e1 : 2 * aConst * Real.sin (s + t) ^ 2 = Real.sin s := by
    have := Real.eq_one_of_pos_of_log_eq_zero (by positivity) h1
    rwa [div_eq_one_iff_eq hss.ne'] at this
  have e2 : 2 * aConst * Real.sin (s + t) ^ 2 = Real.sin t := by
    have := Real.eq_one_of_pos_of_log_eq_zero (by positivity) h2
    rwa [div_eq_one_iff_eq hts.ne'] at this
  -- $\sin s=\sin t$，排除 $s+t=\pi$ 后 $s=t$
  have hsint : Real.sin s = Real.sin t := e1.symm.trans e2
  have hst_eq : s = t := by
    have hinj := Real.injOn_sin
    rcases le_total s (π / 2) with h1' | h1' <;> rcases le_total t (π / 2) with h2' | h2'
    · exact hinj ⟨by linarith [hs.1], h1'⟩ ⟨by linarith [ht.1], h2'⟩ hsint
    · exfalso
      apply hst
      have := hinj ⟨by linarith [hs.1], h1'⟩ ⟨by linarith [ht.2], by linarith [h2']⟩
        (hsint.trans (Real.sin_pi_sub t).symm)
      linarith
    · exfalso
      apply hst
      have := hinj ⟨by linarith [hs.2], by linarith [h1']⟩ ⟨by linarith [ht.1], h2'⟩
        ((Real.sin_pi_sub s).trans hsint)
      linarith
    · have := hinj ⟨by linarith [hs.2], by linarith [h1']⟩ ⟨by linarith [ht.2], by linarith [h2']⟩
        ((Real.sin_pi_sub s).trans (hsint.trans (Real.sin_pi_sub t).symm))
      linarith
  refine ⟨hst_eq, ?_⟩
  subst hst_eq
  -- $x=\sin s$：$2a(2x\cos s)^2=x$，即 $8ax(1-x^2)=1$
  have hdbl : Real.sin (s + s) = 2 * Real.sin s * Real.cos s := by rw [← two_mul, Real.sin_two_mul]
  rw [hdbl] at e1
  have hcos : Real.cos s ^ 2 = 1 - Real.sin s ^ 2 := by linarith [Real.sin_sq_add_cos_sq s]
  have key : Real.sin s * (8 * aConst * (Real.sin s * (1 - Real.sin s ^ 2)) - 1) = 0 := by
    rw [← hcos]
    linear_combination e1
  have := (mul_eq_zero.mp key).resolve_left hss.ne'
  field_simp
  linarith

/-- 第 422 行：「$x(1-x^2)$ 在 $[1/5,\sqrt3/2]$ 上凹且两端点值均大于 $1/8$，在 $[0,1/5]$ 上严格递增」。 -/
theorem cubic_shape :
    ConcaveOn ℝ (Icc (1 / 5) (Real.sqrt 3 / 2)) (fun x : ℝ => x * (1 - x ^ 2)) ∧
      1 / 8 < (1 / 5 : ℝ) * (1 - (1 / 5) ^ 2) ∧
      1 / 8 < Real.sqrt 3 / 2 * (1 - (Real.sqrt 3 / 2) ^ 2) ∧
      StrictMonoOn (fun x : ℝ => x * (1 - x ^ 2)) (Icc 0 (1 / 5)) := by
  have h3 : (1 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, by norm_num, ?_, ?_⟩
  · -- $x-x^3$：线性函数加 $-x^3$（$x^3$ 在 $[0,\infty)$ 上凸）
    have hc : ConcaveOn ℝ (Ici 0) (fun x : ℝ => x + -(x ^ 3)) :=
      (concaveOn_id (convex_Ici 0)).add (convexOn_pow 3).neg
    refine (hc.subset (fun x hx => Set.mem_Ici.mpr (le_trans (by norm_num) (Set.mem_Icc.mp hx).1))
      (convex_Icc _ _)).congr ?_
    intro x _
    simp only
    ring
  · nlinarith
  · intro x hx y hy hxy
    simp only
    have h1 : x ^ 2 + x * y + y ^ 2 < 1 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
    have h2 := mul_pos (sub_pos.mpr hxy) (sub_pos.mpr h1)
    nlinarith [h2]

/-- 第 422 行：「在带 $0\le t\le\pi/3$ 或 $5\pi/6\le t\le\pi$ 中有 $x\le\sqrt3/2$……因 $a>1$ 故仅有小根对应的锐角
$v\in(0.104,0.105)$」（真值约 $0.104274$）。 -/
theorem band_stationary_mem {t : ℝ} (ht : t ∈ Icc 0 (π / 3))
    (heq : Real.sin t * (1 - Real.sin t ^ 2) = 1 / (8 * aConst)) :
    t ∈ Ioo (104 / 1000 : ℝ) (105 / 1000) := by
  sorry

/-- 第 422 行：「满足 $b(v,v)<0$ 及 $b(\pi-v,\pi-v)<1.44$」（真值约 $-0.2068$、$1.4257$）。 -/
theorem band_stationary_values {v : ℝ} (hv : v ∈ Ioo (104 / 1000 : ℝ) (105 / 1000))
    (heq : Real.sin v * (1 - Real.sin v ^ 2) = 1 / (8 * aConst)) :
    bFn v v < 0 ∧ bFn (π - v) (π - v) < 144 / 100 := by
  sorry

/-- 见证：存在 $v\in(0.104,0.105)$ 满足 `band_stationary_values` 的驻点方程（前提可满足，真值约 $0.104274$）。 -/
theorem band_stationary_witness :
    ∃ v ∈ Ioo (104 / 1000 : ℝ) (105 / 1000), Real.sin v * (1 - Real.sin v ^ 2) = 1 / (8 * aConst) := by
  sorry

/-- 第 422 行：带 $5\pi/6\le t\le\pi$ 中的驻点是 $\pi-v$，即 $\pi-t\in(0.104,0.105)$。 -/
theorem band_stationary_mem_four {t : ℝ} (ht : t ∈ Icc (5 * π / 6) π)
    (heq : Real.sin t * (1 - Real.sin t ^ 2) = 1 / (8 * aConst)) :
    π - t ∈ Ioo (104 / 1000 : ℝ) (105 / 1000) := by
  refine band_stationary_mem ⟨by linarith [ht.2], by linarith [ht.1, Real.pi_pos]⟩ ?_
  rw [Real.sin_pi_sub]
  exact heq

/-- 第 424 至 429 行表第一行：$t\in[0,\pi/8]$ 时 $b(s,t)\le1.64$。 -/
theorem b_band_one {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 (π / 8)) : bFn s t ≤ 164 / 100 := by
  sorry

/-- 表第二行：$t\in[\pi/8,\pi/6]$ 时 $b(s,t)\le1.72$。 -/
theorem b_band_two {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc (π / 8) (π / 6)) : bFn s t ≤ 172 / 100 := by
  sorry

/-- 表第三行：$t\in[\pi/6,\pi/3]$ 时 $b(s,t)\le1.91$。 -/
theorem b_band_three {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc (π / 6) (π / 3)) : bFn s t ≤ 191 / 100 := by
  sorry

/-- 表第四行：$t\in[5\pi/6,\pi]$ 时 $b(s,t)\le1.64$。 -/
theorem b_band_four {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc (5 * π / 6) π) : bFn s t ≤ 164 / 100 := by
  sorry

/-- 带 $[0,\pi]\times[a,b]$ 上 $b$ 的最大值存在（紧集上的连续函数，常规补全，与 `exists_isMaxOn_GFn` 同理）。 -/
theorem exists_isMaxOn_bFn_band {a b : ℝ} (hab : a ≤ b) :
    ∃ s ∈ Icc 0 π, ∃ t ∈ Icc a b, ∀ s' ∈ Icc 0 π, ∀ t' ∈ Icc a b, bFn s' t' ≤ bFn s t := by
  have hcont : Continuous (fun p : ℝ × ℝ => bFn p.1 p.2) := by
    have := continuous_lobachevsky
    unfold bFn
    fun_prop
  have hK : IsCompact (Icc (0 : ℝ) π ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨⟨s, t⟩, hst, hmax⟩ := hK.exists_isMaxOn
    ⟨(0, a), ⟨⟨le_rfl, Real.pi_pos.le⟩, ⟨le_rfl, hab⟩⟩⟩ hcont.continuousOn
  exact ⟨s, hst.1, t, hst.2, fun s' hs' t' ht' => isMaxOn_iff.mp hmax (s', t') ⟨hs', ht'⟩⟩

/-- 「$(s,t)$ 为 $b$ 的内部驻点且 $s+t\ne\pi$」：两坐标在 $(0,\pi)$ 内、不在直线 $s+t=\pi$ 上，两个偏导为零。
偏导的式子与 `hasDerivAt_bFn_fst`、`bFn_stationary_eq` 的前提一致（$b$ 关于 $s,t$ 对称）。 -/
def IsInteriorStationaryB (s t : ℝ) : Prop :=
  s ∈ Ioo 0 π ∧ t ∈ Ioo 0 π ∧ s + t ≠ π ∧
    Real.log (2 * aConst * Real.sin (s + t) ^ 2 / Real.sin s) = 0 ∧
    Real.log (2 * aConst * Real.sin (s + t) ^ 2 / Real.sin t) = 0

/-- 命题 5.1(3) 各带的骨架：带 $[0,\pi]\times[a,b]$（$0\le a\le b\le\pi$）上 $b$ 的最大点在 $s$ 边（$s=0$ 或 $s=\pi$）、
$t$ 边（$t=a$ 或 $t=b$，即表中固定角那一行）或内部驻点上。四个带都是这个形状，写成一般的 $[a,b]$。 -/
theorem isMaxOn_bFn_band_cases {a b s t : ℝ} (ha : 0 ≤ a) (hb : b ≤ π) (hab : a ≤ b)
    (hs : s ∈ Icc 0 π) (ht : t ∈ Icc a b)
    (hmax : ∀ s' ∈ Icc 0 π, ∀ t' ∈ Icc a b, bFn s' t' ≤ bFn s t) :
    s = 0 ∨ s = π ∨ t = a ∨ t = b ∨ IsInteriorStationaryB s t := by
  obtain ⟨hs0, hsπ⟩ := hs
  obtain ⟨hta, htb⟩ := ht
  by_cases h1 : s = 0
  · exact Or.inl h1
  by_cases h2 : s = π
  · exact Or.inr (Or.inl h2)
  by_cases h3 : t = a
  · exact Or.inr (Or.inr (Or.inl h3))
  by_cases h4 : t = b
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  right; right; right; right
  have hs' : 0 < s := lt_of_le_of_ne hs0 (Ne.symm h1)
  have hsπ' : s < π := lt_of_le_of_ne hsπ h2
  have hta' : a < t := lt_of_le_of_ne hta (Ne.symm h3)
  have htb' : t < b := lt_of_le_of_ne htb h4
  have ht0' : 0 < t := lt_of_le_of_lt ha hta'
  have htπ' : t < π := lt_of_lt_of_le htb' hb
  have hopen : IsOpen (Ioo 0 π ×ˢ Ioo a b : Set (ℝ × ℝ)) := isOpen_Ioo.prod isOpen_Ioo
  have hloc2 : IsLocalMax (fun p : ℝ × ℝ => bFn p.1 p.2) (s, t) := by
    filter_upwards [hopen.mem_nhds (show ((s, t) : ℝ × ℝ) ∈ Ioo 0 π ×ˢ Ioo a b from
      ⟨⟨hs', hsπ'⟩, ⟨hta', htb'⟩⟩)] with p hp
    exact hmax p.1 ⟨hp.1.1.le, hp.1.2.le⟩ p.2 ⟨hp.2.1.le, hp.2.2.le⟩
  have hst : s + t ≠ π := fun h => not_isLocalMax_bFn hs' ht0' h hloc2
  have hsin_st : Real.sin (s + t) ≠ 0 := s5b_sin_add_ne_zero hs' hsπ' ht0' htπ' hst
  have hloc_s : IsLocalMax (fun s' => bFn s' t) s := by
    filter_upwards [isOpen_Ioo.mem_nhds (show s ∈ Ioo 0 π from ⟨hs', hsπ'⟩)] with x hx
    exact hmax x ⟨hx.1.le, hx.2.le⟩ t ⟨hta, htb⟩
  have hloc_t : IsLocalMax (fun t' => bFn s t') t := by
    filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo a b from ⟨hta', htb'⟩)] with x hx
    exact hmax s ⟨hs0, hsπ⟩ x ⟨hx.1.le, hx.2.le⟩
  have E1 := hloc_s.hasDerivAt_eq_zero (hasDerivAt_bFn_fst ⟨hs', hsπ'⟩ hsin_st)
  have hB : HasDerivAt (fun t' => bFn s t')
      (Real.log (2 * aConst * Real.sin (s + t) ^ 2 / Real.sin t)) t := by
    have hfun : (fun t' => bFn s t') = (fun t' => bFn t' s) :=
      funext fun t' => s5b_bFn_comm s t'
    have h := hasDerivAt_bFn_fst (s := t) (t := s) ⟨ht0', htπ'⟩
      (by rw [add_comm]; exact hsin_st)
    rw [hfun]
    rw [add_comm t s] at h
    exact h
  have E2 := hloc_t.hasDerivAt_eq_zero hB
  exact ⟨⟨hs', hsπ'⟩, ⟨ht0', htπ'⟩, hst, E1, E2⟩

/-! ### 命题 5.1(3) 的证明：三种情形（第 431 至 437 行） -/

/-- 第 432 行：「若 $t\in[0,\pi/8]\cup[5\pi/6,\pi]$，直接得 $4(1.64)-4\pi u<g_*$」。 -/
theorem case_outer_bound : 4 * (164 / 100 : ℝ) - 4 * π * uConst < gStar := by
  have hπ : (314 / 100 : ℝ) < π := lt_of_eq_of_lt (by norm_num) Real.pi_gt_d2
  have hu : uConst = 97 / 500 := rfl
  unfold gStar
  rw [hu]
  norm_num
  linarith

/-- 第 433 行：「若 $\pi/3\le t\le5\pi/6$，则 $z+t-\pi\in[\pi/6,5\pi/6]$，故 $2a\sin^2(z+t)>1/2\ge\sin z$」。 -/
theorem case_middle_sign {t z : ℝ} (ht : t ∈ Icc (π / 3) (5 * π / 6)) (hz : z ∈ Icc zConst π) :
    1 / 2 < 2 * aConst * Real.sin (z + t) ^ 2 ∧ Real.sin z ≤ 1 / 2 := by
  have ha1 := s5b_one_lt_aConst
  have hπ := Real.pi_pos
  obtain ⟨ht1, ht2⟩ := ht
  obtain ⟨hz1, hz2⟩ := hz
  have hz0 : zConst = 5 * π / 6 := rfl
  rw [hz0] at hz1
  have hw : Real.sin (z + t) = -Real.sin (z + t - π) := by rw [Real.sin_sub_pi]; ring
  -- $z+t-\pi\in[\pi/6,5\pi/6]$，故 $\sin(z+t-\pi)\ge1/2$
  have hsw : 1 / 2 ≤ Real.sin (z + t - π) := by
    rw [← Real.sin_pi_div_six]
    rcases le_total (z + t - π) (π / 2) with h | h
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h (by linarith)
    · rw [← Real.sin_pi_sub (z + t - π)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  constructor
  · rw [hw, neg_sq]
    have h4 : 1 / 4 ≤ Real.sin (z + t - π) ^ 2 := by nlinarith
    nlinarith [mul_pos (sub_pos.mpr ha1) (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) h4)]
  · rw [← Real.sin_pi_sub z, ← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- 第 433 行：「即 $\partial_zb(z,t)>0$。最大值在 $z=\pi$ 处取得」。 -/
theorem case_middle_le {t z : ℝ} (ht : t ∈ Icc (π / 3) (5 * π / 6)) (hz : z ∈ Icc zConst π) :
    bFn z t ≤ bFn π t := by
  have hπ := Real.pi_pos
  have hz0 : 0 < zConst := by unfold zConst; positivity
  -- 对 $x\in(z,\pi)$：$2a\sin^2(x+t)>1/2\ge\sin x>0$
  have hsign : ∀ x ∈ Ioo z π, 0 < Real.sin x ∧ Real.sin (x + t) ≠ 0 ∧
      1 ≤ 2 * aConst * Real.sin (x + t) ^ 2 / Real.sin x := by
    intro x hx
    obtain ⟨h1, h2⟩ := case_middle_sign ht ⟨by linarith [hx.1, hz.1], hx.2.le⟩
    have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1, hz.1]) hx.2
    refine ⟨hsx, fun h0 => ?_, ?_⟩
    · rw [h0] at h1
      norm_num at h1
    · rw [le_div_iff₀ hsx]
      linarith
  refine s5b_le_of_hasDerivAt_nonneg hz.2 (s5b_continuous_bFn_fst t).continuousOn
    (f' := fun x => Real.log (2 * aConst * Real.sin (x + t) ^ 2 / Real.sin x))
    (fun x hx => ?_) (fun x hx => Real.log_nonneg (hsign x hx).2.2)
  obtain ⟨-, hne, -⟩ := hsign x hx
  exact hasDerivAt_bFn_fst ⟨by linarith [hx.1, hz.1], hx.2⟩ hne

/-- 第 434 至 435 行：「直接展开定义恰有 $3b(s,t)+b(\pi,t)-4\pi u=G(s,t)$」，对一切 $s,t$ 成立。 -/
theorem three_bFn_add_bFn_pi (s t : ℝ) : 3 * bFn s t + bFn π t - 4 * π * uConst = GFn s t := by
  unfold bFn GFn
  rw [show π + t = t + π by ring, lobachevsky_add_pi, lobachevsky_pi]
  ring

/-- 第 437 行：「令 $h_1=\pi-z\in[0,\pi/6]$，则 $\partial_zb(z,t)$ 与 $2a\sin^2(t-h_1)-\sin h_1$ 同号」：两式相等。 -/
theorem case_low_sign_eq (t z : ℝ) :
    2 * aConst * Real.sin (z + t) ^ 2 - Real.sin z =
      2 * aConst * Real.sin (t - (π - z)) ^ 2 - Real.sin (π - z) := by
  have h1 : Real.sin (t - (π - z)) = -Real.sin (z + t) := by
    rw [show t - (π - z) = (z + t) - π by ring, Real.sin_sub_pi]
  rw [h1, Real.sin_pi_sub]
  ring

/-- 第 437 行：「由 $2a\sin^2(\pi/24)<\sin(\pi/8)$ 知导数为负」的数值不等式（约 $0.0414<0.3827$）。 -/
theorem two_a_sin_sq_pi_div_24_lt : 2 * aConst * Real.sin (π / 24) ^ 2 < Real.sin (π / 8) := by
  sorry

/-- 第 437 行：「当 $h_1\le t$ 时第一项随 $h_1$ 递减、第二项递增」，即 $h_1\mapsto2a\sin^2(t-h_1)$ 在 $[0,t]$ 上严格递减，
$h_1\mapsto\sin h_1$ 在 $[0,t]$ 上严格递增。 -/
theorem case_low_terms_monotone {t : ℝ} (ht : t ∈ Icc (π / 8) (π / 3)) :
    StrictAntiOn (fun h => 2 * aConst * Real.sin (t - h) ^ 2) (Icc 0 t) ∧
      StrictMonoOn Real.sin (Icc 0 t) := by
  have hπ := Real.pi_pos
  have ha0 := s5b_aConst_pos
  constructor
  · intro h1 hh1 h2 hh2 h12
    simp only
    have hs1 : Real.sin (t - h2) < Real.sin (t - h1) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hh2.2]) (by linarith [hh1.1, ht.2])
        (by linarith)
    have hs0 : 0 ≤ Real.sin (t - h2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hh2.2]) (by linarith [hh2.1, ht.2])
    have hsq : Real.sin (t - h2) ^ 2 < Real.sin (t - h1) ^ 2 := by
      nlinarith [mul_pos (sub_pos.mpr hs1) (by linarith : 0 < Real.sin (t - h1) + Real.sin (t - h2))]
    nlinarith
  · exact Real.strictMonoOn_sin.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2, ht.2]⟩

/-- 第 437 行：「故 $b$ 关于 $z$ 无内部极大点，只需比较 $z=\pi$（已归结为 $G$）与 $z=z_0$」。 -/
theorem case_low_le_max {t z : ℝ} (ht : t ∈ Icc (π / 8) (π / 3)) (hz : z ∈ Icc zConst π) :
    bFn z t ≤ max (bFn π t) (bFn zConst t) := by
  have ha0 := s5b_aConst_pos
  have hπ := Real.pi_pos
  have hz0 : zConst = 5 * π / 6 := rfl
  obtain ⟨hanti, hmono⟩ := case_low_terms_monotone ht
  have h24 := two_a_sin_sq_pi_div_24_lt
  -- $h_1>t$ 时 $h_1-t\le\pi/24$，由 $2a\sin^2(\pi/24)<\sin(\pi/8)$ 知 $2a\sin^2(t-h_1)-\sin h_1<0$
  have hneg : ∀ h ∈ Icc 0 (π / 6), t < h → 2 * aConst * Real.sin (t - h) ^ 2 - Real.sin h < 0 := by
    intro h hh hth
    have e : Real.sin (t - h) ^ 2 = Real.sin (h - t) ^ 2 := by
      rw [show t - h = -(h - t) by ring, Real.sin_neg, neg_sq]
    have hs0 : 0 ≤ Real.sin (h - t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hh.2, ht.1])
    have hs1 : Real.sin (h - t) ≤ Real.sin (π / 24) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith [hh.2, ht.1])
    have hs2 : Real.sin (π / 8) ≤ Real.sin h :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [hh.2]) (by linarith [ht.1])
    have hsq : Real.sin (h - t) ^ 2 ≤ Real.sin (π / 24) ^ 2 := pow_le_pow_left₀ hs0 hs1 2
    rw [e]
    nlinarith
  -- 单交叉：$\partial_zb$ 的符号（`case_low_sign_eq`）一旦非负，往右就恒正
  have cross : ∀ z1 ∈ Icc zConst π, ∀ z2 ∈ Icc zConst π, z1 < z2 →
      0 ≤ 2 * aConst * Real.sin (z1 + t) ^ 2 - Real.sin z1 →
      0 < 2 * aConst * Real.sin (z2 + t) ^ 2 - Real.sin z2 := by
    intro z1 hz1 z2 hz2 h12 hψ1
    rw [case_low_sign_eq] at hψ1 ⊢
    have hh1 : π - z1 ∈ Icc 0 (π / 6) := ⟨by linarith [hz1.2], by linarith [hz1.1]⟩
    have hh2 : π - z2 ∈ Icc 0 (π / 6) := ⟨by linarith [hz2.2], by linarith [hz2.1]⟩
    have hle : π - z1 ≤ t := by
      by_contra hc
      push Not at hc
      linarith [hneg _ hh1 hc]
    have m1 := hanti ⟨hh2.1, by linarith⟩ ⟨hh1.1, hle⟩ (by linarith : π - z2 < π - z1)
    have m2 := hmono ⟨hh2.1, by linarith⟩ ⟨hh1.1, hle⟩ (by linarith : π - z2 < π - z1)
    simp only at m1
    linarith
  have hzc : 0 < zConst := by rw [hz0]; positivity
  have hcont := (s5b_continuous_bFn_fst t).continuousOn (s := Icc zConst z)
  rcases hz.2.lt_or_eq with hzlt | hzeq
  swap
  · rw [hzeq]
    exact le_max_left _ _
  by_cases hψz : 0 ≤ 2 * aConst * Real.sin (z + t) ^ 2 - Real.sin z
  · -- $z$ 右侧 $\partial_zb>0$：$b(z,t)\le b(\pi,t)$
    have hsign : ∀ x ∈ Ioo z π, 0 < Real.sin x ∧ Real.sin (x + t) ≠ 0 ∧
        1 ≤ 2 * aConst * Real.sin (x + t) ^ 2 / Real.sin x := by
      intro x hx
      have hp := cross z hz x ⟨by linarith [hz.1, hx.1], hx.2.le⟩ hx.1 hψz
      have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1, hz.1]) hx.2
      refine ⟨hsx, fun h0 => ?_, ?_⟩
      · rw [h0] at hp
        norm_num at hp
        linarith
      · rw [le_div_iff₀ hsx]
        linarith
    have hle : bFn z t ≤ bFn π t := by
      refine s5b_le_of_hasDerivAt_nonneg hz.2 (s5b_continuous_bFn_fst t).continuousOn
        (f' := fun x => Real.log (2 * aConst * Real.sin (x + t) ^ 2 / Real.sin x))
        (fun x hx => ?_) (fun x hx => Real.log_nonneg (hsign x hx).2.2)
      exact hasDerivAt_bFn_fst ⟨by linarith [hx.1, hz.1], hx.2⟩ (hsign x hx).2.1
    exact hle.trans (le_max_left _ _)
  · -- $z$ 左侧 $\partial_zb<0$（除 $z=\pi-t$ 一点）：$b(z,t)\le b(z_0,t)$
    push Not at hψz
    have hle : bFn z t ≤ bFn zConst t := by
      refine s5b_le_of_hasDerivAt_nonpos_off (p := π - t) hz.1
        (s5b_continuous_bFn_fst t).continuousOn
        (f' := fun x => Real.log (2 * aConst * Real.sin (x + t) ^ 2 / Real.sin x))
        (fun x hx hxp => ?_) (fun x hx hxp => ?_)
      · exact hasDerivAt_bFn_fst ⟨by linarith [hx.1], by linarith [hx.2]⟩
          (s5b_sin_add_ne_zero (by linarith [hx.1]) (by linarith [hx.2]) (by linarith [ht.1])
            (by linarith [ht.2]) (fun e => hxp (by linarith)))
      · have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
        have hψx : 2 * aConst * Real.sin (x + t) ^ 2 - Real.sin x < 0 := by
          by_contra hc
          push Not at hc
          have := cross x ⟨hx.1.le, by linarith [hx.2]⟩ z hz hx.2 hc
          linarith
        exact Real.log_nonpos (by positivity) (by rw [div_le_one hsx]; linarith)
    exact hle.trans (le_max_right _ _)

/-- 第 437 行：「对 $z=z_0$，在 $[\pi/8,\pi/3]$ 上 $\partial_tb(z_0,t)$ 与 $2a\sin^2(t-\pi/6)-\sin t$ 同号」：两式相等。 -/
theorem case_z0_sign_eq (t : ℝ) :
    2 * aConst * Real.sin (zConst + t) ^ 2 - Real.sin t =
      2 * aConst * Real.sin (t - π / 6) ^ 2 - Real.sin t := by
  have h1 : Real.sin (zConst + t) = -Real.sin (t - π / 6) := by
    unfold zConst
    rw [show 5 * π / 6 + t = (t - π / 6) + π by ring, Real.sin_add_pi]
  rw [h1]
  ring

/-- 第 437 行：「当 $t\ge\pi/6$ 时 $\sin^2(t-\pi/6)/\sin t$ 递增且在右端 $t=\pi/3$ 处 $2a\sin^2(\pi/6)/\sin(\pi/3)=a/\sqrt3<1$」。 -/
theorem case_z0_right :
    MonotoneOn (fun t => Real.sin (t - π / 6) ^ 2 / Real.sin t) (Icc (π / 6) (π / 3)) ∧
      2 * aConst * Real.sin (π / 6) ^ 2 / Real.sin (π / 3) = aConst / Real.sqrt 3 ∧
      aConst / Real.sqrt 3 < 1 := by
  have hπ := Real.pi_pos
  have ha0 := s5b_aConst_pos
  have h3 : (17 / 10 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · -- 导数 $\sin w\,(2\cos w\sin t-\sin w\cos t)/\sin^2t$，$w=t-\pi/6$，括号内为 $\sin t\cos w+\sin(\pi/6)>0$
    intro a ha b hb hab
    have hsin : ∀ x ∈ Icc (π / 6) (π / 3), 0 < Real.sin x := fun x hx =>
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
    have hder : ∀ x ∈ Icc (π / 6) (π / 3), HasDerivAt (fun t => Real.sin (t - π / 6) ^ 2 / Real.sin t)
        ((2 * Real.sin (x - π / 6) * Real.cos (x - π / 6) * Real.sin x -
          Real.sin (x - π / 6) ^ 2 * Real.cos x) / Real.sin x ^ 2) x := by
      intro x hx
      have hw : HasDerivAt (fun t => Real.sin (t - π / 6)) (Real.cos (x - π / 6) * 1) x :=
        ((hasDerivAt_id' x).sub_const (π / 6)).sin
      have h := (hw.pow 2).div (Real.hasDerivAt_sin x) (hsin x hx).ne'
      convert h using 1
      simp only [Pi.pow_apply]
      push_cast
      ring
    refine s5b_le_of_hasDerivAt_nonneg hab (fun x hx => (hder x ⟨by linarith [hx.1, ha.1],
      by linarith [hx.2, hb.2]⟩).continuousAt.continuousWithinAt)
      (fun x hx => hder x ⟨by linarith [hx.1, ha.1], by linarith [hx.2, hb.2]⟩) (fun x hx => ?_)
    have hx : x ∈ Icc (π / 6) (π / 3) := ⟨by linarith [hx.1, ha.1], by linarith [hx.2, hb.2]⟩
    have hsw : 0 ≤ Real.sin (x - π / 6) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2])
    have hcw : 0 < Real.cos (x - π / 6) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hsub : Real.sin x * Real.cos (x - π / 6) - Real.cos x * Real.sin (x - π / 6) = 1 / 2 := by
      rw [← Real.sin_sub, show x - (x - π / 6) = π / 6 by ring, Real.sin_pi_div_six]
    have hnum : 0 ≤ 2 * Real.sin (x - π / 6) * Real.cos (x - π / 6) * Real.sin x -
        Real.sin (x - π / 6) ^ 2 * Real.cos x := by
      have : 2 * Real.sin (x - π / 6) * Real.cos (x - π / 6) * Real.sin x -
          Real.sin (x - π / 6) ^ 2 * Real.cos x =
          Real.sin (x - π / 6) * (Real.sin x * Real.cos (x - π / 6) + 1 / 2) := by
        rw [← hsub]
        ring
      rw [this]
      exact mul_nonneg hsw (by nlinarith [hsin x hx])
    exact div_nonneg hnum (sq_nonneg _)
  · rw [Real.sin_pi_div_six, Real.sin_pi_div_three]
    field_simp
  · rw [div_lt_one (by linarith)]
    linarith [aConst_bounds.2]

/-- 第 437 行：「故 $b(z_0,t)$ 递减」，$t\in[\pi/8,\pi/3]$。 -/
theorem bFn_z0_antitoneOn : AntitoneOn (fun t => bFn zConst t) (Icc (π / 8) (π / 3)) := by
  intro x hx y hy hxy
  have hπ := Real.pi_pos
  have ha0 := s5b_aConst_pos
  have hz0 : zConst = 5 * π / 6 := rfl
  obtain ⟨hmono, heq6, hlt1⟩ := case_z0_right
  have h24 := two_a_sin_sq_pi_div_24_lt
  show bFn zConst y ≤ bFn zConst x
  rw [s5b_bFn_comm zConst y, s5b_bFn_comm zConst x]
  -- $\partial_tb(z_0,t)$ 在 $t=\pi/6$（$z_0+t=\pi$）处不存在，其余点非正
  refine s5b_le_of_hasDerivAt_nonpos_off (p := π / 6) hxy
    (s5b_continuous_bFn_fst zConst).continuousOn
    (f' := fun t => Real.log (2 * aConst * Real.sin (t + zConst) ^ 2 / Real.sin t))
    (fun t ht htp => ?_) (fun t ht htp => ?_)
  · have ht' : t ∈ Ioo 0 π := ⟨by linarith [ht.1, hx.1], by linarith [ht.2, hy.2]⟩
    exact hasDerivAt_bFn_fst ht' (s5b_sin_add_ne_zero ht'.1 ht'.2 (by rw [hz0]; positivity)
      (by rw [hz0]; linarith) (fun e => htp (by rw [hz0] at e; linarith)))
  · have htI : t ∈ Icc (π / 8) (π / 3) := ⟨by linarith [ht.1, hx.1], by linarith [ht.2, hy.2]⟩
    have hst : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi (by linarith [htI.1]) (by linarith [htI.2])
    have key : 2 * aConst * Real.sin (t - π / 6) ^ 2 < Real.sin t := by
      rcases lt_or_gt_of_ne htp with hlt | hgt
      · -- $t<\pi/6$：$\lvert t-\pi/6\rvert\le\pi/24$
        have e : Real.sin (t - π / 6) ^ 2 = Real.sin (π / 6 - t) ^ 2 := by
          rw [show t - π / 6 = -(π / 6 - t) by ring, Real.sin_neg, neg_sq]
        have hs0 : 0 ≤ Real.sin (π / 6 - t) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [htI.1])
        have hs1 : Real.sin (π / 6 - t) ≤ Real.sin (π / 24) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith [htI.1])
        have hs2 : Real.sin (π / 8) ≤ Real.sin t :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) htI.1
        have hsq : Real.sin (π / 6 - t) ^ 2 ≤ Real.sin (π / 24) ^ 2 := pow_le_pow_left₀ hs0 hs1 2
        rw [e]
        nlinarith
      · -- $t>\pi/6$：比值递增，右端值 $a/\sqrt3<1$
        have hm := hmono ⟨hgt.le, htI.2⟩ ⟨by linarith, le_rfl⟩ htI.2
        simp only at hm
        rw [show π / 3 - π / 6 = π / 6 by ring] at hm
        have h1 : 2 * aConst * (Real.sin (t - π / 6) ^ 2 / Real.sin t) ≤
            2 * aConst * (Real.sin (π / 6) ^ 2 / Real.sin (π / 3)) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
        rw [← mul_div_assoc, ← mul_div_assoc, heq6, div_le_iff₀ hst] at h1
        nlinarith [mul_lt_mul_of_pos_right hlt1 hst]
    have e := case_z0_sign_eq t
    rw [add_comm t zConst]
    exact Real.log_nonpos (by positivity) (by rw [div_le_one hst]; linarith)

/-- 第 437 行：「结合 $b(z_0,\pi/8)<1.19$ 与 $b(z_0,\pi/6)<0.62$」（真值约 $1.18045$、$0.60947=\pi u$）。 -/
theorem bFn_z0_values : bFn zConst (π / 8) < 119 / 100 ∧ bFn zConst (π / 6) < 62 / 100 := by
  sorry

/-- 第 437 行：「在两子区间上分别有 $3(1.72)+1.19-4\pi u<g_*$ 及 $3(1.91)+0.62-4\pi u<g_*$」（两式都约为 $3.912$）。 -/
theorem case_low_bounds :
    3 * (172 / 100 : ℝ) + 119 / 100 - 4 * π * uConst < gStar ∧
      3 * (191 / 100 : ℝ) + 62 / 100 - 4 * π * uConst < gStar := by
  have hπ : (314 / 100 : ℝ) < π := lt_of_eq_of_lt (by norm_num) Real.pi_gt_d2
  have hu : uConst = 97 / 500 := rfl
  unfold gStar
  rw [hu]
  constructor <;> norm_num <;> linarith

/-! ### 第 439 行：$S=4\pi$ 含大角分支

原文：「若某角 $z\ge z_0$，经行列置换将其置于第四行，因 $\sum_{i,j}(x_i+y_j)=4S=16\pi$，有
$\Phi=\frac14\sum_{i,j}b(x_i,y_j)-4\pi u$。逐列应用命题 5.1(3) 并将四列取平均，立得 $\Phi<g_*$。」 -/

/-- 第 439 行：总角 $S=4\pi$ 时 $\Phi=\frac14\sum_{i,j}b(x_i,y_j)-4\pi u$。 -/
theorem octaPhi_eq_sum_bFn {x y : Fin 4 → ℝ} (hS : totalAngle x y = 4 * π) :
    octaPhi x y = 1 / 4 * ∑ i, ∑ j, bFn (x i) (y j) - 4 * π * uConst := by
  unfold totalAngle at hS
  unfold octaPhi bFn
  simp only [Fin.sum_univ_four] at hS ⊢
  linear_combination (-uConst) * hS

/-- 辅助：命题 5.1(3) 的证明（第 431 至 437 行，三种情形）。`prop51_three` 与第 439 行的
`octaPhi_lt_gStar_of_large` 都引用它。 -/
theorem s5b_prop51_three {s t z : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π) (hz : z ∈ Icc zConst π) :
    3 * bFn s t + bFn z t - 4 * π * uConst < gStar := by
  have hπ := Real.pi_pos
  have hz0 : zConst = 5 * π / 6 := rfl
  have hzI : z ∈ Icc 0 π := ⟨by rw [hz0] at hz; linarith [hz.1], hz.2⟩
  -- 第 435 行：$3b(s,t)+b(\pi,t)-4\pi u=G(s,t)\le C_*<g_*$
  have hG : 3 * bFn s t + bFn π t - 4 * π * uConst < gStar := by
    rw [three_bFn_add_bFn_pi]
    exact lt_of_le_of_lt (s5b_GFn_le_cStar s hs t ht) cStar_lt_gStar
  rcases le_total t (π / 8) with h1 | h1
  · have := b_band_one hs ⟨ht.1, h1⟩
    have := b_band_one hzI ⟨ht.1, h1⟩
    linarith [case_outer_bound]
  rcases le_total t (π / 3) with h2 | h2
  · have hmax := case_low_le_max ⟨h1, h2⟩ hz
    rcases le_total (bFn π t) (bFn zConst t) with hm | hm
    · rw [max_eq_right hm] at hmax
      rcases le_total t (π / 6) with h3 | h3
      · have hb := b_band_two hs ⟨h1, h3⟩
        have hz8 := bFn_z0_antitoneOn ⟨le_rfl, by linarith⟩ ⟨h1, h2⟩ h1
        have := bFn_z0_values.1
        simp only at hz8
        linarith [case_low_bounds.1]
      · have hb := b_band_three hs ⟨h3, h2⟩
        have hz6 := bFn_z0_antitoneOn ⟨by linarith, by linarith⟩ ⟨h1, h2⟩ h3
        have := bFn_z0_values.2
        simp only at hz6
        linarith [case_low_bounds.2]
    · rw [max_eq_left hm] at hmax
      linarith
  rcases le_total t (5 * π / 6) with h4 | h4
  · have := case_middle_le ⟨h2, h4⟩ hz
    linarith
  · have := b_band_four hs ⟨h4, ht.2⟩
    have := b_band_four hzI ⟨h4, ht.2⟩
    linarith [case_outer_bound]

/-- 辅助（第 439 行「逐列应用命题 5.1(3)」的列内平均）：$3f_i+f_k<c$ 对每个 $i$ 成立，则 $\sum_if_i<c$
（对 $i\ne k$ 的三式求和）。 -/
theorem s5b_sum_lt_of_three {f : Fin 4 → ℝ} {k : Fin 4} {c : ℝ} (h : ∀ i, 3 * f i + f k < c) :
    ∑ i, f i < c := by
  have hcard : (Finset.univ.erase k).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k)]
    simp
  have hne : (Finset.univ.erase k).Nonempty := Finset.card_pos.mp (by rw [hcard]; norm_num)
  have hsum := Finset.sum_lt_sum_of_nonempty hne (fun i _ => h i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.sum_const, hcard] at hsum
  simp only [nsmul_eq_mul] at hsum
  norm_num at hsum
  linarith

/-- 第 439 行的结论：归约后的八角配置（第 191 行）总角为 $4\pi$、有一角不小于 $z_0$ 时 $\Phi<g_*$。 -/
theorem octaPhi_lt_gStar_of_large {x y : Fin 4 → ℝ} (hxy : Reduced x y) (hS : totalAngle x y = 4 * π)
    (hlarge : (∃ i, zConst ≤ x i) ∨ (∃ j, zConst ≤ y j)) :
    octaPhi x y < gStar := by
  have hxI : ∀ i, x i ∈ Icc 0 π := fun i => ⟨(hxy.1 i).1, (hxy.1 i).2.le⟩
  have hyI : ∀ j, y j ∈ Icc 0 π := fun j => ⟨(hxy.2 j).1, (hxy.2 j).2.le⟩
  rw [octaPhi_eq_sum_bFn hS]
  -- 每一列（或行）的和小于 $g_*+4\pi u$，再对四列取平均
  have hfin : ∀ F : Fin 4 → Fin 4 → ℝ, (∀ i, ∑ j, F i j < gStar + 4 * π * uConst) →
      1 / 4 * ∑ i, ∑ j, F i j - 4 * π * uConst < gStar := by
    intro F hF
    have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hF i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    norm_num at this
    linarith
  rcases hlarge with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- 大角在第 $k$ 行：逐列应用命题 5.1(3)，$z=x_k$
    have hkI : x k ∈ Icc zConst π := ⟨hk, (hxI k).2⟩
    have col : ∀ j, ∑ i, bFn (x i) (y j) < gStar + 4 * π * uConst := fun j =>
      s5b_sum_lt_of_three (f := fun i => bFn (x i) (y j)) (k := k) fun i => by
        have := s5b_prop51_three (hxI i) (hyI j) hkI
        linarith
    rw [Finset.sum_comm]
    exact hfin (fun j i => bFn (x i) (y j)) col
  · -- 大角在第 $k$ 列：$b$ 对称，逐行应用命题 5.1(3)，$z=y_k$
    have hkI : y k ∈ Icc zConst π := ⟨hk, (hyI k).2⟩
    have row : ∀ i, ∑ j, bFn (x i) (y j) < gStar + 4 * π * uConst := fun i =>
      s5b_sum_lt_of_three (f := fun j => bFn (x i) (y j)) (k := k) fun j => by
        have := s5b_prop51_three (hyI j) (hxI i) hkI
        rw [s5b_bFn_comm (y j) (x i), s5b_bFn_comm (y k) (x i)] at this
        linarith
    exact hfin (fun i j => bFn (x i) (y j)) row

/-- 见证：$S=4\pi$、含一角不小于 $z_0$ 的归约配置存在（$x=(11\pi/12,\pi/12,\pi/2,\pi/2)$、$y\equiv\pi/2$），
`octaPhi_lt_gStar_of_large` 的前提可满足。 -/
theorem octaPhi_lt_gStar_of_large_witness :
    Reduced ![11 * π / 12, π / 12, π / 2, π / 2] (fun _ => π / 2) ∧
      totalAngle ![11 * π / 12, π / 12, π / 2, π / 2] (fun _ => π / 2) = 4 * π ∧
      zConst ≤ (![11 * π / 12, π / 12, π / 2, π / 2] : Fin 4 → ℝ) 0 := by
  have hπ := Real.pi_pos
  refine ⟨⟨fun i => ?_, fun j => ⟨by positivity, by linarith⟩⟩, ?_, ?_⟩
  · fin_cases i <;> simp <;> constructor <;> linarith
  · unfold totalAngle
    simp [Fin.sum_univ_four]
    ring
  · unfold zConst
    simp
    linarith

end LinearVolumeBound
