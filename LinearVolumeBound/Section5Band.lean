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
  sorry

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
  sorry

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
  sorry

/-- 第 422 行：「$x(1-x^2)$ 在 $[1/5,\sqrt3/2]$ 上凹且两端点值均大于 $1/8$，在 $[0,1/5]$ 上严格递增」。 -/
theorem cubic_shape :
    ConcaveOn ℝ (Icc (1 / 5) (Real.sqrt 3 / 2)) (fun x : ℝ => x * (1 - x ^ 2)) ∧
      1 / 8 < (1 / 5 : ℝ) * (1 - (1 / 5) ^ 2) ∧
      1 / 8 < Real.sqrt 3 / 2 * (1 - (Real.sqrt 3 / 2) ^ 2) ∧
      StrictMonoOn (fun x : ℝ => x * (1 - x ^ 2)) (Icc 0 (1 / 5)) := by
  sorry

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
  sorry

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
  sorry

/-- 第 433 行：「即 $\partial_zb(z,t)>0$。最大值在 $z=\pi$ 处取得」。 -/
theorem case_middle_le {t z : ℝ} (ht : t ∈ Icc (π / 3) (5 * π / 6)) (hz : z ∈ Icc zConst π) :
    bFn z t ≤ bFn π t := by
  sorry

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
  sorry

/-- 第 437 行：「故 $b$ 关于 $z$ 无内部极大点，只需比较 $z=\pi$（已归结为 $G$）与 $z=z_0$」。 -/
theorem case_low_le_max {t z : ℝ} (ht : t ∈ Icc (π / 8) (π / 3)) (hz : z ∈ Icc zConst π) :
    bFn z t ≤ max (bFn π t) (bFn zConst t) := by
  sorry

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
  sorry

/-- 第 437 行：「故 $b(z_0,t)$ 递减」，$t\in[\pi/8,\pi/3]$。 -/
theorem bFn_z0_antitoneOn : AntitoneOn (fun t => bFn zConst t) (Icc (π / 8) (π / 3)) := by
  sorry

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
  sorry

/-- 第 439 行的结论：归约后的八角配置（第 191 行）总角为 $4\pi$、有一角不小于 $z_0$ 时 $\Phi<g_*$。 -/
theorem octaPhi_lt_gStar_of_large {x y : Fin 4 → ℝ} (hxy : Reduced x y) (hS : totalAngle x y = 4 * π)
    (hlarge : (∃ i, zConst ≤ x i) ∨ (∃ j, zConst ≤ y j)) :
    octaPhi x y < gStar := by
  sorry

/-- 见证：$S=4\pi$、含一角不小于 $z_0$ 的归约配置存在（$x=(11\pi/12,\pi/12,\pi/2,\pi/2)$、$y\equiv\pi/2$），
`octaPhi_lt_gStar_of_large` 的前提可满足。 -/
theorem octaPhi_lt_gStar_of_large_witness :
    Reduced ![11 * π / 12, π / 12, π / 2, π / 2] (fun _ => π / 2) ∧
      totalAngle ![11 * π / 12, π / 12, π / 2, π / 2] (fun _ => π / 2) = 4 * π ∧
      zConst ≤ (![11 * π / 12, π / 12, π / 2, π / 2] : Fin 4 → ℝ) 0 := by
  sorry

end LinearVolumeBound
