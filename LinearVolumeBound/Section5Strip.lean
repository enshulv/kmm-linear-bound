module

public import LinearVolumeBound.Section5Interior

/-!
# 第 5 节：命题 5.1(2)，窄条、新边与驻点（原稿第 394 至 411 行）
-/

@[expose] public section

namespace LinearVolumeBound

open Real Set Polynomial

/-! ### 命题 5.1(2) 的证明（第 394 至 411 行） -/

/-- 辅助：$G(0,t)=4(-\Lambda(t)+ut)-3\pi u$（$\Lambda(0)=0$）。 -/
theorem s5b_GFn_zero_t (t : ℝ) :
    GFn 0 t = 4 * (-lobachevsky t + uConst * t) - 3 * π * uConst := by
  unfold GFn
  rw [zero_add, lobachevsky_zero]
  ring

/-- 辅助：$G(s,0)=3(-\Lambda(s)+us)-3\pi u$。 -/
theorem s5b_GFn_s_zero (s : ℝ) :
    GFn s 0 = 3 * (-lobachevsky s + uConst * s) - 3 * π * uConst := by
  unfold GFn
  rw [add_zero, lobachevsky_zero]
  ring

/-- 辅助：$G(\pi,t)=4(-\Lambda(t)+ut)$。 -/
theorem s5b_GFn_pi_t (t : ℝ) : GFn π t = 4 * (-lobachevsky t + uConst * t) := by
  unfold GFn
  rw [show π + t = t + π by ring, lobachevsky_add_pi, lobachevsky_pi]
  ring

/-- 辅助：$G(s,\pi)=3(-\Lambda(s)+us)+\pi u$。 -/
theorem s5b_GFn_s_pi (s : ℝ) : GFn s π = 3 * (-lobachevsky s + uConst * s) + π * uConst := by
  unfold GFn
  rw [lobachevsky_add_pi, lobachevsky_pi]
  ring

/-- 第 394 行：「在窄条 $s\le\tau$ 或 $t\le\tau$ 上，原边界由 $J$ 控制（且在 $s=\pi$ 或 $t=\pi$ 而另一角在 $[0,\tau]$ 时
可直接利用 $\Lambda\ge0$）」。窄条并集在正方形边界上的四段都小于 $18/5$。 -/
theorem strip_boundary_lt :
    (∀ t ∈ Icc 0 π, GFn 0 t < 18 / 5) ∧ (∀ s ∈ Icc 0 π, GFn s 0 < 18 / 5) ∧
      (∀ t ∈ Icc 0 tauConst, GFn π t < 18 / 5) ∧ (∀ s ∈ Icc 0 tauConst, GFn s π < 18 / 5) := by
  have hu : uConst = 97 / 500 := rfl
  have hπ : π < 315 / 100 := lt_of_lt_of_eq Real.pi_lt_d2 (by norm_num)
  have hΛ6 : lobachevsky (π / 6) < 51 / 100 := lobachevsky_pi_div_six_lt
  have hA : ∀ t, -(51 / 100 : ℝ) < lobachevsky t ∧ lobachevsky t < 51 / 100 := fun t =>
    abs_lt.mp ((abs_lobachevsky_le t).trans_lt hΛ6)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    have key := s5b_GFn_zero_t t
    rw [hu] at key
    rw [key]
    linarith [(hA t).1, ht.2]
  · intro s hs
    have key := s5b_GFn_s_zero s
    rw [hu] at key
    rw [key]
    linarith [(hA s).1, hs.2]
  · intro t ht
    have ht2 : t ≤ π / 12 := ht.2
    have hΛ0 : 0 ≤ lobachevsky t := lobachevsky_nonneg ht.1 (by linarith [Real.pi_pos])
    have key := s5b_GFn_pi_t t
    rw [hu] at key
    rw [key]
    linarith
  · intro s hs
    have hs2 : s ≤ π / 12 := hs.2
    have hΛ0 : 0 ≤ lobachevsky s := lobachevsky_nonneg hs.1 (by linarith [Real.pi_pos])
    have key := s5b_GFn_s_pi s
    rw [hu] at key
    rw [key]
    linarith

/-- 第 394 行：「前文内部驻点中仅较小正根的非补角点落入窄条且显然满足上界」。 -/
theorem stationary_in_strip {s t : ℝ} (h : IsInteriorStationaryG s t) (hmin : min s t ≤ tauConst) :
    ∃ Z ∈ Ioo (38637 / 100000 : ℝ) (38639 / 100000), quarticZ Z = 0 ∧ s = s0Of Z ∧ t = t0Of Z := by
  sorry

/-- 命题 5.1(2) 证明的存在部分：截口 $\{\min(s,t)\le\tau\}\cap[0,\pi]^2$ 是紧集，$G$ 在其上取到最大值（常规补全，与 `exists_isMaxOn_GFn` 同理）。 -/
theorem exists_isMaxOn_GFn_strip :
    ∃ s ∈ Icc 0 π, ∃ t ∈ Icc 0 π, min s t ≤ tauConst ∧
      ∀ s' ∈ Icc 0 π, ∀ t' ∈ Icc 0 π, min s' t' ≤ tauConst → GFn s' t' ≤ GFn s t := by
  have hcont : Continuous (fun p : ℝ × ℝ => GFn p.1 p.2) := by
    have := continuous_lobachevsky
    unfold GFn
    fun_prop
  have hK : IsCompact ((Icc (0 : ℝ) π ×ˢ Icc (0 : ℝ) π) ∩ {p : ℝ × ℝ | min p.1 p.2 ≤ tauConst}) :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (continuous_fst.min continuous_snd) continuous_const)
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ (Icc (0 : ℝ) π ×ˢ Icc (0 : ℝ) π) ∩
      {p : ℝ × ℝ | min p.1 p.2 ≤ tauConst} := by
    refine ⟨⟨⟨le_rfl, Real.pi_pos.le⟩, ⟨le_rfl, Real.pi_pos.le⟩⟩, ?_⟩
    show min (0 : ℝ) 0 ≤ tauConst
    rw [min_self]
    unfold tauConst
    positivity
  obtain ⟨⟨s, t⟩, hst, hmax⟩ := hK.exists_isMaxOn ⟨(0, 0), h0⟩ hcont.continuousOn
  exact ⟨s, hst.1.1, t, hst.1.2, hst.2, fun s' hs' t' ht' hm' =>
    isMaxOn_iff.mp hmax (s', t') ⟨⟨hs', ht'⟩, hm'⟩⟩

/-- 命题 5.1(2) 证明的骨架：该截口上的最大点在正方形外边界、新边 $s=\tau$ 或 $t=\tau$ 上，或是内部驻点（直线 $s+t=\pi$ 由第 362 行排除）。 -/
theorem isMaxOn_GFn_strip_cases {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π)
    (hmin : min s t ≤ tauConst)
    (hmax : ∀ s' ∈ Icc 0 π, ∀ t' ∈ Icc 0 π, min s' t' ≤ tauConst → GFn s' t' ≤ GFn s t) :
    s = 0 ∨ s = π ∨ t = 0 ∨ t = π ∨ s = tauConst ∨ t = tauConst ∨ IsInteriorStationaryG s t := by
  obtain ⟨hs0, hsπ⟩ := hs
  obtain ⟨ht0, htπ⟩ := ht
  by_cases h1 : s = 0
  · exact Or.inl h1
  by_cases h2 : s = π
  · exact Or.inr (Or.inl h2)
  by_cases h3 : t = 0
  · exact Or.inr (Or.inr (Or.inl h3))
  by_cases h4 : t = π
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  by_cases h5 : s = tauConst
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  by_cases h6 : t = tauConst
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
  right; right; right; right; right; right
  have hs' : 0 < s := lt_of_le_of_ne hs0 (Ne.symm h1)
  have hsπ' : s < π := lt_of_le_of_ne hsπ h2
  have ht' : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h3)
  have htπ' : t < π := lt_of_le_of_ne htπ h4
  have hmin' : s < tauConst ∨ t < tauConst := by
    rcases min_le_iff.mp hmin with h | h
    · exact Or.inl (lt_of_le_of_ne h h5)
    · exact Or.inr (lt_of_le_of_ne h h6)
  -- 二维：$\{(0,\pi)^2\cap\{\min<\tau\}\}$ 是开集，内部的点不是 $G$ 的局部极大点（线 $s+t=\pi$ 另排除）
  have hopen : IsOpen ((Ioo 0 π ×ˢ Ioo 0 π) ∩ {p : ℝ × ℝ | min p.1 p.2 < tauConst}) :=
    (isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_lt (continuous_fst.min continuous_snd) continuous_const)
  have hmem : ((s, t) : ℝ × ℝ) ∈ (Ioo 0 π ×ˢ Ioo 0 π) ∩ {p : ℝ × ℝ | min p.1 p.2 < tauConst} :=
    ⟨⟨⟨hs', hsπ'⟩, ⟨ht', htπ'⟩⟩, min_lt_iff.mpr hmin'⟩
  have hloc2 : IsLocalMax (fun p : ℝ × ℝ => GFn p.1 p.2) (s, t) := by
    filter_upwards [hopen.mem_nhds hmem] with p hp
    exact hmax p.1 ⟨hp.1.1.1.le, hp.1.1.2.le⟩ p.2 ⟨hp.1.2.1.le, hp.1.2.2.le⟩ hp.2.le
  have hst : s + t ≠ π := fun h => not_isLocalMax_GFn hs' ht' h hloc2
  have hsin_s : Real.sin s ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hs' hsπ').ne'
  have hsin_t : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht' htπ').ne'
  have hsin_st : Real.sin (s + t) ≠ 0 := s5b_sin_add_ne_zero hs' hsπ' ht' htπ' hst
  -- 固定 $t$ 时，$s'$ 落在 $(0,\pi)\cap\{\min(s',t)<\tau\}$ 内即属于截口
  have hVs : IsOpen (Ioo 0 π ∩ {x : ℝ | min x t < tauConst}) :=
    isOpen_Ioo.inter (isOpen_lt (continuous_id.min continuous_const) continuous_const)
  have hloc_s : IsLocalMax (fun s' => GFn s' t) s := by
    filter_upwards [hVs.mem_nhds (show s ∈ Ioo 0 π ∩ {x : ℝ | min x t < tauConst} from
      ⟨⟨hs', hsπ'⟩, min_lt_iff.mpr hmin'⟩)]
      with x hx
    exact hmax x ⟨hx.1.1.le, hx.1.2.le⟩ t ⟨ht0, htπ⟩ hx.2.le
  have hVt : IsOpen (Ioo 0 π ∩ {x : ℝ | min s x < tauConst}) :=
    isOpen_Ioo.inter (isOpen_lt (continuous_const.min continuous_id) continuous_const)
  have hloc_t : IsLocalMax (fun t' => GFn s t') t := by
    filter_upwards [hVt.mem_nhds (show t ∈ Ioo 0 π ∩ {x : ℝ | min s x < tauConst} from
      ⟨⟨ht', htπ'⟩, min_lt_iff.mpr hmin'⟩)]
      with x hx
    exact hmax s ⟨hs0, hsπ⟩ x ⟨hx.1.1.le, hx.1.2.le⟩ hx.2.le
  have E1 := hloc_s.hasDerivAt_eq_zero (hasDerivAt_GFn_fst hsin_s hsin_st)
  have E2 := hloc_t.hasDerivAt_eq_zero (hasDerivAt_GFn_snd hsin_t hsin_st)
  exact ⟨⟨hs', hsπ'⟩, ⟨ht', htπ'⟩, hst, E1, E2⟩

/-- 第 396 至 398 行的分式 $\lvert c+dy\rvert^m/(1+y^2)^{(m-1)/2}$，$c=\cos\tau$、$d=\sin\tau$；
$(1+y^2)^{(m-1)/2}$ 写成 $\sqrt{1+y^2}^{\,m-1}$。 -/
noncomputable def edgeRatio (m : ℕ) (y : ℝ) : ℝ :=
  |Real.cos tauConst + Real.sin tauConst * y| ^ m / Real.sqrt (1 + y ^ 2) ^ (m - 1)

/-- 锚点：$\mathrm{edgeRatio}_2(0)=\cos^2\tau=(2+\sqrt3)/4\approx0.9330$。 -/
theorem edgeRatio_two_zero : 93 / 100 < edgeRatio 2 0 ∧ edgeRatio 2 0 < 94 / 100 := by
  sorry

/-- 锚点：$\mathrm{edgeRatio}_2(1)=(c+d)^2/\sqrt2=\frac32/\sqrt2\approx1.06066$（钉住 $\sqrt{1+y^2}$ 因子）。 -/
theorem edgeRatio_two_one : 106 / 100 < edgeRatio 2 1 ∧ edgeRatio 2 1 < 1061 / 1000 := by
  sorry

/-- 第 396 至 400 行，$t=\tau$ 的新边：「沿 $v$ 的导数符号与 $A\frac{\lvert c+dy\rvert^m}{(1+y^2)^{(m-1)/2}}-1$ 相同」，
$(m,A)=(2,2a)$、$y=\cot v$。写成导数等于 $3\log(2a\cdot\mathrm{edgeRatio}_2(\cot v))$。 -/
theorem hasDerivAt_GFn_edge_t {v : ℝ} (hv : v ∈ Ioo 0 π) (hvt : v + tauConst ≠ π) :
    HasDerivAt (fun v' => GFn v' tauConst)
      (3 * Real.log (2 * aConst * edgeRatio 2 (Real.cot v))) v := by
  sorry

/-- 同上，$s=\tau$ 的新边：$(m,A)=(3,4a^2)$，导数等于 $2\log(4a^2\cdot\mathrm{edgeRatio}_3(\cot v))$。 -/
theorem hasDerivAt_GFn_edge_s {v : ℝ} (hv : v ∈ Ioo 0 π) (hvt : tauConst + v ≠ π) :
    HasDerivAt (fun v' => GFn tauConst v')
      (2 * Real.log (4 * aConst ^ 2 * edgeRatio 3 (Real.cot v))) v := by
  sorry

/-- 第 402 行：「除去零点 $y=-X$，该分式的对数导数为 $[y^2-(m-1)Xy+m]/[(X+y)(1+y^2)]$」，$X=\cot\tau$。 -/
theorem hasDerivAt_log_edgeRatio {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : y ≠ -Real.cot tauConst) :
    HasDerivAt (fun y' => Real.log (edgeRatio m y'))
      ((y ^ 2 - ((m : ℝ) - 1) * Real.cot tauConst * y + m) /
        ((Real.cot tauConst + y) * (1 + y ^ 2))) y := by
  sorry

/-- 第 402 行：「故分式在 $y<-X$ 上递减、在 $-X<y<0$ 上递增」。 -/
theorem edgeRatio_mono {m : ℕ} (hm : 1 ≤ m) :
    StrictAntiOn (edgeRatio m) (Iio (-Real.cot tauConst)) ∧
      StrictMonoOn (edgeRatio m) (Ioo (-Real.cot tauConst) 0) := by
  sorry

/-- 第 402 行的数值：$c>24/25$、$d>1/4$、$a>1$。 -/
theorem cos_sin_tau_a_bounds : 24 / 25 < Real.cos tauConst ∧ 1 / 4 < Real.sin tauConst ∧ 1 < aConst := by
  sorry

/-- 第 402 行：「分子二次式的较大根（$m=2,3$ 时分别落在 $[3,13/4]$ 与 $[7,29/4]$）」。二次式
$y^2-(m-1)Xy+m$ 的较大根是 $\bigl((m-1)X+\sqrt{(m-1)^2X^2-4m}\bigr)/2$。 -/
theorem edge_quadratic_larger_root :
    (Real.cot tauConst + Real.sqrt (Real.cot tauConst ^ 2 - 8)) / 2 ∈ Icc (3 : ℝ) (13 / 4) ∧
      (2 * Real.cot tauConst + Real.sqrt ((2 * Real.cot tauConst) ^ 2 - 12)) / 2 ∈ Icc (7 : ℝ) (29 / 4) := by
  sorry

/-- 第 402 行：「在 $y\ge0$ 上，分式乘以 $A$ 恒大于 $1$」。 -/
theorem one_lt_edgeRatio_of_nonneg {y : ℝ} (hy : 0 ≤ y) :
    1 < 2 * aConst * edgeRatio 2 y ∧ 1 < 4 * aConst ^ 2 * edgeRatio 3 y := by
  sorry

/-- 第 404 行：「每条新边至多有一个内部极大点且落于 $-X<y<0$」，$t=\tau$ 的新边。 -/
theorem edge_t_localMax {v w : ℝ} (hv : v ∈ Ioo 0 π) (hw : w ∈ Ioo 0 π)
    (hmv : IsLocalMax (fun v' => GFn v' tauConst) v) (hmw : IsLocalMax (fun v' => GFn v' tauConst) w) :
    -Real.cot tauConst < Real.cot v ∧ Real.cot v < 0 ∧ v = w := by
  sorry

/-- 同上，$s=\tau$ 的新边。 -/
theorem edge_s_localMax {v w : ℝ} (hv : v ∈ Ioo 0 π) (hw : w ∈ Ioo 0 π)
    (hmv : IsLocalMax (fun v' => GFn tauConst v') v) (hmw : IsLocalMax (fun v' => GFn tauConst v') w) :
    -Real.cot tauConst < Real.cot v ∧ Real.cot v < 0 ∧ v = w := by
  sorry

/-- 第 404 至 409 行表第一行：「代入驻点方程定位」，$t=\tau$ 时内部极大点 $v\in(2.289,2.290)$（真值约 $2.289258$）。 -/
theorem edge_t_stationary_mem {v : ℝ} (hv : v ∈ Ioo 0 π) (hX : -Real.cot tauConst < Real.cot v)
    (h0 : Real.cot v < 0) (heq : 2 * aConst * edgeRatio 2 (Real.cot v) = 1) :
    v ∈ Ioo (2289 / 1000 : ℝ) (2290 / 1000) := by
  sorry

/-- 表第一行的值：「内部极大值上界 $23/10+1/100$」（真值约 $2.29623$）。 -/
theorem edge_t_stationary_le {v : ℝ} (hv : v ∈ Ioo (2289 / 1000 : ℝ) (2290 / 1000))
    (heq : 2 * aConst * edgeRatio 2 (Real.cot v) = 1) :
    GFn v tauConst ≤ 23 / 10 + 1 / 100 := by
  sorry

/-- 表第二行：$s=\tau$ 时内部极大点 $v\in(2.365,2.367)$（真值约 $2.365952$）。 -/
theorem edge_s_stationary_mem {v : ℝ} (hv : v ∈ Ioo 0 π) (hX : -Real.cot tauConst < Real.cot v)
    (h0 : Real.cot v < 0) (heq : 4 * aConst ^ 2 * edgeRatio 3 (Real.cot v) = 1) :
    v ∈ Ioo (2365 / 1000 : ℝ) (2367 / 1000) := by
  sorry

/-- 表第二行的值：「内部极大值上界 $18/5$」（真值约 $3.57820$）。这里写严格不等号：第 411 行的结论 $G<18/5$ 需要它。 -/
theorem edge_s_stationary_lt {v : ℝ} (hv : v ∈ Ioo (2365 / 1000 : ℝ) (2367 / 1000))
    (heq : 4 * aConst ^ 2 * edgeRatio 3 (Real.cot v) = 1) :
    GFn tauConst v < 18 / 5 := by
  sorry

/-- 见证：两条新边的驻点方程在表中区间内有解（`edge_t_stationary_le` 等的前提可满足）。 -/
theorem edge_stationary_witness :
    (∃ v ∈ Ioo (2289 / 1000 : ℝ) (2290 / 1000), 2 * aConst * edgeRatio 2 (Real.cot v) = 1) ∧
      (∃ v ∈ Ioo (2365 / 1000 : ℝ) (2367 / 1000), 4 * aConst ^ 2 * edgeRatio 3 (Real.cot v) = 1) := by
  sorry

end LinearVolumeBound
