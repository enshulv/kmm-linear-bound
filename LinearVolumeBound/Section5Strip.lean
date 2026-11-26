module

public import LinearVolumeBound.Section5Boundary
public import LinearVolumeBound.Section5NumericN3

/-!
# 第 5 节：命题 5.1(2)，窄条、新边与驻点（原稿第 394 至 411 行）
-/

@[expose] public section

namespace LinearVolumeBound

open Real Set Polynomial

/-! ### 命题 5.1(2) 的证明（第 394 至 411 行） -/

/-- 第 394 行：「在窄条 $s\le\tau$ 或 $t\le\tau$ 上，原边界由 $J$ 控制（且在 $s=\pi$ 或 $t=\pi$ 而另一角在 $[0,\tau]$ 时
可直接利用 $\Lambda\ge0$）」。窄条并集在正方形边界上的四段都小于 $18/5$。 -/
theorem strip_boundary_lt :
    (∀ t ∈ Icc 0 π, GFn 0 t < 18 / 5) ∧ (∀ s ∈ Icc 0 π, GFn s 0 < 18 / 5) ∧
      (∀ t ∈ Icc 0 tauConst, GFn π t < 18 / 5) ∧ (∀ s ∈ Icc 0 tauConst, GFn s π < 18 / 5) := by
  have hu : uConst = 97 / 500 := rfl
  have hπ : π < 315 / 100 := lt_of_lt_of_eq Real.pi_lt_d2 (by norm_num)
  obtain ⟨hJ, hMeq, -⟩ := JFn_le_MConst
  -- $M=\Lambda(\beta)+u(\pi-\beta)<\Lambda(\pi/6)+\pi u$（$\beta\ge0$，$\lvert\Lambda\rvert\le\Lambda(\pi/6)<51/100$）
  have hβ0 : 0 ≤ betaConst := Real.arcsin_nonneg.mpr (by have := s5b_aConst_pos; positivity)
  have hΛβ : lobachevsky betaConst < 51 / 100 :=
    (le_abs_self _).trans_lt ((abs_lobachevsky_le _).trans_lt lobachevsky_pi_div_six_lt)
  have hM : MConst < 51 / 100 + π * uConst := by
    rw [hMeq, hu]
    nlinarith
  -- $s=\pi$ 或 $t=\pi$、另一角在 $[0,\tau]$ 时用 $\Lambda\ge0$：$J(x)\le ux\le u\tau$
  have hJτ : ∀ x ∈ Icc 0 tauConst, JFn x ≤ uConst * (π / 12) := by
    intro x hx
    have hx2 : x ≤ π / 12 := hx.2
    have hΛ0 : 0 ≤ lobachevsky x := lobachevsky_nonneg hx.1 (by linarith [Real.pi_pos])
    unfold JFn
    rw [hu] at *
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [(GFn_edges 0 t).2.1]
    rw [hu] at hM ⊢
    linarith [hJ t ht, Real.pi_pos]
  · intro s hs
    rw [(GFn_edges s 0).2.2.2]
    rw [hu] at hM ⊢
    linarith [hJ s hs, Real.pi_pos]
  · intro t ht
    rw [(GFn_edges 0 t).1]
    have := hJτ t ht
    rw [hu] at this
    linarith
  · intro s hs
    rw [(GFn_edges s 0).2.2.1]
    have := hJτ s hs
    rw [hu] at this ⊢
    linarith

/-- 辅助：$0<\tau<\pi/2$。 -/
theorem s5b_tau_pos : 0 < tauConst := by unfold tauConst; positivity

theorem s5b_tau_lt_pi_div_two : tauConst < π / 2 := by unfold tauConst; linarith [Real.pi_pos]

theorem s5b_tau_lt_pi : tauConst < π := by linarith [s5b_tau_lt_pi_div_two, Real.pi_pos]

theorem s5b_sin_tau_pos : 0 < Real.sin tauConst :=
  Real.sin_pos_of_pos_of_lt_pi s5b_tau_pos s5b_tau_lt_pi

theorem s5b_cot_tau_pos : 0 < Real.cot tauConst := by
  rw [Real.cot_eq_cos_div_sin]
  exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [s5b_tau_pos, Real.pi_pos],
    s5b_tau_lt_pi_div_two⟩) s5b_sin_tau_pos

/-- 辅助：$s\in(0,\pi)$、$s=\arccos c$ 时 $\cos s=c$（$c$ 落在 $[-1,1]$ 外时 $\arccos c\in\{0,\pi\}$）。 -/
theorem s5b_cos_eq_of_eq_arccos {s c : ℝ} (hs : s ∈ Ioo 0 π) (h : s = Real.arccos c) :
    Real.cos s = c := by
  have h1 : -1 ≤ c := by
    by_contra hc
    push Not at hc
    rw [Real.arccos_of_le_neg_one hc.le] at h
    linarith [hs.2]
  have h2 : c ≤ 1 := by
    by_contra hc
    push Not at hc
    rw [Real.arccos_of_one_le hc.le] at h
    linarith [hs.1]
  rw [h, Real.cos_arccos h1 h2]

/-- 第 394 行：「前文内部驻点中仅较小正根的非补角点落入窄条且显然满足上界」。 -/
theorem stationary_in_strip {s t : ℝ} (h : IsInteriorStationaryG s t) (hmin : min s t ≤ tauConst) :
    ∃ Z ∈ Ioo (38637 / 100000 : ℝ) (38639 / 100000), quarticZ Z = 0 ∧ s = s0Of Z ∧ t = t0Of Z := by
  obtain ⟨Z, hZ, hq, hcase⟩ := stationary_eq_s0_t0 h
  have hs : s ∈ Ioo 0 π := h.1
  have ht : t ∈ Ioo 0 π := h.2.1
  -- $\cos\tau>\cos(\pi/6)=\sqrt3/2>17/20$
  have hcτ : 17 / 20 < Real.cos tauConst := by
    have h1 : Real.cos (π / 6) < Real.cos tauConst := by
      unfold tauConst
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])
    have h2 : (17 / 10 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    rw [Real.cos_pi_div_six] at h1
    linarith
  have hτ0 := s5b_tau_pos
  have hτπ := s5b_tau_lt_pi
  -- $\cos x<17/20<\cos\tau$ 推出 $x>\tau$
  have big : ∀ x ∈ Ioo 0 π, Real.cos x < 17 / 20 → tauConst < x := by
    intro x hx hc
    by_contra hle
    push Not at hle
    have := Real.cos_le_cos_of_nonneg_of_le_pi hx.1.le hτπ.le hle
    linarith
  have hnot : ¬ (tauConst < s ∧ tauConst < t) := fun ⟨h1, h2⟩ => by
    have := lt_min h1 h2
    linarith
  have hsqrt : 0 < Real.sqrt Z := Real.sqrt_pos.mpr hZ
  have hc1 : 0 < (Z ^ 2 + 1 - Z) / (2 * Z) := div_pos (by nlinarith [sq_nonneg (Z - 1)]) (by positivity)
  -- 补角情形：$\cos s=-\cos s_0$、$\cos t=-\cos t_0$
  have hpi_sub : ∀ x c : ℝ, x ∈ Ioo 0 π → x = π - Real.arccos c → Real.cos x = -c := by
    intro x c hx hxc
    have hmem : π - x ∈ Ioo 0 π := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have := s5b_cos_eq_of_eq_arccos hmem (by linarith)
    rw [Real.cos_pi_sub] at this
    linarith
  rcases quarticZ_pos_root_mem hZ hq with hZ1 | hZ2
  · have hc2 : 0 < (Z + 1 - Z ^ 2) / (2 * Real.sqrt Z) :=
      div_pos (by nlinarith [hZ1.1, hZ1.2]) (by positivity)
    rcases hcase with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
    · exact ⟨Z, hZ1, hq, h1, h2⟩
    · exfalso
      apply hnot
      exact ⟨big s hs (by rw [hpi_sub s _ hs h1]; linarith),
        big t ht (by rw [hpi_sub t _ ht h2]; linarith)⟩
  · have hc1' : (Z ^ 2 + 1 - Z) / (2 * Z) < 17 / 20 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [hZ2.1, hZ2.2]
    have hc2 : (Z + 1 - Z ^ 2) / (2 * Real.sqrt Z) < 0 :=
      div_neg_of_neg_of_pos (by nlinarith [hZ2.1, hZ2.2]) (by positivity)
    have hsq1 : 1 ≤ Real.sqrt Z := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt (by linarith [hZ2.1])
    have hc2' : -(17 / 20) < (Z + 1 - Z ^ 2) / (2 * Real.sqrt Z) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith [hZ2.1, hZ2.2]
    exfalso
    apply hnot
    rcases hcase with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
    · exact ⟨big s hs (by rw [s5b_cos_eq_of_eq_arccos hs h1]; linarith),
        big t ht (by rw [s5b_cos_eq_of_eq_arccos ht h2]; linarith)⟩
    · exact ⟨big s hs (by rw [hpi_sub s _ hs h1]; linarith),
        big t ht (by rw [hpi_sub t _ ht h2]; linarith)⟩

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
  have h3 := s5n3_sqrt_three_bounds
  have he : edgeRatio 2 0 = 1 / 2 + Real.sqrt 3 / 4 := by
    unfold edgeRatio
    rw [mul_zero, add_zero, sq_abs, s5n3_cos_tau_sq]
    norm_num
  rw [he]
  constructor <;> linarith

/-- 锚点：$\mathrm{edgeRatio}_2(1)=(c+d)^2/\sqrt2=\frac32/\sqrt2\approx1.06066$（钉住 $\sqrt{1+y^2}$ 因子）。 -/
theorem edgeRatio_two_one : 106 / 100 < edgeRatio 2 1 ∧ edgeRatio 2 1 < 1061 / 1000 := by
  -- $(c+d)^2=1+2cd=1+\sin(\pi/6)=3/2$
  have hcd : (Real.cos tauConst + Real.sin tauConst) ^ 2 = 3 / 2 := by
    have h2 : 2 * Real.sin tauConst * Real.cos tauConst = 1 / 2 := by
      rw [← Real.sin_two_mul, show 2 * tauConst = π / 6 by unfold tauConst; ring,
        Real.sin_pi_div_six]
    nlinarith [Real.sin_sq_add_cos_sq tauConst]
  have he : edgeRatio 2 1 = 3 / 2 / Real.sqrt 2 := by
    unfold edgeRatio
    rw [mul_one, sq_abs, hcd]
    norm_num
  have h2a : (141421 / 100000 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h2b : Real.sqrt 2 < 141422 / 100000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h20 : 0 < Real.sqrt 2 := by linarith
  rw [he]
  constructor
  · rw [lt_div_iff₀ h20]
    linarith
  · rw [div_lt_iff₀ h20]
    linarith

/-- 辅助：$\sin v>0$ 时 $2a\cdot\mathrm{edgeRatio}_2(\cot v)=2a\sin^2(v+\tau)/\sin v$。 -/
theorem s5b_edgeRatio_two_cot {v : ℝ} (hv : 0 < Real.sin v) :
    2 * aConst * edgeRatio 2 (Real.cot v) =
      2 * aConst * Real.sin (v + tauConst) ^ 2 / Real.sin v := by
  unfold edgeRatio
  rw [s5b_sqrt_one_add_cot_sq hv, mul_comm (Real.sin tauConst) (Real.cot v),
    s5b_cos_add_cot_mul_sin hv.ne', sq_abs]
  norm_num
  field_simp

/-- 辅助：$\sin v>0$ 时 $4a^2\cdot\mathrm{edgeRatio}_3(\cot v)=4a^2\lvert\sin(\tau+v)\rvert^3/\sin v$。 -/
theorem s5b_edgeRatio_three_cot {v : ℝ} (hv : 0 < Real.sin v) :
    4 * aConst ^ 2 * edgeRatio 3 (Real.cot v) =
      4 * aConst ^ 2 * |Real.sin (tauConst + v)| ^ 3 / Real.sin v := by
  unfold edgeRatio
  rw [s5b_sqrt_one_add_cot_sq hv, mul_comm (Real.sin tauConst) (Real.cot v),
    s5b_cos_add_cot_mul_sin hv.ne', abs_div, abs_of_pos hv, add_comm v tauConst]
  norm_num
  field_simp

/-- 辅助：$\log\frac{4a^2\lvert\sin w\rvert^3}{\sin v}=-\log\lvert2\sin v\rvert+3\log\lvert2\sin w\rvert+2u$，前提 $\sin v>0$、$\sin w\ne0$。 -/
theorem s5b_log_edge_s_form {v w : ℝ} (hv : 0 < Real.sin v) (hw : Real.sin w ≠ 0) :
    Real.log (4 * aConst ^ 2 * |Real.sin w| ^ 3 / Real.sin v) =
      -Real.log |2 * Real.sin v| + 3 * Real.log |2 * Real.sin w| + 2 * uConst := by
  have ha0 := s5b_aConst_pos
  have hA : Real.log aConst = uConst := Real.log_exp _
  have hw' : 0 < |Real.sin w| := abs_pos.mpr hw
  rw [Real.log_div (by positivity) hv.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow, hA,
    abs_mul, abs_mul, abs_two, abs_of_pos hv, Real.log_mul two_ne_zero hv.ne',
    Real.log_mul two_ne_zero hw'.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  ring

/-- 第 396 至 400 行，$t=\tau$ 的新边：「沿 $v$ 的导数符号与 $A\frac{\lvert c+dy\rvert^m}{(1+y^2)^{(m-1)/2}}-1$ 相同」，
$(m,A)=(2,2a)$、$y=\cot v$。写成导数等于 $3\log(2a\cdot\mathrm{edgeRatio}_2(\cot v))$。 -/
theorem hasDerivAt_GFn_edge_t {v : ℝ} (hv : v ∈ Ioo 0 π) (hvt : v + tauConst ≠ π) :
    HasDerivAt (fun v' => GFn v' tauConst)
      (3 * Real.log (2 * aConst * edgeRatio 2 (Real.cot v))) v := by
  have hs : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi hv.1 hv.2
  have hst : Real.sin (v + tauConst) ≠ 0 :=
    s5b_sin_add_ne_zero hv.1 hv.2 s5b_tau_pos s5b_tau_lt_pi hvt
  refine (hasDerivAt_GFn_fst hs.ne' hst).congr_deriv ?_
  rw [s5b_edgeRatio_two_cot hs, s5b_log_bFn_form hs hst]
  ring

/-- 同上，$s=\tau$ 的新边：$(m,A)=(3,4a^2)$，导数等于 $2\log(4a^2\cdot\mathrm{edgeRatio}_3(\cot v))$。 -/
theorem hasDerivAt_GFn_edge_s {v : ℝ} (hv : v ∈ Ioo 0 π) (hvt : tauConst + v ≠ π) :
    HasDerivAt (fun v' => GFn tauConst v')
      (2 * Real.log (4 * aConst ^ 2 * edgeRatio 3 (Real.cot v))) v := by
  have hs : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi hv.1 hv.2
  have hst : Real.sin (tauConst + v) ≠ 0 :=
    s5b_sin_add_ne_zero s5b_tau_pos s5b_tau_lt_pi hv.1 hv.2 hvt
  refine (hasDerivAt_GFn_snd hs.ne' hst).congr_deriv ?_
  rw [s5b_edgeRatio_three_cot hs, s5b_log_edge_s_form hs hst]
  ring

/-- 辅助：$y\ne-\cot\tau$ 时 $\cos\tau+\sin\tau\cdot y\ne0$。 -/
theorem s5b_edge_ne_zero {y : ℝ} (hy : y ≠ -Real.cot tauConst) :
    Real.cos tauConst + Real.sin tauConst * y ≠ 0 := by
  intro h
  apply hy
  rw [Real.cot_eq_cos_div_sin]
  field_simp [s5b_sin_tau_pos.ne']
  linarith

/-- 辅助：$y<0$ 时分子二次式 $y^2-(m-1)Xy+m$ 为正（$X=\cot\tau>0$，$m\ge1$）。 -/
theorem s5b_edge_num_pos {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : y < 0) :
    0 < y ^ 2 - ((m : ℝ) - 1) * Real.cot tauConst * y + m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : 0 ≤ ((m : ℝ) - 1) * Real.cot tauConst * (-y) :=
    mul_nonneg (mul_nonneg (by linarith) s5b_cot_tau_pos.le) (by linarith)
  nlinarith [sq_nonneg y]
/-- 第 402 行：「除去零点 $y=-X$，该分式的对数导数为 $[y^2-(m-1)Xy+m]/[(X+y)(1+y^2)]$」，$X=\cot\tau$。 -/
theorem hasDerivAt_log_edgeRatio {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : y ≠ -Real.cot tauConst) :
    HasDerivAt (fun y' => Real.log (edgeRatio m y'))
      ((y ^ 2 - ((m : ℝ) - 1) * Real.cot tauConst * y + m) /
        ((Real.cot tauConst + y) * (1 + y ^ 2))) y := by
  have hX : Real.cot tauConst = Real.cos tauConst / Real.sin tauConst := Real.cot_eq_cos_div_sin _
  rw [hX]
  exact s5b_hasDerivAt_log_ratio s5b_sin_tau_pos hm (s5b_edge_ne_zero hy)

/-- 辅助（第 402 行的对数导数）：$[a,b]$ 不含 $-X$、`hasDerivAt_log_edgeRatio` 给出的导数在 $(a,b)$ 上为正时，
分式严格递增。 -/
theorem s5n3_edgeRatio_lt_of_deriv_pos {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (hab : a < b)
    (hne : ∀ z ∈ Icc a b, z ≠ -Real.cot tauConst)
    (hpos : ∀ z ∈ Ioo a b, 0 < (z ^ 2 - ((m : ℝ) - 1) * Real.cot tauConst * z + m) /
      ((Real.cot tauConst + z) * (1 + z ^ 2))) :
    edgeRatio m a < edgeRatio m b := by
  have hder := fun z (hz : z ∈ Icc a b) => hasDerivAt_log_edgeRatio hm (hne z hz)
  have hlog := s5b_lt_of_hasDerivAt_pos hab
    (fun z hz => (hder z hz).continuousAt.continuousWithinAt)
    (fun z hz => hder z (Ioo_subset_Icc_self hz)) hpos
  exact (Real.log_lt_log_iff (s5b_ratio_pos (s5b_edge_ne_zero (hne a ⟨le_rfl, hab.le⟩)))
    (s5b_ratio_pos (s5b_edge_ne_zero (hne b ⟨hab.le, le_rfl⟩)))).mp hlog

/-- 辅助：同上，导数在 $(a,b)$ 上为负时分式严格递减。 -/
theorem s5n3_edgeRatio_lt_of_deriv_neg {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (hab : a < b)
    (hne : ∀ z ∈ Icc a b, z ≠ -Real.cot tauConst)
    (hneg : ∀ z ∈ Ioo a b, (z ^ 2 - ((m : ℝ) - 1) * Real.cot tauConst * z + m) /
      ((Real.cot tauConst + z) * (1 + z ^ 2)) < 0) :
    edgeRatio m b < edgeRatio m a := by
  have hder := fun z (hz : z ∈ Icc a b) => hasDerivAt_log_edgeRatio hm (hne z hz)
  have hlog := s5b_lt_of_hasDerivAt_neg hab
    (fun z hz => (hder z hz).continuousAt.continuousWithinAt)
    (fun z hz => hder z (Ioo_subset_Icc_self hz)) hneg
  exact (Real.log_lt_log_iff (s5b_ratio_pos (s5b_edge_ne_zero (hne b ⟨hab.le, le_rfl⟩)))
    (s5b_ratio_pos (s5b_edge_ne_zero (hne a ⟨le_rfl, hab.le⟩)))).mp hlog

/-- 第 402 行：「故分式在 $y<-X$ 上递减、在 $-X<y<0$ 上递增」。 -/
theorem edgeRatio_mono {m : ℕ} (hm : 1 ≤ m) :
    StrictAntiOn (edgeRatio m) (Iio (-Real.cot tauConst)) ∧
      StrictMonoOn (edgeRatio m) (Ioo (-Real.cot tauConst) 0) := by
  have hX := s5b_cot_tau_pos
  constructor
  · intro y1 _ y2 hy2 h12
    have hy2' : y2 < -Real.cot tauConst := hy2
    exact s5n3_edgeRatio_lt_of_deriv_neg hm h12
      (fun z hz => (show z < -Real.cot tauConst by linarith [hz.2]).ne)
      (fun z hz => div_neg_of_pos_of_neg (s5b_edge_num_pos hm (by linarith [hz.2]))
        (mul_neg_of_neg_of_pos (by linarith [hz.2]) (by positivity)))
  · intro y1 hy1 y2 hy2 h12
    exact s5n3_edgeRatio_lt_of_deriv_pos hm h12
      (fun z hz => (show -Real.cot tauConst < z by linarith [hz.1, hy1.1]).ne')
      (fun z hz => div_pos (s5b_edge_num_pos hm (by linarith [hz.2, hy2.2]))
        (mul_pos (by linarith [hz.1, hy1.1]) (by positivity)))

/-- 第 402 行的数值：$c>24/25$、$d>1/4$、$a>1$。 -/
theorem cos_sin_tau_a_bounds : 24 / 25 < Real.cos tauConst ∧ 1 / 4 < Real.sin tauConst ∧ 1 < aConst := by
  obtain ⟨hc, -, hs, -⟩ := s5n3_cos_sin_tau_bounds
  obtain ⟨ha, -⟩ := aConst_bounds
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- 第 402 行：「分子二次式的较大根（$m=2,3$ 时分别落在 $[3,13/4]$ 与 $[7,29/4]$）」。二次式
$y^2-(m-1)Xy+m$ 的较大根是 $\bigl((m-1)X+\sqrt{(m-1)^2X^2-4m}\bigr)/2$。 -/
theorem edge_quadratic_larger_root :
    (Real.cot tauConst + Real.sqrt (Real.cot tauConst ^ 2 - 8)) / 2 ∈ Icc (3 : ℝ) (13 / 4) ∧
      (2 * Real.cot tauConst + Real.sqrt ((2 * Real.cot tauConst) ^ 2 - 12)) / 2 ∈ Icc (7 : ℝ) (29 / 4) := by
  obtain ⟨hX1, hX2⟩ := s5n3_cot_tau_bounds
  set X := Real.cot tauConst
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have : 6 - X ≤ Real.sqrt (X ^ 2 - 8) := Real.le_sqrt_of_sq_le (by nlinarith)
    linarith
  · have : Real.sqrt (X ^ 2 - 8) ≤ 13 / 2 - X :=
      (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
    linarith
  · have : 14 - 2 * X ≤ Real.sqrt ((2 * X) ^ 2 - 12) := Real.le_sqrt_of_sq_le (by nlinarith)
    linarith
  · have : Real.sqrt ((2 * X) ^ 2 - 12) ≤ 29 / 2 - 2 * X :=
      (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
    linarith

/-- 辅助（第 402 行「对数导数的符号就是分子二次式的符号」）：$0\le a\le b$、分子二次式在 $(a,b)$ 上为正时，
分式在 $[a,b]$ 上不减（由 `hasDerivAt_log_edgeRatio`）。 -/
theorem s5n3_edgeRatio_le_of_num_pos {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hnum : ∀ z ∈ Ioo a b, 0 < z ^ 2 - ((m : ℝ) - 1) * Real.cot tauConst * z + m) :
    edgeRatio m a ≤ edgeRatio m b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hX := s5b_cot_tau_pos
  exact (s5n3_edgeRatio_lt_of_deriv_pos hm hlt
    (fun z hz => (show -Real.cot tauConst < z by linarith [hz.1]).ne')
    (fun z hz => div_pos (hnum z hz) (mul_pos (by linarith [hz.1]) (by positivity)))).le

/-- 辅助：$0\le a\le b$、分子二次式在 $(a,b)$ 上为负时，分式在 $[a,b]$ 上不增（由 `hasDerivAt_log_edgeRatio`）。 -/
theorem s5n3_edgeRatio_le_of_num_neg {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hnum : ∀ z ∈ Ioo a b, z ^ 2 - ((m : ℝ) - 1) * Real.cot tauConst * z + m < 0) :
    edgeRatio m b ≤ edgeRatio m a := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hX := s5b_cot_tau_pos
  exact (s5n3_edgeRatio_lt_of_deriv_neg hm hlt
    (fun z hz => (show -Real.cot tauConst < z by linarith [hz.1]).ne')
    (fun z hz => div_neg_of_neg_of_pos (hnum z hz) (mul_pos (by linarith [hz.1]) (by positivity)))).le

/-- 辅助（第 402 行「最小值在 $y=0$ 或较大根处」）：分子二次式 $y^2-(m-1)Xy+m$ 的两根为
$r_\pm=((m-1)X\pm s)/2$（$s\ge0$，$s^2$ 为判别式）时，$y\ge0$ 上的分式不小于它在 $0$ 与 $r_+$ 两处的较小值。 -/
theorem s5n3_edgeRatio_ge_min {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s ^ 2 = (((m : ℝ) - 1) * Real.cot tauConst) ^ 2 - 4 * m) {y : ℝ} (hy : 0 ≤ y) :
    min (edgeRatio m 0) (edgeRatio m ((((m : ℝ) - 1) * Real.cot tauConst + s) / 2)) ≤
      edgeRatio m y := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hP0 : 0 ≤ ((m : ℝ) - 1) * Real.cot tauConst := mul_nonneg (by linarith) s5b_cot_tau_pos.le
  -- 分子二次式分解为 $(z-r_-)(z-r_+)$
  have hfac : ∀ z : ℝ, z ^ 2 - ((m : ℝ) - 1) * Real.cot tauConst * z + m =
      (z - (((m : ℝ) - 1) * Real.cot tauConst - s) / 2) *
        (z - (((m : ℝ) - 1) * Real.cot tauConst + s) / 2) := by
    intro z
    linear_combination (1 / 4 : ℝ) * hs
  set r1 := (((m : ℝ) - 1) * Real.cot tauConst - s) / 2
  set r2 := (((m : ℝ) - 1) * Real.cot tauConst + s) / 2
  have hr12 : r1 ≤ r2 := by simp only [r1, r2]; linarith
  rcases le_or_gt y r1 with h1 | h1
  · refine (min_le_left _ _).trans (s5n3_edgeRatio_le_of_num_pos hm le_rfl hy fun z hz => ?_)
    rw [hfac]
    exact mul_pos_of_neg_of_neg (by linarith [hz.2]) (by linarith [hz.2])
  rcases le_or_gt y r2 with h2 | h2
  · refine (min_le_right _ _).trans (s5n3_edgeRatio_le_of_num_neg hm hy h2 fun z hz => ?_)
    rw [hfac]
    exact mul_neg_of_pos_of_neg (by linarith [hz.1]) (by linarith [hz.2])
  · refine (min_le_right _ _).trans
      (s5n3_edgeRatio_le_of_num_pos hm (by simp only [r2]; linarith) h2.le fun z hz => ?_)
    rw [hfac]
    exact mul_pos (by linarith [hz.1]) (by linarith [hz.1])

/-- 第 402 行：「在 $y\ge0$ 上，分式乘以 $A$ 恒大于 $1$」。 -/
theorem one_lt_edgeRatio_of_nonneg {y : ℝ} (hy : 0 ≤ y) :
    1 < 2 * aConst * edgeRatio 2 y ∧ 1 < 4 * aConst ^ 2 * edgeRatio 3 y := by
  obtain ⟨hc, hd, ha⟩ := cos_sin_tau_a_bounds
  obtain ⟨⟨hr2a, hr2b⟩, ⟨hr3a, hr3b⟩⟩ := edge_quadratic_larger_root
  obtain ⟨hX1, -⟩ := s5n3_cot_tau_bounds
  set X := Real.cot tauConst with hXdef
  set c := Real.cos tauConst
  set d := Real.sin tauConst
  -- 端点 $y=0$：分式等于 $c^m$
  have h0 : ∀ m : ℕ, edgeRatio m 0 = c ^ m := by
    intro m
    unfold edgeRatio
    rw [mul_zero, add_zero, abs_of_pos (by linarith)]
    norm_num
    rfl
  -- 较大根 $r$ 处：$c+dr>24/25+r/4$
  have hnum : ∀ r : ℝ, 0 < r → 24 / 25 + r / 4 < c + d * r := fun r hr => by nlinarith
  constructor
  · have hs : Real.sqrt (X ^ 2 - 8) ^ 2 = ((((2 : ℕ) : ℝ) - 1) * X) ^ 2 - 4 * ((2 : ℕ) : ℝ) := by
      rw [Real.sq_sqrt (by nlinarith)]
      norm_num
    have hmin := s5n3_edgeRatio_ge_min (m := 2) (by norm_num) (Real.sqrt_nonneg _) hs hy
    rw [show (((2 : ℕ) : ℝ) - 1) * X = X by norm_num] at hmin
    set r := (X + Real.sqrt (X ^ 2 - 8)) / 2
    have hr : edgeRatio 2 r = (c + d * r) ^ 2 / Real.sqrt (1 + r ^ 2) := by
      unfold edgeRatio
      rw [sq_abs]
      norm_num
      rfl
    have hD : Real.sqrt (1 + r ^ 2) < 341 / 100 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith)
    have hD0 : 0 < Real.sqrt (1 + r ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hN := hnum r (by linarith)
    have h1 : 1 / 2 < edgeRatio 2 r := by
      rw [hr, lt_div_iff₀ hD0]
      nlinarith
    have h2 : 1 / 2 < edgeRatio 2 0 := by rw [h0]; nlinarith
    have h3 : 1 / 2 < min (edgeRatio 2 0) (edgeRatio 2 r) := lt_min h2 h1
    nlinarith
  · have hs : Real.sqrt ((2 * X) ^ 2 - 12) ^ 2 =
        ((((3 : ℕ) : ℝ) - 1) * X) ^ 2 - 4 * ((3 : ℕ) : ℝ) := by
      rw [Real.sq_sqrt (by nlinarith)]
      norm_num
    have hmin := s5n3_edgeRatio_ge_min (m := 3) (by norm_num) (Real.sqrt_nonneg _) hs hy
    rw [show (((3 : ℕ) : ℝ) - 1) * X = 2 * X by norm_num] at hmin
    set r := (2 * X + Real.sqrt ((2 * X) ^ 2 - 12)) / 2
    have hr : edgeRatio 3 r = |c + d * r| ^ 3 / (1 + r ^ 2) := by
      unfold edgeRatio
      rw [show 3 - 1 = 2 by rfl, Real.sq_sqrt (by positivity)]
    have hN := hnum r (by linarith)
    have hN3 : (271 / 100 : ℝ) ^ 3 < |c + d * r| ^ 3 := by
      rw [abs_of_pos (by linarith)]
      exact pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    have h1 : 1 / 4 < edgeRatio 3 r := by
      rw [hr, lt_div_iff₀ (by positivity)]
      nlinarith
    have h2 : 1 / 4 < edgeRatio 3 0 := by
      rw [h0]
      have : (24 / 25 : ℝ) ^ 3 < c ^ 3 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
      linarith
    have h3 : 1 / 4 < min (edgeRatio 3 0) (edgeRatio 3 r) := lt_min h2 h1
    have ha2 : 1 < aConst ^ 2 := by nlinarith
    nlinarith

/-- 辅助（第 400 至 404 行，两条新边共用）：$f$ 沿新边的导数为 $k\log(A\cdot\mathrm{edgeRatio}_m(\cot v))$（$k>0$），
直线 $v+\tau=\pi$ 上的点不是局部极大点，且 $y\ge0$ 时 $A\cdot\mathrm{edgeRatio}_m(y)>1$。则 $(0,\pi)$ 内的局部极大点满足
$-X<\cot v<0$ 与驻点方程 $A\cdot\mathrm{edgeRatio}_m(\cot v)=1$。 -/
theorem s5b_edge_localMax {m : ℕ} (hm : 1 ≤ m) {A k : ℝ} (hA : 0 < A) (hk : 0 < k) {f : ℝ → ℝ}
    (hf : Continuous f)
    (hder : ∀ v ∈ Ioo 0 π, v + tauConst ≠ π →
      HasDerivAt f (k * Real.log (A * edgeRatio m (Real.cot v))) v)
    (hline : ∀ v ∈ Ioo 0 π, v + tauConst = π → ¬ IsLocalMax f v)
    (hge : ∀ y : ℝ, 0 ≤ y → 1 < A * edgeRatio m y)
    {v : ℝ} (hv : v ∈ Ioo 0 π) (hmv : IsLocalMax f v) :
    -Real.cot tauConst < Real.cot v ∧ Real.cot v < 0 ∧ A * edgeRatio m (Real.cot v) = 1 := by
  have hτ0 := s5b_tau_pos
  have hτπ := s5b_tau_lt_pi
  have hX : Real.cot tauConst = Real.cos tauConst / Real.sin tauConst := Real.cot_eq_cos_div_sin _
  have hvt : v + tauConst ≠ π := fun h => hline v hv h hmv
  have hz := hmv.hasDerivAt_eq_zero (hder v hv hvt)
  have hlog : Real.log (A * edgeRatio m (Real.cot v)) = 0 :=
    (mul_eq_zero.mp hz).resolve_left hk.ne'
  have hXeq : -Real.cot tauConst = Real.cot (π - tauConst) := (s5b_cot_pi_sub _).symm
  -- $\cot v=-X$ 即 $v=\pi-\tau$，已被排除
  have hne : Real.cot v ≠ -Real.cot tauConst := by
    intro h
    rw [hXeq] at h
    apply hvt
    rcases lt_trichotomy v (π - tauConst) with hl | he | hg
    · exact absurd h (s5b_cot_lt_cot hv.1 hl (by linarith)).ne'
    · linarith
    · exact absurd h (s5b_cot_lt_cot (by linarith) hg hv.2).ne
  have hpos : 0 < A * edgeRatio m (Real.cot v) := mul_pos hA (s5b_ratio_pos (s5b_edge_ne_zero hne))
  have h1 : A * edgeRatio m (Real.cot v) = 1 := Real.eq_one_of_pos_of_log_eq_zero hpos hlog
  have hneg : Real.cot v < 0 := by
    by_contra h
    push Not at h
    linarith [hge _ h]
  refine ⟨?_, hneg, h1⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- $\cot v<-X$：右侧导数为正，与局部极大矛盾
    exfalso
    have hvπτ : π - tauConst < v := by
      by_contra hle
      push Not at hle
      rcases hle.lt_or_eq with hl | he
      · have := s5b_cot_lt_cot hv.1 hl (by linarith)
        linarith
      · rw [he] at hlt
        linarith
    refine s5b_not_isLocalMax_of_lt_right hv.2 (fun v' hv' => ?_) hmv
    refine s5b_lt_of_hasDerivAt_pos hv'.1 hf.continuousOn
      (fun x hx => hder x ⟨by linarith [hv.1, hx.1], by linarith [hx.2, hv'.2]⟩
        (by linarith [hx.1])) (fun x hx => ?_)
    have hx0 : 0 < x := by linarith [hv.1, hx.1]
    have hxπ : x < π := by linarith [hx.2, hv'.2]
    have hcx : Real.cot x < Real.cot v := s5b_cot_lt_cot hv.1 hx.1 hxπ
    have hlt' : edgeRatio m (Real.cot v) < edgeRatio m (Real.cot x) :=
      (edgeRatio_mono hm).1 (show Real.cot x < -Real.cot tauConst by linarith) hlt hcx
    have hgt1 : 1 < A * edgeRatio m (Real.cot x) := by
      rw [← h1]
      exact mul_lt_mul_of_pos_left hlt' hA
    exact mul_pos hk (Real.log_pos hgt1)
  · exact hgt

/-- 辅助（第 404 行「至多有一个」）：$-X<\cot v,\cot w<0$ 且两者都满足驻点方程 $A\cdot\mathrm{edgeRatio}_m=1$ 时 $v=w$
（分式在 $(-X,0)$ 上严格递增，余切在 $(0,\pi)$ 上严格递减）。 -/
theorem s5b_edge_unique {m : ℕ} (hm : 1 ≤ m) {A : ℝ} {v w : ℝ} (hv : v ∈ Ioo 0 π) (hw : w ∈ Ioo 0 π)
    (hcv : Real.cot v ∈ Ioo (-Real.cot tauConst) 0) (hcw : Real.cot w ∈ Ioo (-Real.cot tauConst) 0)
    (hv1 : A * edgeRatio m (Real.cot v) = 1) (hw1 : A * edgeRatio m (Real.cot w) = 1) : v = w := by
  have hmono := (edgeRatio_mono hm).2
  have hA : A ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hv1
    exact zero_ne_one hv1
  have hcot : Real.cot v = Real.cot w := by
    have hr : edgeRatio m (Real.cot v) = edgeRatio m (Real.cot w) :=
      mul_left_cancel₀ hA (hv1.trans hw1.symm)
    rcases lt_trichotomy (Real.cot v) (Real.cot w) with h | h | h
    · exact absurd hr (hmono hcv hcw h).ne
    · exact h
    · exact absurd hr (hmono hcw hcv h).ne'
  rcases lt_trichotomy v w with h | h | h
  · exact absurd hcot (s5b_cot_lt_cot hv.1 h hw.2).ne'
  · exact h
  · exact absurd hcot (s5b_cot_lt_cot hw.1 h hv.2).ne

/-- 第 404 行：「每条新边至多有一个内部极大点且落于 $-X<y<0$」，$t=\tau$ 的新边。 -/
theorem edge_t_localMax {v w : ℝ} (hv : v ∈ Ioo 0 π) (hw : w ∈ Ioo 0 π)
    (hmv : IsLocalMax (fun v' => GFn v' tauConst) v) (hmw : IsLocalMax (fun v' => GFn v' tauConst) w) :
    -Real.cot tauConst < Real.cot v ∧ Real.cot v < 0 ∧ v = w := by
  have hgen : ∀ x ∈ Ioo 0 π, IsLocalMax (fun v' => GFn v' tauConst) x →
      -Real.cot tauConst < Real.cot x ∧ Real.cot x < 0 ∧ 2 * aConst * edgeRatio 2 (Real.cot x) = 1 :=
    fun x hx hmx => s5b_edge_localMax (m := 2) (by norm_num) (by positivity [s5b_aConst_pos])
      (show (0 : ℝ) < 3 by norm_num) (s5b_continuous_GFn_fst tauConst)
      (fun y hy hyt => hasDerivAt_GFn_edge_t hy hyt)
      (fun y hy hyt => not_isLocalMax_GFn_fst hy.1 s5b_tau_pos hyt)
      (fun y hy => (one_lt_edgeRatio_of_nonneg hy).1) hx hmx
  obtain ⟨hv1, hv2, hv3⟩ := hgen v hv hmv
  obtain ⟨hw1, hw2, hw3⟩ := hgen w hw hmw
  exact ⟨hv1, hv2, s5b_edge_unique (by norm_num) hv hw ⟨hv1, hv2⟩ ⟨hw1, hw2⟩ hv3 hw3⟩

/-- 同上，$s=\tau$ 的新边。 -/
theorem edge_s_localMax {v w : ℝ} (hv : v ∈ Ioo 0 π) (hw : w ∈ Ioo 0 π)
    (hmv : IsLocalMax (fun v' => GFn tauConst v') v) (hmw : IsLocalMax (fun v' => GFn tauConst v') w) :
    -Real.cot tauConst < Real.cot v ∧ Real.cot v < 0 ∧ v = w := by
  have hgen : ∀ x ∈ Ioo 0 π, IsLocalMax (fun v' => GFn tauConst v') x →
      -Real.cot tauConst < Real.cot x ∧ Real.cot x < 0 ∧
        4 * aConst ^ 2 * edgeRatio 3 (Real.cot x) = 1 :=
    fun x hx hmx => s5b_edge_localMax (m := 3) (by norm_num) (by positivity [s5b_aConst_pos])
      (show (0 : ℝ) < 2 by norm_num) (s5b_continuous_GFn_snd tauConst)
      (fun y hy hyt => hasDerivAt_GFn_edge_s hy (by rw [add_comm]; exact hyt))
      (fun y hy hyt => not_isLocalMax_GFn_snd s5b_tau_pos hy.1 (by linarith))
      (fun y hy => (one_lt_edgeRatio_of_nonneg hy).2) hx hmx
  obtain ⟨hv1, hv2, hv3⟩ := hgen v hv hmv
  obtain ⟨hw1, hw2, hw3⟩ := hgen w hw hmw
  exact ⟨hv1, hv2, s5b_edge_unique (by norm_num) hv hw ⟨hv1, hv2⟩ ⟨hw1, hw2⟩ hv3 hw3⟩

/-- 辅助：$2\le w\le3$ 时 $\sin w>0$（表中端点都在这个范围里）。 -/
theorem s5n3_sin_pos_of_mem_table {w : ℝ} (h1 : 2 ≤ w) (h2 : w ≤ 3) : 0 < Real.sin w :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [s5a_pi_gt])

/-- 辅助：$2\le w\le 14/5$ 时 $w\in(\pi/2,\pi-\tau)$（$\pi-\tau=11\pi/12\approx2.8798$）。 -/
theorem s5n3_table_mem {w : ℝ} (h1 : 2 ≤ w) (h2 : w ≤ 14 / 5) : w ∈ Ioo (π / 2) (π - tauConst) := by
  have := s5a_pi_gt
  have := s5a_pi_lt
  unfold tauConst
  constructor <;> linarith

/-- 辅助：$w\in(\pi/2,\pi-\tau)$ 时 $-X<\cot w<0$。 -/
theorem s5n3_cot_mem {w : ℝ} (hw : w ∈ Ioo (π / 2) (π - tauConst)) :
    Real.cot w ∈ Ioo (-Real.cot tauConst) 0 := by
  have hτ := s5b_tau_pos
  have hw0 : 0 < w := by linarith [hw.1, Real.pi_pos]
  constructor
  · rw [← s5b_cot_pi_sub]
    exact s5b_cot_lt_cot hw0 hw.2 (by linarith)
  · rw [Real.cot_eq_cos_div_sin]
    exact div_neg_of_neg_of_pos (Real.cos_neg_of_pi_div_two_lt_of_lt hw.1 (by linarith [hw.2]))
      (Real.sin_pos_of_pos_of_lt_pi hw0 (by linarith [hw.2]))

/-- 辅助（第 404 行「代入驻点方程定位」）：$-X<\cot v<0$ 满足驻点方程 $A\cdot\mathrm{edgeRatio}_m(\cot v)=1$，
且 $p<q$ 两端点处 $A\cdot\mathrm{edgeRatio}_m(\cot\cdot)$ 分别大于、小于 $1$ 时，$v\in(p,q)$
（分式在 $(-X,0)$ 上严格递增，即 `edgeRatio_mono`；余切严格递减）。 -/
theorem s5n3_mem_of_endpoint_signs {m : ℕ} (hm : 1 ≤ m) {A : ℝ} (hA : 0 < A) {v p q : ℝ}
    (hv : v ∈ Ioo 0 π) (hX : -Real.cot tauConst < Real.cot v) (h0 : Real.cot v < 0)
    (heq : A * edgeRatio m (Real.cot v) = 1)
    (hp : p ∈ Ioo (π / 2) (π - tauConst)) (hq : q ∈ Ioo (π / 2) (π - tauConst))
    (hp1 : 1 < A * edgeRatio m (Real.cot p)) (hq1 : A * edgeRatio m (Real.cot q) < 1) :
    v ∈ Ioo p q := by
  have hτ := s5b_tau_pos
  have hmono := (edgeRatio_mono hm).2
  have hcp := s5n3_cot_mem hp
  have hcq := s5n3_cot_mem hq
  have hcv : Real.cot v ∈ Ioo (-Real.cot tauConst) 0 := ⟨hX, h0⟩
  constructor
  · by_contra h
    push Not at h
    rcases h.lt_or_eq with hlt | he
    · have hc : Real.cot p < Real.cot v := s5b_cot_lt_cot hv.1 hlt (by linarith [hp.2])
      have := mul_lt_mul_of_pos_left (hmono hcp hcv hc) hA
      linarith
    · rw [he] at heq
      linarith
  · by_contra h
    push Not at h
    rcases h.lt_or_eq with hlt | he
    · have hc : Real.cot v < Real.cot q := s5b_cot_lt_cot (by linarith [hq.1, Real.pi_pos]) hlt hv.2
      have := mul_lt_mul_of_pos_left (hmono hcv hcq hc) hA
      linarith
    · rw [← he] at heq
      linarith

/-- 第 404 至 409 行表第一行：「代入驻点方程定位」，$t=\tau$ 时内部极大点 $v\in(2.289,2.290)$（真值约 $2.289258$）。 -/
theorem edge_t_stationary_mem {v : ℝ} (hv : v ∈ Ioo 0 π) (hX : -Real.cot tauConst < Real.cot v)
    (h0 : Real.cot v < 0) (heq : 2 * aConst * edgeRatio 2 (Real.cot v) = 1) :
    v ∈ Ioo (2289 / 1000 : ℝ) (2290 / 1000) := by
  have hp1 : 1 < 2 * aConst * edgeRatio 2 (Real.cot (2289 / 1000)) := by
    rw [s5b_edgeRatio_two_cot (s5n3_sin_pos_of_mem_table (by norm_num) (by norm_num))]
    exact s5n3_edge_t_left
  have hq1 : 2 * aConst * edgeRatio 2 (Real.cot (2290 / 1000)) < 1 := by
    rw [s5b_edgeRatio_two_cot (s5n3_sin_pos_of_mem_table (by norm_num) (by norm_num))]
    exact s5n3_edge_t_right
  exact s5n3_mem_of_endpoint_signs (m := 2) (by norm_num) (mul_pos two_pos s5b_aConst_pos) hv hX h0
    heq (s5n3_table_mem (by norm_num) (by norm_num)) (s5n3_table_mem (by norm_num) (by norm_num))
    hp1 hq1

/-- 表第一行的值：「内部极大值上界 $23/10+1/100$」（真值约 $2.29623$）。 -/
theorem edge_t_stationary_le {v : ℝ} (hv : v ∈ Ioo (2289 / 1000 : ℝ) (2290 / 1000))
    (heq : 2 * aConst * edgeRatio 2 (Real.cot v) = 1) :
    GFn v tauConst ≤ 23 / 10 + 1 / 100 := by
  have h := s5n3_GFn_edge_t_lt hv
  linarith

/-- 表第二行：$s=\tau$ 时内部极大点 $v\in(2.365,2.367)$（真值约 $2.365952$）。 -/
theorem edge_s_stationary_mem {v : ℝ} (hv : v ∈ Ioo 0 π) (hX : -Real.cot tauConst < Real.cot v)
    (h0 : Real.cot v < 0) (heq : 4 * aConst ^ 2 * edgeRatio 3 (Real.cot v) = 1) :
    v ∈ Ioo (2365 / 1000 : ℝ) (2367 / 1000) := by
  have hp1 : 1 < 4 * aConst ^ 2 * edgeRatio 3 (Real.cot (2365 / 1000)) := by
    rw [s5b_edgeRatio_three_cot (s5n3_sin_pos_of_mem_table (by norm_num) (by norm_num))]
    exact s5n3_edge_s_left
  have hq1 : 4 * aConst ^ 2 * edgeRatio 3 (Real.cot (2367 / 1000)) < 1 := by
    rw [s5b_edgeRatio_three_cot (s5n3_sin_pos_of_mem_table (by norm_num) (by norm_num))]
    exact s5n3_edge_s_right
  exact s5n3_mem_of_endpoint_signs (m := 3) (by norm_num)
    (mul_pos (by norm_num) (pow_pos s5b_aConst_pos 2)) hv hX h0
    heq (s5n3_table_mem (by norm_num) (by norm_num)) (s5n3_table_mem (by norm_num) (by norm_num))
    hp1 hq1

/-- 表第二行的值：「内部极大值上界 $18/5$」（真值约 $3.57820$）。这里写严格不等号：第 411 行的结论 $G<18/5$ 需要它。 -/
theorem edge_s_stationary_lt {v : ℝ} (hv : v ∈ Ioo (2365 / 1000 : ℝ) (2367 / 1000))
    (heq : 4 * aConst ^ 2 * edgeRatio 3 (Real.cot v) = 1) :
    GFn tauConst v < 18 / 5 := by
  have h := s5n3_GFn_edge_s_lt hv
  linarith

/-- 见证：两条新边的驻点方程在表中区间内有解（`edge_t_stationary_le` 等的前提可满足）。 -/
theorem edge_stationary_witness :
    (∃ v ∈ Ioo (2289 / 1000 : ℝ) (2290 / 1000), 2 * aConst * edgeRatio 2 (Real.cot v) = 1) ∧
      (∃ v ∈ Ioo (2365 / 1000 : ℝ) (2367 / 1000), 4 * aConst ^ 2 * edgeRatio 3 (Real.cot v) = 1) := by
  have hsin : ∀ {p q : ℝ}, 2 ≤ p → q ≤ 3 → ∀ v ∈ Icc p q, 0 < Real.sin v := fun hp hq v hv =>
    s5n3_sin_pos_of_mem_table (by linarith [hv.1]) (by linarith [hv.2])
  constructor
  · have hcont : ContinuousOn (fun v => 2 * aConst * Real.sin (v + tauConst) ^ 2 / Real.sin v)
        (Icc (2289 / 1000) (2290 / 1000)) :=
      ContinuousOn.div (by fun_prop) (by fun_prop)
        (fun v hv => (hsin (by norm_num) (by norm_num) v hv).ne')
    obtain ⟨v, hv, hv1⟩ := intermediate_value_Ioo' (by norm_num) hcont
      ⟨s5n3_edge_t_right, s5n3_edge_t_left⟩
    refine ⟨v, hv, ?_⟩
    rw [s5b_edgeRatio_two_cot (hsin (by norm_num) (by norm_num) v (Ioo_subset_Icc_self hv))]
    exact hv1
  · have hcont : ContinuousOn
        (fun v => 4 * aConst ^ 2 * |Real.sin (tauConst + v)| ^ 3 / Real.sin v)
        (Icc (2365 / 1000) (2367 / 1000)) :=
      ContinuousOn.div (by fun_prop) (by fun_prop)
        (fun v hv => (hsin (by norm_num) (by norm_num) v hv).ne')
    obtain ⟨v, hv, hv1⟩ := intermediate_value_Ioo' (by norm_num) hcont
      ⟨s5n3_edge_s_right, s5n3_edge_s_left⟩
    refine ⟨v, hv, ?_⟩
    rw [s5b_edgeRatio_three_cot (hsin (by norm_num) (by norm_num) v (Ioo_subset_Icc_self hv))]
    exact hv1

end LinearVolumeBound
