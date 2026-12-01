module

public import LinearVolumeBound.Section5Interior
public import LinearVolumeBound.Section5Numeric
public import LinearVolumeBound.Section5NumericN2

/-!
# 第 5 节：命题 5.1(1) 的边界、根的表、Taylor 余项与 $C_*$（原稿第 48、362、385 至 392、577 行：最大值骨架、四条边界、根的表与 Taylor 余项、$C_*$ 与 $Z_*$）
-/

@[expose] public section

namespace LinearVolumeBound

open Real Set Polynomial

/-- 辅助：$\frac{d}{dy}\log\lvert2\sin y\rvert=\cot y$，前提 $\sin x\ne0$。 -/
theorem s5b_hasDerivAt_log_abs_two_sin {x : ℝ} (hx : Real.sin x ≠ 0) :
    HasDerivAt (fun y => Real.log |2 * Real.sin y|) (Real.cot x) x := by
  have h := ((Real.hasDerivAt_sin x).const_mul 2).log (mul_ne_zero two_ne_zero hx)
  have e : (fun y => Real.log |2 * Real.sin y|) = fun y => Real.log (2 * Real.sin y) :=
    funext fun y => Real.log_abs _
  rw [e, Real.cot_eq_cos_div_sin]
  convert h using 1
  rw [mul_div_mul_left _ _ two_ne_zero]

/-- 辅助：$\log\lvert2\sin(s'+t)\rvert$ 对 $s'$ 的导数为 $\cot(s+t)$。 -/
theorem s5b_hasDerivAt_log_abs_comp_add_right {s t : ℝ} (hst : Real.sin (s + t) ≠ 0) :
    HasDerivAt (fun s' => Real.log |2 * Real.sin (s' + t)|) (Real.cot (s + t)) s := by
  have h1 := (s5b_hasDerivAt_log_abs_two_sin hst).comp s ((hasDerivAt_id s).add_const t)
  exact h1.congr_deriv (mul_one _)

/-- 辅助：$\log\lvert2\sin(s+t')\rvert$ 对 $t'$ 的导数为 $\cot(s+t)$。 -/
theorem s5b_hasDerivAt_log_abs_comp_add_left {s t : ℝ} (hst : Real.sin (s + t) ≠ 0) :
    HasDerivAt (fun t' => Real.log |2 * Real.sin (s + t')|) (Real.cot (s + t)) t := by
  have h1 := (s5b_hasDerivAt_log_abs_two_sin hst).comp t ((hasDerivAt_id t).const_add s)
  exact h1.congr_deriv (mul_one _)

/-- 辅助：$G$ 作为 $\mathbb R^2$ 上的函数连续。 -/
theorem s5b_continuous_GFn_pair : Continuous (fun p : ℝ × ℝ => GFn p.1 p.2) := by
  have := continuous_lobachevsky
  unfold GFn
  fun_prop

/-! ### 命题 5.1(1) 的证明：四条边界（第 385 行） -/

/-- $J(t)=-\Lambda(t)+ut$（第 385 行）。 -/
noncomputable def JFn (t : ℝ) : ℝ :=
  -lobachevsky t + uConst * t

/-- $\beta=\arcsin(1/(2a))$（第 385 行）。 -/
noncomputable def betaConst : ℝ :=
  Real.arcsin (1 / (2 * aConst))

/-- $M=J(\pi-\beta)$（第 385 行）。 -/
noncomputable def MConst : ℝ :=
  JFn (π - betaConst)

/-- 锚点：$J(\pi/2)=\pi u/2\approx0.304734$。 -/
theorem JFn_pi_div_two : 3047 / 10000 < JFn (π / 2) ∧ JFn (π / 2) < 3048 / 10000 := by
  have ha := s5a_pi_gt
  have hb := s5a_pi_lt
  have hu : uConst = 97 / 500 := rfl
  unfold JFn
  rw [lobachevsky_pi_div_two, hu]
  constructor <;> linarith

/-- 锚点：$J(\pi/6)=-\Lambda(\pi/6)+\pi u/6\approx-0.405893$。$\Lambda(t)$ 的系数由此钉住（理由同 `GFn_pi_div_six`）。 -/
theorem JFn_pi_div_six : -4059 / 10000 < JFn (π / 6) ∧ JFn (π / 6) < -4058 / 10000 := by
  have ha := s5a_pi_gt
  have hb := s5a_pi_lt
  have hL := lobachevsky_pi_div_six_sharp
  have hu : uConst = 97 / 500 := rfl
  unfold JFn
  rw [hu]
  constructor <;> linarith [hL.1, hL.2]

/-- 第 385 行：「$J'(t)=\log(2\sin t)+u$」，$0<t<\pi$。 -/
theorem hasDerivAt_JFn {t : ℝ} (h0 : 0 < t) (h1 : t < π) :
    HasDerivAt JFn (Real.log (2 * Real.sin t) + uConst) t := by
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi h0 h1
  have h2 : 0 < 2 * Real.sin t := by linarith
  have hA := (hasDerivAt_lobachevsky hs.ne').neg
  have hL := (hasDerivAt_id t).const_mul uConst
  exact (hA.add hL).congr_deriv (by rw [abs_of_pos h2]; ring)

/-- 辅助：$a>1$（$u>0$）。 -/
theorem s5b_one_lt_aConst : 1 < aConst :=
  Real.one_lt_exp_iff.mpr (by unfold uConst; norm_num)

/-- 辅助：$J$ 连续。 -/
theorem s5b_continuous_JFn : Continuous JFn := by
  have := continuous_lobachevsky
  unfold JFn
  fun_prop

/-- 辅助：$\sin t>0$ 时 $\log(2\sin t)+u=\log(2a\sin t)$。 -/
theorem s5b_log_two_sin_add_u {t : ℝ} (hs : 0 < Real.sin t) :
    Real.log (2 * Real.sin t) + uConst = Real.log (2 * aConst * Real.sin t) := by
  have hA : Real.log aConst = uConst := Real.log_exp _
  rw [show 2 * aConst * Real.sin t = (2 * Real.sin t) * aConst by ring,
    Real.log_mul (by positivity) s5b_aConst_pos.ne', hA]

/-- 辅助：$0\le\beta\le\pi/2$、$x\in[\beta,\pi-\beta]$ 时 $\sin\beta\le\sin x$。 -/
theorem s5b_sin_le_of_mem {β x : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β ≤ π / 2) (hx : x ∈ Icc β (π - β)) :
    Real.sin β ≤ Real.sin x := by
  rcases le_total x (π / 2) with h | h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h hx.1
  · rw [← Real.sin_pi_sub x]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith [hx.2])

/-- 第 385 行：「$M:=J(\pi-\beta)=\Lambda(\beta)+u(\pi-\beta)$」，给出 $M$ 的显式式子。 -/
theorem MConst_eq : MConst = lobachevsky betaConst + uConst * (π - betaConst) := by
  unfold MConst JFn
  rw [lobachevsky_pi_sub_neg]
  ring

/-- 第 385 行：「$\max_{[0,\pi]}J=M:=J(\pi-\beta)=\Lambda(\beta)+u(\pi-\beta)\ge\pi u$」。 -/
theorem JFn_le_MConst :
    (∀ t ∈ Icc 0 π, JFn t ≤ MConst) ∧
      MConst = lobachevsky betaConst + uConst * (π - betaConst) ∧ π * uConst ≤ MConst := by
  have ha1 := s5b_one_lt_aConst
  have ha0 := s5b_aConst_pos
  have hπ := Real.pi_pos
  have hq0 : 0 < 1 / (2 * aConst) := by positivity
  have hq1 : 1 / (2 * aConst) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hqa : 2 * aConst * (1 / (2 * aConst)) = 1 := by field_simp
  have hβ0 : 0 < betaConst := Real.arcsin_pos.mpr hq0
  have hβ2 : betaConst < π / 2 := Real.arcsin_lt_pi_div_two.mpr hq1
  have hsβ : Real.sin betaConst = 1 / (2 * aConst) := Real.sin_arcsin (by linarith) hq1.le
  have hder : ∀ t ∈ Ioo 0 π, HasDerivAt JFn (Real.log (2 * aConst * Real.sin t)) t := by
    intro t ht
    have hs := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
    exact (hasDerivAt_JFn ht.1 ht.2).congr_deriv (s5b_log_two_sin_add_u hs)
  have hcont := s5b_continuous_JFn.continuousOn (s := Icc (0 : ℝ) π)
  -- $J'$ 的符号由 $\sin t$ 与 $\sin\beta=1/(2a)$ 的大小决定
  have key_pos : ∀ t, Real.sin betaConst ≤ Real.sin t → 0 ≤ Real.log (2 * aConst * Real.sin t) := by
    intro t ht
    apply Real.log_nonneg
    rw [hsβ] at ht
    nlinarith
  have key_neg : ∀ t, 0 < Real.sin t → Real.sin t ≤ Real.sin betaConst →
      Real.log (2 * aConst * Real.sin t) ≤ 0 := by
    intro t h0 ht
    apply Real.log_nonpos (by positivity)
    rw [hsβ] at ht
    nlinarith
  have hsub : ∀ {a b : ℝ}, 0 ≤ a → b ≤ π → Icc a b ⊆ Icc 0 π := fun ha hb =>
    Icc_subset_Icc ha hb
  -- $[0,\beta]$ 上递减
  have reg1 : ∀ t ∈ Icc 0 betaConst, JFn t ≤ JFn 0 := by
    intro t ht
    refine s5b_le_of_hasDerivAt_nonpos ht.1 (hcont.mono (hsub le_rfl (by linarith [ht.2])))
      (fun x hx => hder x ⟨hx.1, by linarith [hx.2, ht.2]⟩) (fun x hx => ?_)
    have hx0 : 0 < x := hx.1
    have hxβ : x ≤ betaConst := by linarith [hx.2, ht.2]
    exact key_neg x (Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith))
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hβ2.le hxβ)
  -- $[\beta,\pi-\beta]$ 上递增
  have reg2 : ∀ t ∈ Icc betaConst (π - betaConst), JFn t ≤ JFn (π - betaConst) := by
    intro t ht
    refine s5b_le_of_hasDerivAt_nonneg ht.2 (hcont.mono (hsub (by linarith [ht.1]) (by linarith)))
      (fun x hx => hder x ⟨by linarith [hx.1, ht.1], by linarith [hx.2]⟩) (fun x hx => ?_)
    exact key_pos x (s5b_sin_le_of_mem hβ0.le hβ2.le ⟨by linarith [hx.1, ht.1], hx.2.le⟩)
  -- $[\pi-\beta,\pi]$ 上递减
  have reg3 : ∀ t ∈ Icc (π - betaConst) π, JFn t ≤ JFn (π - betaConst) := by
    intro t ht
    refine s5b_le_of_hasDerivAt_nonpos ht.1 (hcont.mono (hsub (by linarith) ht.2))
      (fun x hx => hder x ⟨by linarith [hx.1], by linarith [hx.2, ht.2]⟩) (fun x hx => ?_)
    have hx1 : π - betaConst < x := hx.1
    have hx2 : x < π := by linarith [hx.2, ht.2]
    refine key_neg x (Real.sin_pos_of_pos_of_lt_pi (by linarith) hx2) ?_
    rw [← Real.sin_pi_sub x]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hβ2.le (by linarith)
  have hJ0 : JFn 0 = 0 := by unfold JFn; rw [lobachevsky_zero]; ring
  have hJπ : JFn π = π * uConst := by unfold JFn; rw [lobachevsky_pi]; ring
  have hpu : π * uConst ≤ MConst := by
    rw [← hJπ]
    exact reg3 π ⟨by linarith, le_rfl⟩
  have hpu0 : 0 ≤ π * uConst := by unfold uConst; positivity
  refine ⟨fun t ht => ?_, MConst_eq, hpu⟩
  · rcases le_total t betaConst with h1 | h1
    · have := reg1 t ⟨ht.1, h1⟩
      linarith
    rcases le_total t (π - betaConst) with h2 | h2
    · exact reg2 t ⟨h1, h2⟩
    · exact reg3 t ⟨h2, ht.2⟩

/-- 第 385 行：四边表达式 $G(\pi,t)=4J(t)$、$G(0,t)=4J(t)-3\pi u$、$G(s,\pi)=3J(s)+\pi u$、$G(s,0)=3J(s)-3\pi u$。 -/
theorem GFn_edges (s t : ℝ) :
    GFn π t = 4 * JFn t ∧ GFn 0 t = 4 * JFn t - 3 * π * uConst ∧
      GFn s π = 3 * JFn s + π * uConst ∧ GFn s 0 = 3 * JFn s - 3 * π * uConst := by
  have e1 : lobachevsky (π + t) = lobachevsky t := by
    rw [add_comm]
    exact lobachevsky_add_pi t
  have e2 : lobachevsky (s + π) = lobachevsky s := lobachevsky_add_pi s
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold GFn JFn
    rw [e1, lobachevsky_pi]
    ring
  · unfold GFn JFn
    rw [zero_add, lobachevsky_zero]
    ring
  · unfold GFn JFn
    rw [e2, lobachevsky_pi]
    ring
  · unfold GFn JFn
    rw [add_zero, lobachevsky_zero]
    ring

/-- 第 385 行：「统一受控于 $4M$」。 -/
theorem GFn_edges_le {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π) :
    GFn π t ≤ 4 * MConst ∧ GFn 0 t ≤ 4 * MConst ∧ GFn s π ≤ 4 * MConst ∧ GFn s 0 ≤ 4 * MConst := by
  obtain ⟨e1, e2, e3, e4⟩ := GFn_edges s t
  obtain ⟨hJ, -, hM⟩ := JFn_le_MConst
  have hJt := hJ t ht
  have hJs := hJ s hs
  have hpu : 0 ≤ π * uConst := by
    unfold uConst
    positivity
  refine ⟨by rw [e1]; linarith, by rw [e2]; linarith, by rw [e3]; linarith,
    by rw [e4]; linarith⟩

/-! ### 命题 5.1(1) 的证明：根的表与 Taylor 余项（第 387 至 392 行） -/

/-- 表第一行：$Z\in(0.38637,0.38639)$ 时 $s_0\in(0.159,0.161)$、$t_0\in(0.098,0.100)$；$Z$ 是根时
$-2.8<G(s_0,t_0)<-2.6$。 -/
theorem quartic_table_row_one {Z : ℝ} (hZ : Z ∈ Ioo (38637 / 100000 : ℝ) (38639 / 100000)) :
    s0Of Z ∈ Ioo (159 / 1000 : ℝ) (161 / 1000) ∧ t0Of Z ∈ Ioo (98 / 1000 : ℝ) (100 / 1000) ∧
      (quarticZ Z = 0 → -28 / 10 < GFn (s0Of Z) (t0Of Z) ∧ GFn (s0Of Z) (t0Of Z) < -26 / 10) := by
  obtain ⟨hs, ht⟩ := s5n2_s0_t0_row_one hZ
  exact ⟨hs, ht, fun _ => s5n2_GFn_row_one_bounds hs ht⟩

/-- 表第二行的区间：$Z\in(1.79172,1.79174)$ 时 $s_0\in(0.829,0.831)$、$t_0\in(1.727,1.729)$。 -/
theorem quartic_table_row_two {Z : ℝ} (hZ : Z ∈ Ioo (179172 / 100000 : ℝ) (179174 / 100000)) :
    s0Of Z ∈ Ioo (829 / 1000 : ℝ) (831 / 1000) ∧ t0Of Z ∈ Ioo (1727 / 1000 : ℝ) (1729 / 1000) := by
  exact s5n2_s0_t0_row_two hZ

/-- 辅助：四次方程的任一正根 $Z$ 给出的 $(s_0(Z),t_0(Z))$ 是 $G$ 的内部驻点。
记 $B=\sqrt Z$、$\kappa=B/(2a)$：四次方程给出 $1-\cos^2s_0=(Z/(2a))^2$、$1-\cos^2t_0=(B^3/(2a))^2$，
于是 $\sin s_0=B\kappa$、$\sin t_0=Z\kappa$、$\sin(s_0+t_0)=\kappa$，两条驻点方程成立。 -/
theorem s5b_root_isInteriorStationaryG {Z : ℝ} (hZ : 0 < Z) (hq : quarticZ Z = 0) :
    IsInteriorStationaryG (s0Of Z) (t0Of Z) := by
  have ha := s5b_aConst_pos
  obtain ⟨B, hB, rfl⟩ : ∃ B, 0 < B ∧ Z = B ^ 2 :=
    ⟨Real.sqrt Z, Real.sqrt_pos.mpr hZ, (Real.sq_sqrt hZ.le).symm⟩
  have hsqrt : Real.sqrt (B ^ 2) = B := Real.sqrt_sq hB.le
  have hq2 : B ^ 8 = aConst ^ 2 * (-B ^ 8 + 2 * B ^ 6 + B ^ 4 + 2 * B ^ 2 - 1) := by
    unfold quarticZ at hq
    field_simp at hq
    linear_combination hq
  set c1 := ((B ^ 2) ^ 2 + 1 - B ^ 2) / (2 * B ^ 2) with hc1
  set c2 := (B ^ 2 + 1 - (B ^ 2) ^ 2) / (2 * B) with hc2
  have e1 : 1 - c1 ^ 2 = (B ^ 2 / (2 * aConst)) ^ 2 := by
    rw [hc1]
    field_simp
    linear_combination (-1 : ℝ) * hq2
  have e2 : 1 - c2 ^ 2 = (B ^ 3 / (2 * aConst)) ^ 2 := by
    rw [hc2]
    field_simp
    linear_combination (-1 : ℝ) * hq2
  have hc1b : -1 ≤ c1 ∧ c1 ≤ 1 := by
    have : c1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (B ^ 2 / (2 * aConst))]
    constructor <;> nlinarith
  have hc2b : -1 ≤ c2 ∧ c2 ≤ 1 := by
    have : c2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (B ^ 3 / (2 * aConst))]
    constructor <;> nlinarith
  have hs0 : s0Of (B ^ 2) = Real.arccos c1 := rfl
  have ht0 : t0Of (B ^ 2) = Real.arccos c2 := by unfold t0Of; rw [hsqrt]
  have cos_s0 : Real.cos (s0Of (B ^ 2)) = c1 := by rw [hs0]; exact Real.cos_arccos hc1b.1 hc1b.2
  have cos_t0 : Real.cos (t0Of (B ^ 2)) = c2 := by rw [ht0]; exact Real.cos_arccos hc2b.1 hc2b.2
  have sin_s0 : Real.sin (s0Of (B ^ 2)) = B ^ 2 / (2 * aConst) := by
    rw [hs0, Real.sin_arccos, e1, Real.sqrt_sq (by positivity)]
  have sin_t0 : Real.sin (t0Of (B ^ 2)) = B ^ 3 / (2 * aConst) := by
    rw [ht0, Real.sin_arccos, e2, Real.sqrt_sq (by positivity)]
  have sin_sum : Real.sin (s0Of (B ^ 2) + t0Of (B ^ 2)) = B / (2 * aConst) := by
    rw [Real.sin_add, sin_s0, sin_t0, cos_s0, cos_t0, hc1, hc2]
    field_simp
    ring
  have hκ : 0 < B / (2 * aConst) := by positivity
  -- $\sin>0$ 排除 $0$ 与 $\pi$
  have hmem : ∀ x : ℝ, Real.arccos x ≠ 0 → Real.arccos x ≠ π → Real.arccos x ∈ Ioo 0 π :=
    fun x h0 hπ => ⟨lt_of_le_of_ne (Real.arccos_nonneg x) (Ne.symm h0),
      lt_of_le_of_ne (Real.arccos_le_pi x) hπ⟩
  have hs_mem : s0Of (B ^ 2) ∈ Ioo 0 π := by
    have hpos : 0 < Real.sin (s0Of (B ^ 2)) := by rw [sin_s0]; positivity
    rw [hs0] at hpos ⊢
    exact hmem c1 (fun h => by rw [h, Real.sin_zero] at hpos; exact lt_irrefl _ hpos)
      (fun h => by rw [h, Real.sin_pi] at hpos; exact lt_irrefl _ hpos)
  have ht_mem : t0Of (B ^ 2) ∈ Ioo 0 π := by
    have hpos : 0 < Real.sin (t0Of (B ^ 2)) := by rw [sin_t0]; positivity
    rw [ht0] at hpos ⊢
    exact hmem c2 (fun h => by rw [h, Real.sin_zero] at hpos; exact lt_irrefl _ hpos)
      (fun h => by rw [h, Real.sin_pi] at hpos; exact lt_irrefl _ hpos)
  have hne : s0Of (B ^ 2) + t0Of (B ^ 2) ≠ π := by
    intro h
    rw [h, Real.sin_pi] at sin_sum
    exact hκ.ne sin_sum
  have hlogA : Real.log aConst = uConst := Real.log_exp _
  have A1 : |2 * Real.sin (s0Of (B ^ 2))| = B ^ 2 / aConst := by
    rw [sin_s0, abs_of_pos (by positivity)]
    field_simp
  have A2 : |2 * Real.sin (t0Of (B ^ 2))| = B ^ 3 / aConst := by
    rw [sin_t0, abs_of_pos (by positivity)]
    field_simp
  have A3 : |2 * Real.sin (s0Of (B ^ 2) + t0Of (B ^ 2))| = B / aConst := by
    rw [sin_sum, abs_of_pos (by positivity)]
    field_simp
  have L1 : Real.log (B ^ 2 / aConst) = 2 * Real.log B - uConst := by
    rw [Real.log_div (by positivity) ha.ne', Real.log_pow, hlogA]
    push_cast
    ring
  have L2 : Real.log (B ^ 3 / aConst) = 3 * Real.log B - uConst := by
    rw [Real.log_div (by positivity) ha.ne', Real.log_pow, hlogA]
    push_cast
    ring
  have L3 : Real.log (B / aConst) = Real.log B - uConst := by
    rw [Real.log_div hB.ne' ha.ne', hlogA]
  refine ⟨hs_mem, ht_mem, hne, ?_, ?_⟩
  · rw [A1, A3, L1, L3]
    ring
  · rw [A2, A3, L2, L3]
    ring

/-- 见证：表第二行的根给出的点满足驻点谓词，说明本节驻点前提可满足。
区间 $(1.79172,1.79174)$ 里的四次式根 $Z$ 给出 $(s_0(Z),t_0(Z))$。 -/
theorem root_isInteriorStationaryG {Z : ℝ} (hZ : Z ∈ Ioo (179172 / 100000 : ℝ) (179174 / 100000))
    (hq : quarticZ Z = 0) :
    IsInteriorStationaryG (s0Of Z) (t0Of Z) := by
  exact s5b_root_isInteriorStationaryG (lt_trans (by norm_num) hZ.1) hq

/-- 表第二行的函数值：$4<G(0.830,1.728)<4.13060$（真值约 $4.1305707$）。 -/
theorem GFn_rational_point_bounds :
    4 < GFn (830 / 1000) (1728 / 1000) ∧ GFn (830 / 1000) (1728 / 1000) < 413060 / 100000 := by
  exact s5c_GFn_rational_point_bounds

/-- 原稿第 390 行表中为 $4<G$；此处在同一点补更精确的下界，原稿第 392、577 行的 $C_*>4.13$ 由它推出。
真值约 $4.1305707$，余量约 $5.7\times10^{-4}$。 -/
theorem GFn_rational_point_gt_413 : 413 / 100 < GFn (830 / 1000) (1728 / 1000) := by
  exact s5c_GFn_rational_point_gt_413

/-- 辅助：$C_*$ 不小于 $G$ 在 $[0,\pi]^2$ 内任一点的值（像集有界，取上确界）。 -/
theorem s5b_GFn_le_cStar : ∀ s ∈ Icc 0 π, ∀ t ∈ Icc 0 π, GFn s t ≤ cStar := by
  intro s hs t ht
  have hb : BddAbove (Set.image2 GFn (Icc 0 π) (Icc 0 π)) := by
    rw [← Set.image_prod]
    exact ((isCompact_Icc.prod isCompact_Icc).image s5b_continuous_GFn_pair).bddAbove
  unfold cStar
  exact le_csSup hb (Set.mem_image2_of_mem hs ht)

/-- 由 `GFn_rational_point_gt_413` 与「$C_*$ 不小于 $G$ 在 $[0,\pi]^2$ 内任一点的值」推出 $C_*>4.13$。
`cStar_gt` 的证明走这条路。 -/
theorem cStar_gt_of_GFn_rational_point
    (hpt : 413 / 100 < GFn (830 / 1000) (1728 / 1000))
    (hmax : ∀ s ∈ Icc 0 π, ∀ t ∈ Icc 0 π, GFn s t ≤ cStar) :
    413 / 100 < cStar := by
  have hm := hmax (830 / 1000) ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ (1728 / 1000)
    ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
  linarith

/-- 第 392 行：「在表内矩形中 $\lvert\cot s\rvert,\lvert\cot t\rvert,\lvert\cot(s+t)\rvert<2$」。 -/
theorem abs_cot_lt_two_of_mem {s t : ℝ} (hs : s ∈ Ioo (829 / 1000 : ℝ) (831 / 1000))
    (ht : t ∈ Ioo (1727 / 1000 : ℝ) (1729 / 1000)) :
    |Real.cot s| < 2 ∧ |Real.cot t| < 2 ∧ |Real.cot (s + t)| < 2 := by
  have ha := s5a_pi_gt
  have hb := s5a_pi_lt
  obtain ⟨hs1, hs2⟩ := hs
  obtain ⟨ht1, ht2⟩ := ht
  exact ⟨s5n2_abs_cot_lt_two (by linarith) (by linarith),
    s5n2_abs_cot_lt_two (by linarith) (by linarith),
    s5n2_abs_cot_lt_two (by linarith) (by linarith)⟩

/-- $G_{ss}=-3\cot s+6\cot(s+t)$：`hasDerivAt_GFn_fst` 的导数式再对 $s$ 求导。不在 `main_theorem` 的依赖链上。 -/
theorem hasDerivAt_GFn_ss {s t : ℝ} (hs : Real.sin s ≠ 0) (hst : Real.sin (s + t) ≠ 0) :
    HasDerivAt
      (fun s' => -3 * Real.log |2 * Real.sin s'| + 6 * Real.log |2 * Real.sin (s' + t)| + 3 * uConst)
      (-3 * Real.cot s + 6 * Real.cot (s + t)) s := by
  have A := (s5b_hasDerivAt_log_abs_two_sin hs).const_mul (-3)
  have B := (s5b_hasDerivAt_log_abs_comp_add_right hst).const_mul 6
  exact ((A.add B).add_const (3 * uConst)).congr_deriv (by ring)

/-- $G_{tt}=-2\cot t+6\cot(s+t)$。不在 `main_theorem` 的依赖链上。 -/
theorem hasDerivAt_GFn_tt {s t : ℝ} (ht : Real.sin t ≠ 0) (hst : Real.sin (s + t) ≠ 0) :
    HasDerivAt
      (fun t' => -2 * Real.log |2 * Real.sin t'| + 6 * Real.log |2 * Real.sin (s + t')| + 4 * uConst)
      (-2 * Real.cot t + 6 * Real.cot (s + t)) t := by
  have A := (s5b_hasDerivAt_log_abs_two_sin ht).const_mul (-2)
  have B := (s5b_hasDerivAt_log_abs_comp_add_left hst).const_mul 6
  exact ((A.add B).add_const (4 * uConst)).congr_deriv (by ring)

/-- $G_{st}=6\cot(s+t)$：$\partial_sG$ 对 $t$ 求导。不在 `main_theorem` 的依赖链上。 -/
theorem hasDerivAt_GFn_st {s t : ℝ} (hst : Real.sin (s + t) ≠ 0) :
    HasDerivAt
      (fun t' => -3 * Real.log |2 * Real.sin s| + 6 * Real.log |2 * Real.sin (s + t')| + 3 * uConst)
      (6 * Real.cot (s + t)) t := by
  have B := (s5b_hasDerivAt_log_abs_comp_add_left hst).const_mul 6
  exact (((hasDerivAt_const t (-3 * Real.log |2 * Real.sin s|)).add B).add_const
    (3 * uConst)).congr_deriv (by ring)

/-- 第 392 行：「故 $\lvert G_{ss}\rvert\le18$、$\lvert G_{tt}\rvert\le16$、$\lvert G_{st}\rvert\le12$」。 -/
theorem GFn_second_partials_le {s t : ℝ} (hs : s ∈ Ioo (829 / 1000 : ℝ) (831 / 1000))
    (ht : t ∈ Ioo (1727 / 1000 : ℝ) (1729 / 1000)) :
    |-3 * Real.cot s + 6 * Real.cot (s + t)| ≤ 18 ∧ |-2 * Real.cot t + 6 * Real.cot (s + t)| ≤ 16 ∧
      |6 * Real.cot (s + t)| ≤ 12 := by
  obtain ⟨h1, h2, h3⟩ := abs_cot_lt_two_of_mem hs ht
  obtain ⟨h1a, h1b⟩ := abs_lt.mp h1
  obtain ⟨h2a, h2b⟩ := abs_lt.mp h2
  obtain ⟨h3a, h3b⟩ := abs_lt.mp h3
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- 线段 $a+l(b-a)$（$l\in[0,1]$）留在开区间内（端点都在开区间内）。 -/
theorem s5b_mem_Ioo_segment {a b lo hi l : ℝ} (ha : a ∈ Ioo lo hi) (hb : b ∈ Ioo lo hi)
    (hl : l ∈ Icc (0 : ℝ) 1) : a + l * (b - a) ∈ Ioo lo hi := by
  have := (convex_Ioo lo hi).add_smul_sub_mem ha hb hl
  simpa only [smul_eq_mul] using this


/-- 二次型的绝对值界：$|Xp^2+2Ypq+Zq^2|\le(18+24+16)\cdot10^{-6}$，前提 $|X|\le18$、$|Y|\le12$、$|Z|\le16$、$|p|,|q|\le10^{-3}$。 -/
theorem s5b_quad_abs_le {X Y Z p q : ℝ} (hX : |X| ≤ 18) (hY : |Y| ≤ 12) (hZ : |Z| ≤ 16)
    (hp : |p| ≤ 1 / 1000) (hq : |q| ≤ 1 / 1000) :
    |X * p ^ 2 + 2 * Y * p * q + Z * q ^ 2| ≤ 58 / 1000000 := by
  have hpq : 0 ≤ |p| * |q| := mul_nonneg (abs_nonneg p) (abs_nonneg q)
  have h1 : |X * p ^ 2| ≤ 18 * |p| ^ 2 := by
    calc |X * p ^ 2| = |X| * |p| ^ 2 := by rw [abs_mul, abs_pow]
      _ ≤ 18 * |p| ^ 2 := mul_le_mul_of_nonneg_right hX (sq_nonneg _)
  have h2 : |2 * Y * p * q| ≤ 24 * (|p| * |q|) := by
    calc |2 * Y * p * q| = 2 * |Y| * (|p| * |q|) := by simp only [abs_mul, abs_two]; ring
      _ ≤ 2 * 12 * (|p| * |q|) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY zero_le_two) hpq
      _ = 24 * (|p| * |q|) := by ring
  have h3 : |Z * q ^ 2| ≤ 16 * |q| ^ 2 := by
    calc |Z * q ^ 2| = |Z| * |q| ^ 2 := by rw [abs_mul, abs_pow]
      _ ≤ 16 * |q| ^ 2 := mul_le_mul_of_nonneg_right hZ (sq_nonneg _)
  have t1 := abs_add_le (X * p ^ 2 + 2 * Y * p * q) (Z * q ^ 2)
  have t2 := abs_add_le (X * p ^ 2) (2 * Y * p * q)
  have hPP : |p| * |p| ≤ 1 / 1000 * (1 / 1000) := mul_le_mul hp hp (abs_nonneg p) (by norm_num)
  have hQQ : |q| * |q| ≤ 1 / 1000 * (1 / 1000) := mul_le_mul hq hq (abs_nonneg q) (by norm_num)
  have hPQ : |p| * |q| ≤ 1 / 1000 * (1 / 1000) := mul_le_mul hp hq (abs_nonneg q) (by norm_num)
  have sp : |p| ^ 2 = |p| * |p| := sq _
  have sq' : |q| ^ 2 = |q| * |q| := sq _
  linarith

/-- 第 392 行：「从驻点作二阶 Taylor 展开，一阶项为零，二阶余项模长不超过 $(18+24+16)\cdot10^{-6}/2=29\cdot10^{-6}$」。
驻点 $(s,t)$ 取在表第二行的矩形内；一阶项为零由驻点给出，二阶项由 `GFn_second_partials_le` 的界给出。 -/
theorem GFn_taylor_row_two {s t : ℝ} (hs : s ∈ Ioo (829 / 1000 : ℝ) (831 / 1000))
    (ht : t ∈ Ioo (1727 / 1000 : ℝ) (1729 / 1000)) (hst : IsInteriorStationaryG s t) :
    |GFn (830 / 1000) (1728 / 1000) - GFn s t| ≤ 29 / 1000000 := by
  obtain ⟨-, -, -, hGs, hGt⟩ := hst
  have ha := s5a_pi_gt
  have hs₁ : (830 / 1000 : ℝ) ∈ Ioo (829 / 1000 : ℝ) (831 / 1000) := by norm_num
  have ht₁ : (1728 / 1000 : ℝ) ∈ Ioo (1727 / 1000 : ℝ) (1729 / 1000) := by norm_num
  -- 矩形内 $\sin s,\sin t,\sin(s+t)$ 都不为零
  have sin_s : ∀ x ∈ Ioo (829 / 1000 : ℝ) (831 / 1000), Real.sin x ≠ 0 := fun x hx =>
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])).ne'
  have sin_t : ∀ y ∈ Ioo (1727 / 1000 : ℝ) (1729 / 1000), Real.sin y ≠ 0 := fun y hy =>
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2])).ne'
  have sin_st : ∀ x ∈ Ioo (829 / 1000 : ℝ) (831 / 1000), ∀ y ∈ Ioo (1727 / 1000 : ℝ) (1729 / 1000),
      Real.sin (x + y) ≠ 0 := fun x hx y hy =>
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1, hy.1]) (by linarith [hx.2, hy.2])).ne'
  -- 驻点到 $(0.830,1.728)$ 的线段：$l\mapsto(s+l\,ds,\;t+l\,dt)$，$l\in[0,1]$
  obtain ⟨ds, hds⟩ : ∃ d : ℝ, d = 830 / 1000 - s := ⟨_, rfl⟩
  obtain ⟨dt, hdt⟩ : ∃ d : ℝ, d = 1728 / 1000 - t := ⟨_, rfl⟩
  have hds1 : |ds| ≤ 1 / 1000 := by rw [hds, abs_le]; constructor <;> linarith [hs.1, hs.2]
  have hdt1 : |dt| ≤ 1 / 1000 := by rw [hdt, abs_le]; constructor <;> linarith [ht.1, ht.2]
  have hσ : ∀ l ∈ Icc (0 : ℝ) 1, s + l * ds ∈ Ioo (829 / 1000 : ℝ) (831 / 1000) := fun l hl => by
    rw [hds]; exact s5b_mem_Ioo_segment hs hs₁ hl
  have hθ : ∀ l ∈ Icc (0 : ℝ) 1, t + l * dt ∈ Ioo (1727 / 1000 : ℝ) (1729 / 1000) := fun l hl => by
    rw [hdt]; exact s5b_mem_Ioo_segment ht ht₁ hl
  have hlin : ∀ (a d l : ℝ), HasDerivAt (fun l : ℝ => a + l * d) d l := fun a d l =>
    (((hasDerivAt_id l).mul_const d).const_add a).congr_deriv (by simp)
  have hlin2 : ∀ l : ℝ, HasDerivAt (fun l : ℝ => s + l * ds + (t + l * dt)) (ds + dt) l :=
    fun l => (hlin s ds l).add (hlin t dt l)
  -- $\psi(l)=G(s+l\,ds,\,t+l\,dt)$ 的一阶导数（沿线段，由 $\Lambda$ 的导数逐项求得）
  have hψ1 : ∀ l ∈ Icc (0 : ℝ) 1, HasDerivAt (fun l : ℝ => GFn (s + l * ds) (t + l * dt))
      ((-3 * Real.log |2 * Real.sin (s + l * ds)| + 6 * Real.log |2 * Real.sin (s + l * ds + (t + l * dt))|
          + 3 * uConst) * ds +
        (-2 * Real.log |2 * Real.sin (t + l * dt)| + 6 * Real.log |2 * Real.sin (s + l * ds + (t + l * dt))|
          + 4 * uConst) * dt) l := by
    intro l hl
    have h1 := HasDerivAt.comp (h₂ := lobachevsky) (h := fun l : ℝ => s + l * ds) l
      (hasDerivAt_lobachevsky (sin_s _ (hσ l hl))) (hlin s ds l)
    have h2 := HasDerivAt.comp (h₂ := lobachevsky) (h := fun l : ℝ => t + l * dt) l
      (hasDerivAt_lobachevsky (sin_t _ (hθ l hl))) (hlin t dt l)
    have h3 := HasDerivAt.comp (h₂ := lobachevsky) (h := fun l : ℝ => s + l * ds + (t + l * dt)) l
      (hasDerivAt_lobachevsky (sin_st _ (hσ l hl) _ (hθ l hl))) (hlin2 l)
    have hlinear := ((((hlin s ds l).const_mul 3).add ((hlin t dt l).const_mul 4)).sub_const
      (3 * π)).const_mul uConst
    have h := ((((h1.const_mul 3).add (h2.const_mul 2)).sub (h3.const_mul 6)).add hlinear)
    exact h.congr_deriv (by ring)
  -- 一阶导数在 $l=0$ 处为零（驻点条件）
  have hψ1_zero : (-3 * Real.log |2 * Real.sin (s + 0 * ds)| + 6 * Real.log |2 * Real.sin (s + 0 * ds + (t + 0 * dt))|
          + 3 * uConst) * ds +
        (-2 * Real.log |2 * Real.sin (t + 0 * dt)| + 6 * Real.log |2 * Real.sin (s + 0 * ds + (t + 0 * dt))|
          + 4 * uConst) * dt = 0 := by
    simp only [zero_mul, add_zero]
    linear_combination ds * hGs + dt * hGt
  -- 二阶导数：$\psi''=G_{ss}\Delta s^2+2G_{st}\Delta s\Delta t+G_{tt}\Delta t^2$，各偏导在 $a,b,a+b$ 处取值
  have hψ2 : ∀ l ∈ Icc (0 : ℝ) 1, HasDerivAt (fun l : ℝ =>
      (-3 * Real.log |2 * Real.sin (s + l * ds)| + 6 * Real.log |2 * Real.sin (s + l * ds + (t + l * dt))|
          + 3 * uConst) * ds +
        (-2 * Real.log |2 * Real.sin (t + l * dt)| + 6 * Real.log |2 * Real.sin (s + l * ds + (t + l * dt))|
          + 4 * uConst) * dt)
      ((-3 * Real.cot (s + l * ds) + 6 * Real.cot (s + l * ds + (t + l * dt))) * ds ^ 2
        + 2 * (6 * Real.cot (s + l * ds + (t + l * dt))) * ds * dt
        + (-2 * Real.cot (t + l * dt) + 6 * Real.cot (s + l * ds + (t + l * dt))) * dt ^ 2) l := by
    intro l hl
    have k1 := HasDerivAt.comp (h₂ := fun y => Real.log |2 * Real.sin y|)
      (h := fun l : ℝ => s + l * ds) l (s5b_hasDerivAt_log_abs_two_sin (sin_s _ (hσ l hl))) (hlin s ds l)
    have k2 := HasDerivAt.comp (h₂ := fun y => Real.log |2 * Real.sin y|)
      (h := fun l : ℝ => t + l * dt) l (s5b_hasDerivAt_log_abs_two_sin (sin_t _ (hθ l hl))) (hlin t dt l)
    have k3 := HasDerivAt.comp (h₂ := fun y => Real.log |2 * Real.sin y|)
      (h := fun l : ℝ => s + l * ds + (t + l * dt)) l
      (s5b_hasDerivAt_log_abs_two_sin (sin_st _ (hσ l hl) _ (hθ l hl))) (hlin2 l)
    have h := ((((k1.const_mul (-3)).add (k3.const_mul 6)).add_const (3 * uConst)).mul_const ds).add
      ((((k2.const_mul (-2)).add (k3.const_mul 6)).add_const (4 * uConst)).mul_const dt)
    exact h.congr_deriv (by ring)
  -- 二阶导数的界：由 `GFn_second_partials_le` 的三条界与 $|\Delta s|,|\Delta t|\le10^{-3}$
  have hK : ∀ l ∈ Icc (0 : ℝ) 1,
      |(-3 * Real.cot (s + l * ds) + 6 * Real.cot (s + l * ds + (t + l * dt))) * ds ^ 2
        + 2 * (6 * Real.cot (s + l * ds + (t + l * dt))) * ds * dt
        + (-2 * Real.cot (t + l * dt) + 6 * Real.cot (s + l * ds + (t + l * dt))) * dt ^ 2|
        ≤ 58 / 1000000 := by
    intro l hl
    obtain ⟨c1, c2, c3⟩ := GFn_second_partials_le (hσ l hl) (hθ l hl)
    exact s5b_quad_abs_le c1 c3 c2 hds1 hdt1
  -- 沿线段的一元 Taylor 余项；$\psi'(0)=0$ 由驻点条件给出
  have hT := s5n2_taylor_unit (ψ := fun l : ℝ => GFn (s + l * ds) (t + l * dt))
    (fun l hl => hψ1 l hl) (fun l hl => hψ2 l hl) hK
  have e1 : s + 1 * ds = 830 / 1000 := by rw [hds]; ring
  have e2 : t + 1 * dt = 1728 / 1000 := by rw [hdt]; ring
  simp only [e1, e2, zero_mul, add_zero] at hT
  simp only [zero_mul, add_zero] at hψ1_zero
  rw [hψ1_zero, sub_zero] at hT
  exact hT.trans (by norm_num)

/-- 第 392 行：「从而 $G(s_0,t_0)<4.130629<g_*$，其补角值亦低于 $g_*$」。陈述对表第二行矩形内的内部驻点 $(s,t)$ 给出；
用于 $(s_0(Z),t_0(Z))$ 时，驻点性由 `root_isInteriorStationaryG` 给出。 -/
theorem GFn_row_two_lt {s t : ℝ} (hs : s ∈ Ioo (829 / 1000 : ℝ) (831 / 1000))
    (ht : t ∈ Ioo (1727 / 1000 : ℝ) (1729 / 1000)) (hst : IsInteriorStationaryG s t) :
    GFn s t < 4130629 / 1000000 ∧ (4130629 / 1000000 : ℝ) < gStar ∧
      π * uConst - GFn s t < gStar := by
  obtain ⟨hP1, hP2⟩ := GFn_rational_point_bounds
  have hT := GFn_taylor_row_two hs ht hst
  rw [abs_le] at hT
  obtain ⟨hT1, hT2⟩ := hT
  have hpi : π < 315 / 100 := lt_of_lt_of_eq Real.pi_lt_d2 (by norm_num)
  have hg : (4130629 / 1000000 : ℝ) < gStar := by
    unfold gStar
    norm_num
  have hu : uConst = 97 / 500 := rfl
  refine ⟨by linarith, hg, ?_⟩
  rw [hu]
  unfold gStar
  linarith

/-- 第 392 行：「$M<1.027$」。$M=\Lambda(\beta)+u(\pi-\beta)$，$\beta\in(0.424,0.425)\subset[0,\pi/6]$，$\Lambda$ 在该区间递增。 -/
theorem MConst_lt : MConst < 1027 / 1000 := by
  have ha := s5a_pi_gt
  have hb := s5a_pi_lt
  have hu : uConst = 97 / 500 := rfl
  have hβ : betaConst ∈ Ioo (424 / 1000 : ℝ) (425 / 1000) := s5n2_arcsin_mem
  have hmono := lobachevsky_monotoneOn (a := betaConst) (b := 425 / 1000)
    ⟨by linarith [hβ.1], by linarith [hβ.2]⟩ ⟨by norm_num, by linarith⟩ hβ.2.le
  have hL := s5n2_lobachevsky_0425_lt
  rw [MConst_eq, hu]
  nlinarith [hβ.1]

/-- 第 392 行：「第一行两候选值及边界上界 $4M$（其中 $M<1.027$）均严格小于 $g_*$」。 -/
theorem row_one_and_edges_lt {Z : ℝ} (hZ : Z ∈ Ioo (38637 / 100000 : ℝ) (38639 / 100000))
    (hq : quarticZ Z = 0) :
    GFn (s0Of Z) (t0Of Z) < gStar ∧ π * uConst - GFn (s0Of Z) (t0Of Z) < gStar ∧
      MConst < 1027 / 1000 ∧ 4 * MConst < gStar := by
  have ha := s5a_pi_gt
  have hb := s5a_pi_lt
  have hu : uConst = 97 / 500 := rfl
  have hg : gStar = 413064 / 100000 := rfl
  obtain ⟨-, -, hrow⟩ := quartic_table_row_one hZ
  obtain ⟨hG1, hG2⟩ := hrow hq
  have hM : MConst < 1027 / 1000 := MConst_lt
  refine ⟨by rw [hg]; linarith, by rw [hg, hu]; linarith, hM, by rw [hg]; linarith⟩

/-- 常规补全：$G$ 在紧集 $[0,\pi]^2$ 上取到最大值（第 48 行的「max」）。 -/
theorem exists_isMaxOn_GFn :
    ∃ s ∈ Icc 0 π, ∃ t ∈ Icc 0 π, ∀ s' ∈ Icc 0 π, ∀ t' ∈ Icc 0 π, GFn s' t' ≤ GFn s t := by
  have hK : IsCompact (Icc (0 : ℝ) π ×ˢ Icc (0 : ℝ) π) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨⟨s, t⟩, hst, hmax⟩ := hK.exists_isMaxOn
    ⟨(0, 0), ⟨⟨le_rfl, Real.pi_pos.le⟩, ⟨le_rfl, Real.pi_pos.le⟩⟩⟩
    s5b_continuous_GFn_pair.continuousOn
  exact ⟨s, hst.1, t, hst.2, fun s' hs' t' ht' => isMaxOn_iff.mp hmax (s', t') ⟨hs', ht'⟩⟩

/-- 命题 5.1(1) 证明的骨架：最大点在边界上，或是内部驻点（直线 $s+t=\pi$ 由第 362 行排除）。 -/
theorem isMaxOn_GFn_cases {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π)
    (hmax : ∀ s' ∈ Icc 0 π, ∀ t' ∈ Icc 0 π, GFn s' t' ≤ GFn s t) :
    s = 0 ∨ s = π ∨ t = 0 ∨ t = π ∨ IsInteriorStationaryG s t := by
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
  right; right; right; right
  have hs' : 0 < s := lt_of_le_of_ne hs0 (Ne.symm h1)
  have hsπ' : s < π := lt_of_le_of_ne hsπ h2
  have ht' : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h3)
  have htπ' : t < π := lt_of_le_of_ne htπ h4
  have hopen : IsOpen (Ioo 0 π ×ˢ Ioo 0 π : Set (ℝ × ℝ)) := isOpen_Ioo.prod isOpen_Ioo
  have hloc2 : IsLocalMax (fun p : ℝ × ℝ => GFn p.1 p.2) (s, t) := by
    filter_upwards [hopen.mem_nhds (show (s, t) ∈ Ioo 0 π ×ˢ Ioo 0 π from
      ⟨⟨hs', hsπ'⟩, ⟨ht', htπ'⟩⟩)] with p hp
    exact hmax p.1 ⟨hp.1.1.le, hp.1.2.le⟩ p.2 ⟨hp.2.1.le, hp.2.2.le⟩
  have hst : s + t ≠ π := fun h => not_isLocalMax_GFn hs' ht' h hloc2
  have hsin_s : Real.sin s ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hs' hsπ').ne'
  have hsin_t : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht' htπ').ne'
  have hsin_st : Real.sin (s + t) ≠ 0 := s5b_sin_add_ne_zero hs' hsπ' ht' htπ' hst
  have hloc_s : IsLocalMax (fun s' => GFn s' t) s := by
    filter_upwards [isOpen_Ioo.mem_nhds (show s ∈ Ioo 0 π from ⟨hs', hsπ'⟩)] with x hx
    exact hmax x ⟨hx.1.le, hx.2.le⟩ t ⟨ht0, htπ⟩
  have hloc_t : IsLocalMax (fun t' => GFn s t') t := by
    filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo 0 π from ⟨ht', htπ'⟩)] with x hx
    exact hmax s ⟨hs0, hsπ⟩ x ⟨hx.1.le, hx.2.le⟩
  have E1 := hloc_s.hasDerivAt_eq_zero (hasDerivAt_GFn_fst hsin_s hsin_st)
  have E2 := hloc_t.hasDerivAt_eq_zero (hasDerivAt_GFn_snd hsin_t hsin_st)
  exact ⟨⟨hs', hsπ'⟩, ⟨ht', htπ'⟩, hst, E1, E2⟩

/-- $Z_*$：四次方程的较大正根（第 577 行）。写成正根集的上确界。 -/
noncomputable def zStar : ℝ :=
  sSup {Z : ℝ | 0 < Z ∧ quarticZ Z = 0}

/-- $s_*=s_0(Z_*)$（第 577 行）。 -/
noncomputable def sStar : ℝ := s0Of zStar

/-- $t_*=t_0(Z_*)$（第 577 行）。 -/
noncomputable def tStar : ℝ := t0Of zStar

/-- 锚点：$Z_*\in(1.79172,1.79174)$，且是根（真值约 $1.7917302$）。 -/
theorem zStar_mem : zStar ∈ Ioo (179172 / 100000 : ℝ) (179174 / 100000) ∧ quarticZ zStar = 0 := by
  obtain ⟨-, ⟨r2, ⟨hr2, hq2⟩, hu2⟩⟩ := quarticZ_root_unique
  have hgreat : IsGreatest {Z : ℝ | 0 < Z ∧ quarticZ Z = 0} r2 := by
    refine ⟨⟨lt_trans (by norm_num) hr2.1, hq2⟩, ?_⟩
    rintro Z ⟨hZ, hqZ⟩
    rcases quarticZ_pos_root_mem hZ hqZ with h | h
    · linarith [h.2, hr2.1]
    · exact (hu2 Z ⟨h, hqZ⟩).le
  have hz : zStar = r2 := hgreat.csSup_eq
  rw [hz]
  exact ⟨hr2, hq2⟩

/-- 锚点：$s_*\in(0.829,0.831)$、$t_*\in(1.727,1.729)$（真值约 $0.8299333$、$1.7277907$）。 -/
theorem sStar_tStar_mem :
    sStar ∈ Ioo (829 / 1000 : ℝ) (831 / 1000) ∧ tStar ∈ Ioo (1727 / 1000 : ℝ) (1729 / 1000) := by
  exact quartic_table_row_two zStar_mem.1

/-- 见证：$(s_*,t_*)$ 满足 `IsInteriorStationaryG`（前提可满足）。 -/
theorem isInteriorStationaryG_sStar_tStar : IsInteriorStationaryG sStar tStar := by
  exact root_isInteriorStationaryG zStar_mem.1 zStar_mem.2

/-- 第 392 行「结合后文 $C_*>4.13$」与第 460、577 行所用的 $C_*>4.13$（真值约 $4.130571$）。
原稿没有给出这条的推导：第 392 行引「后文」，第 577 行称「第 5 节已证」，第 5 节的表只给 $G(0.830,1.728)>4$。补法见 `GFn_rational_point_gt_413` 与 `cStar_gt_of_GFn_rational_point`。 -/
theorem cStar_gt : 413 / 100 < cStar := by
  exact cStar_gt_of_GFn_rational_point GFn_rational_point_gt_413 s5b_GFn_le_cStar

/-- 辅助：$G$ 在 $[0,\pi]^2$ 上的最大点处的值不小于 $C_*$。 -/
theorem s5b_cStar_le_of_isMax {s t : ℝ}
    (hmax : ∀ s' ∈ Icc 0 π, ∀ t' ∈ Icc 0 π, GFn s' t' ≤ GFn s t) : cStar ≤ GFn s t := by
  unfold cStar
  apply csSup_le
  · exact ⟨GFn 0 0, Set.mem_image2_of_mem ⟨le_rfl, Real.pi_pos.le⟩ ⟨le_rfl, Real.pi_pos.le⟩⟩
  · rintro _ ⟨s', hs', t', ht', rfl⟩
    exact hmax s' hs' t' ht'

/-- 辅助（第 385 至 392 行，命题 5.1(1) 的证明）：$G$ 在 $[0,\pi]^2$ 上任一最大点处的值小于 $g_*$。
候选只有：四条边（受控于 $4M<g_*$）；内部驻点，即表第一行的 $(s_0,t_0)$ 与补角点（`row_one_and_edges_lt`）、
表第二行的 $(s_0,t_0)$ 与补角点（`GFn_row_two_lt`）。 -/
theorem s5b_isMax_GFn_lt_gStar {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π)
    (hmax : ∀ s' ∈ Icc 0 π, ∀ t' ∈ Icc 0 π, GFn s' t' ≤ GFn s t) : GFn s t < gStar := by
  obtain ⟨⟨r1, ⟨hr1, hq1⟩, -⟩, -⟩ := quarticZ_root_unique
  have hM : 4 * MConst < gStar := (row_one_and_edges_lt hr1 hq1).2.2.2
  obtain ⟨e1, e2, e3, e4⟩ := GFn_edges_le hs ht
  rcases isMaxOn_GFn_cases hs ht hmax with h | h | h | h | h
  · rw [h]; linarith
  · rw [h]; linarith
  · rw [h]; linarith
  · rw [h]; linarith
  · obtain ⟨Z, hZ, hq, hcase⟩ := stationary_eq_s0_t0 h
    rcases quarticZ_pos_root_mem hZ hq with hZ1 | hZ2
    · obtain ⟨hA, hB, -, -⟩ := row_one_and_edges_lt hZ1 hq
      rcases hcase with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
      · rw [h1, h2]; exact hA
      · rw [h1, h2, GFn_pi_sub_pi_sub]; exact hB
    · obtain ⟨hs0, ht0⟩ := quartic_table_row_two hZ2
      obtain ⟨hA, hg, hB⟩ := GFn_row_two_lt hs0 ht0 (root_isInteriorStationaryG hZ2 hq)
      rcases hcase with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
      · rw [h1, h2]; linarith
      · rw [h1, h2, GFn_pi_sub_pi_sub]; exact hB

/-- 辅助（第 392 行「结合后文 $C_*>4.13$，可见较大正根对应 $G$ 在 $[0,\pi]^2$ 上的唯一全局最大点」）：
任一最大点处 $G\ge C_*>4.13$；四边（$\le4M<4.108$）、表第一行两候选（$<-2.6$ 与 $<\pi u+2.8$）、
表第二行补角点（$<\pi u-4+29\cdot10^{-6}$）都低于 $4.13$，只剩表第二行的 $(s_0,t_0)$，即 $(s_*,t_*)$。 -/
theorem s5b_isMax_GFn_eq {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π)
    (hmax : ∀ s' ∈ Icc 0 π, ∀ t' ∈ Icc 0 π, GFn s' t' ≤ GFn s t) : s = sStar ∧ t = tStar := by
  have hC : 413 / 100 < GFn s t := lt_of_lt_of_le cStar_gt (s5b_cStar_le_of_isMax hmax)
  have hpi : π < 315 / 100 := lt_of_lt_of_eq Real.pi_lt_d2 (by norm_num)
  have hu : uConst = 97 / 500 := rfl
  have hpu : π * uConst < 62 / 100 := by rw [hu]; linarith
  have hpu0 : 0 < π * uConst := by rw [hu]; linarith [Real.pi_pos]
  obtain ⟨-, ⟨r2, ⟨hr2, hq2⟩, hu2⟩⟩ := quarticZ_root_unique
  have hM : MConst < 1027 / 1000 := MConst_lt
  obtain ⟨e1, e2, e3, e4⟩ := GFn_edges_le hs ht
  rcases isMaxOn_GFn_cases hs ht hmax with h | h | h | h | h
  · exfalso; rw [h] at hC; linarith
  · exfalso; rw [h] at hC; linarith
  · exfalso; rw [h] at hC; linarith
  · exfalso; rw [h] at hC; linarith
  · obtain ⟨Z, hZ, hq, hcase⟩ := stationary_eq_s0_t0 h
    rcases quarticZ_pos_root_mem hZ hq with hZ1 | hZ2
    · exfalso
      obtain ⟨-, -, hrow⟩ := quartic_table_row_one hZ1
      obtain ⟨hG1, hG2⟩ := hrow hq
      rcases hcase with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
      · rw [h1, h2] at hC; linarith
      · rw [h1, h2, GFn_pi_sub_pi_sub] at hC; linarith
    · obtain ⟨hs0, ht0⟩ := quartic_table_row_two hZ2
      rcases hcase with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
      · have hZz : Z = zStar := (hu2 Z ⟨hZ2, hq⟩).trans (hu2 zStar zStar_mem).symm
        exact ⟨h1.trans (by rw [hZz]; rfl), h2.trans (by rw [hZz]; rfl)⟩
      · exfalso
        have hT := GFn_taylor_row_two hs0 ht0 (root_isInteriorStationaryG hZ2 hq)
        obtain ⟨hP1, -⟩ := GFn_rational_point_bounds
        rw [abs_le] at hT
        rw [h1, h2, GFn_pi_sub_pi_sub] at hC
        linarith [hT.2]

/-- 第 392 行：「可见较大正根对应 $G$ 在 $[0,\pi]^2$ 上的唯一全局最大点」；第 577 行：「第 5 节已证 $C_*=G(s_*,t_*)$」。 -/
theorem cStar_eq :
    sStar ∈ Icc 0 π ∧ tStar ∈ Icc 0 π ∧ cStar = GFn sStar tStar ∧
      ∀ s ∈ Icc 0 π, ∀ t ∈ Icc 0 π, GFn s t ≤ cStar := by
  obtain ⟨s, hs, t, ht, hmax⟩ := exists_isMaxOn_GFn
  obtain ⟨h1, h2⟩ := s5b_isMax_GFn_eq hs ht hmax
  subst h1 h2
  exact ⟨hs, ht, le_antisymm (s5b_cStar_le_of_isMax hmax) (s5b_GFn_le_cStar _ hs _ ht),
    s5b_GFn_le_cStar⟩

/-- 第 392 行的「唯一」：取到 $C_*$ 的点只有 $(s_*,t_*)$。 -/
theorem eq_sStar_tStar_of_GFn_eq {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π)
    (h : GFn s t = cStar) : s = sStar ∧ t = tStar := by
  exact s5b_isMax_GFn_eq hs ht fun s' hs' t' ht' => h ▸ s5b_GFn_le_cStar s' hs' t' ht'

/-- 第 577 行：「$4.13<C_*<4.130682$」的上界；由 `GFn_row_two_lt` 的 $4.130629$ 可得。 -/
theorem cStar_lt : cStar < 4130682 / 1000000 := by
  obtain ⟨-, -, heq, -⟩ := cStar_eq
  obtain ⟨hs, ht⟩ := sStar_tStar_mem
  have h := (GFn_row_two_lt hs ht isInteriorStationaryG_sStar_tStar).1
  rw [heq]
  linarith

/-- 第 435 行用到的 $C_*<g_*$。 -/
theorem cStar_lt_gStar : cStar < gStar := by
  obtain ⟨s, hs, t, ht, hmax⟩ := exists_isMaxOn_GFn
  exact lt_of_le_of_lt (s5b_cStar_le_of_isMax hmax) (s5b_isMax_GFn_lt_gStar hs ht hmax)

end LinearVolumeBound
