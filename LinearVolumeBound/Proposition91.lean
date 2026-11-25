module

public import LinearVolumeBound.KnotPremises

/-!
# 引理 8.1 与命题 9.1 的拼接（原稿第 591 至 652 行、第 662 至 789 行）

命题 9.1：钻孔后的外部 $P$ 有拓扑理想剖分，四面体数 $T\le\lfloor\frac{103}{2E}(V_K-\frac15)\rfloor$。

本文件的每条定理由两个前提结构（`LiteraturePremises`、`AuthorArgumentsUnverified`）的字段、
`HyperboloidModel.lean` 的模型计算与第 8、9 节已证的数值定理推出。陈述顺序照原稿：
引理 8.1（第 595 至 652 行），第 9 节第一步至第五步（第 674 至 789 行）。

钻孔次数 $j$ 是数据 `drillCount`，所以原稿第 700 行「$j$ 必有限」在本模型里以数据的形式预设；
`drill_count_bound` 陈述的是原稿同一句给出的定量内容 $j\le V_K/(v_3-7/25)$。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Finset Matrix

variable (D : KnotData) (lit : GeomLiterature D) (au : GeomAuthor D)
include lit au

/-! ### 辅助引理 -/

omit lit au in
/-- $a=1/(2\sqrt3)>0$。 -/
private theorem s4c_latA_pos : 0 < latA := by
  rw [latA_eq]
  positivity

omit lit au in
/-- 腰长只取两种值：$1$ 或 $2$ 个尖点时 $3a$，至少 $3$ 个尖点时 $16a/5$。 -/
private theorem s4c_waist_cases : D.waist = 3 * latA ∨ D.waist = 16 * latA / 5 := by
  unfold KnotData.waist waistOf
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

omit lit au in
/-- 腰长不小于 $3a$。 -/
private theorem s4c_waist_ge : 3 * latA ≤ D.waist := by
  rcases s4c_waist_cases D with h | h <;> rw [h] <;> linarith [s4c_latA_pos]

omit lit au in
/-- $e^{s/2}=2/\sqrt3$（由 $L=s/2$ 与 `exp_lenL`）。 -/
private theorem s4c_exp_half_sepS : Real.exp (sepS / 2) = 2 / Real.sqrt 3 := by
  have h := exp_lenL
  rw [lenL_eq_half_sepS] at h
  exact h

omit lit au in
/-- $L>0$。 -/
private theorem s4c_lenL_pos : 0 < lenL := by
  unfold lenL
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

omit lit au in
/-- $s>0$。 -/
private theorem s4c_sepS_pos : 0 < sepS := by
  unfold sepS
  exact Real.log_pos (by norm_num)

omit lit au in
/-- $\cosh(\log3)=5/3$。 -/
private theorem s4c_cosh_log_three : Real.cosh (Real.log 3) = 5 / 3 := by
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

omit lit au in
/-- $\int_0^L 4\pi\sinh^2x\,dx=\pi(\sinh2L-2L)$，由原函数 $\pi(\sinh2x-2x)$ 的求导与微积分基本定理得出。 -/
private theorem s4c_integral_sinh_sq (L : ℝ) :
    ∫ x in (0 : ℝ)..L, 4 * π * Real.sinh x ^ 2 = π * (Real.sinh (2 * L) - 2 * L) := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt (fun x : ℝ => π * (Real.sinh (2 * x) - 2 * x)) (4 * π * Real.sinh x ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => Real.sinh (2 * y)) (Real.cosh (2 * x) * 2) x := by
      have h := ((hasDerivAt_id x).const_mul 2).sinh
      simpa using h
    have h2 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have h3 := (h1.sub h2).const_mul π
    convert h3 using 1
    rw [Real.cosh_two_mul, Real.cosh_sq]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x : ℝ => 4 * π * Real.sinh x ^ 2).intervalIntegrable _ _)]
  simp

omit lit au in
/-- 有限非空类型上，各项都大于 $a$ 时，项数乘 $a$ 小于和。 -/
private theorem s4c_card_mul_lt_sum {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (a : ℝ)
    (h : ∀ i, a < f i) : (Fintype.card ι : ℝ) * a < ∑ i, f i := by
  have := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := ι))
    (fun i (_ : i ∈ Finset.univ) => h i)
  simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using this

omit lit au in
/-- 单位向量的内积为 $1$。 -/
private theorem s4c_unit_smul {v : EuclideanSpace ℝ (Fin 3)} (hv : 0 < ‖v‖) :
    inner ℝ (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv.ne', one_pow]

omit lit au in
/-- Gram 型 Cauchy–Schwarz：单位向量 $e,f$ 夹角余弦 $\kappa$，$\langle w,f\rangle=c$、$\langle w,e\rangle=A$、
$\|w\|^2=W$ 时，$(A-c\kappa)^2\le(W-c^2)(1-\kappa^2)$。 -/
private theorem s4c_gram {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e f w : V) (κ c A W : ℝ) (he : inner ℝ e e = 1) (hf : inner ℝ f f = 1)
    (hef : inner ℝ e f = κ) (hwf : inner ℝ w f = c) (hwe : inner ℝ w e = A)
    (hww : inner ℝ w w = W) : (A - c * κ) ^ 2 ≤ (W - c ^ 2) * (1 - κ ^ 2) := by
  have hfe : inner ℝ f e = κ := (real_inner_comm e f).trans hef
  have hfw : inner ℝ f w = c := (real_inner_comm w f).trans hwf
  have huv : inner ℝ (w - c • f) (e - κ • f) = A - c * κ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hwe, hwf, hfe, hf]
    ring
  have huu : inner ℝ (w - c • f) (w - c • f) = W - c ^ 2 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hww, hwf, hfw, hf]
    ring
  have hvv : inner ℝ (e - κ • f) (e - κ • f) = 1 - κ ^ 2 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      he, hef, hfe, hf]
    ring
  have cs := real_inner_mul_inner_self_le (w - c • f) (e - κ • f)
  rw [huv, huu, hvv] at cs
  nlinarith [cs]

omit lit au in
/-- 实数代数核：$0<b\le c\le p_0$，$A\le b$，$(A-c\kappa)^2\le(p_0^2-c^2)(1-\kappa^2)$ 时，
$b^2+c^2-2bc\kappa\le2p_0^2(1-\kappa)$。分两支：$b\ge c\kappa$ 时在 $b=c$ 处取最大；$b<c\kappa$ 时由 Cauchy–Schwarz 的约束。 -/
private theorem s4c_quad (b c A κ p0 : ℝ) (hb : 0 < b) (hbc : b ≤ c) (hc : c ≤ p0) (hA : A ≤ b)
    (hκ1 : κ ≤ 1) (hκ2 : -1 ≤ κ)
    (h : (A - c * κ) ^ 2 ≤ (p0 ^ 2 - c ^ 2) * (1 - κ ^ 2)) :
    b ^ 2 + c ^ 2 - 2 * b * c * κ ≤ 2 * p0 ^ 2 * (1 - κ) := by
  have hc0 : 0 ≤ c := le_trans hb.le hbc
  have hp2 : c ^ 2 ≤ p0 ^ 2 := by nlinarith
  have hk : 0 ≤ 1 - κ := by linarith
  rcases le_or_gt (c * κ) b with h1 | h1
  · have hcb : 0 ≤ c + b - 2 * c * κ := by nlinarith
    have h1' : b ^ 2 + c ^ 2 - 2 * b * c * κ ≤ 2 * c ^ 2 * (1 - κ) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hbc) hcb]
    have h2' : 2 * c ^ 2 * (1 - κ) ≤ 2 * p0 ^ 2 * (1 - κ) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hp2) hk]
    linarith
  · have hpos : 0 ≤ c * κ - b := by linarith
    have hsame : (c * κ - b) ^ 2 ≤ (A - c * κ) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hA) (show (0 : ℝ) ≤ 2 * c * κ - A - b by linarith)]
    have hsin : (b - c * κ) ^ 2 ≤ (p0 ^ 2 - c ^ 2) * (1 - κ ^ 2) := by
      have e : (b - c * κ) ^ 2 = (c * κ - b) ^ 2 := by ring
      linarith
    have hpk : p0 ^ 2 * (1 - κ ^ 2) ≤ 2 * p0 ^ 2 * (1 - κ) := by
      nlinarith [mul_nonneg (sq_nonneg p0) (sq_nonneg (1 - κ))]
    nlinarith [hsin, hpk]

omit lit au in
/-- 支撑向量给出的弦界：$\|x\|\le\|y\|\le p_0$，$w$ 满足 $\|w\|\le p_0$、$\langle w,\hat y\rangle=\|y\|$、
$\langle w,\hat x\rangle\le\|x\|$ 时，$\|x-y\|\le2p_0\sin(\vartheta/2)$，$\vartheta$ 为 $x,y$ 的夹角。 -/
private theorem s4c_chord_bound {x y w : EuclideanSpace ℝ (Fin 3)} {p0 : ℝ}
    (hx0 : 0 < ‖x‖) (hxy : ‖x‖ ≤ ‖y‖) (hy : ‖y‖ ≤ p0) (hw : ‖w‖ ≤ p0)
    (hwy : inner ℝ w (‖y‖⁻¹ • y) = ‖y‖) (hwx : inner ℝ w (‖x‖⁻¹ • x) ≤ ‖x‖) :
    ‖x - y‖ ≤ 2 * p0 * Real.sin (InnerProductGeometry.angle x y / 2) := by
  have hc0 : 0 < ‖y‖ := lt_of_lt_of_le hx0 hxy
  have hp0 : 0 ≤ p0 := le_trans hc0.le hy
  have hx0' : ‖x‖ ≠ 0 := hx0.ne'
  have hc0' : ‖y‖ ≠ 0 := hc0.ne'
  have hef : inner ℝ (‖x‖⁻¹ • x) (‖y‖⁻¹ • y) = Real.cos (InnerProductGeometry.angle x y) := by
    rw [real_inner_smul_left, real_inner_smul_right,
      ← InnerProductGeometry.cos_angle_mul_norm_mul_norm x y]
    field_simp
  have hgram := s4c_gram (‖x‖⁻¹ • x) (‖y‖⁻¹ • y) w (Real.cos (InnerProductGeometry.angle x y))
    ‖y‖ (inner ℝ w (‖x‖⁻¹ • x)) (inner ℝ w w) (s4c_unit_smul hx0) (s4c_unit_smul hc0) hef hwy
    rfl rfl
  have hW : inner ℝ w w ≤ p0 ^ 2 := by
    rw [real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg w]
  have hκ1 : Real.cos (InnerProductGeometry.angle x y) ≤ 1 := Real.cos_le_one _
  have hκ2 : -1 ≤ Real.cos (InnerProductGeometry.angle x y) := Real.neg_one_le_cos _
  have hsq : (inner ℝ w (‖x‖⁻¹ • x) - ‖y‖ * Real.cos (InnerProductGeometry.angle x y)) ^ 2
      ≤ (p0 ^ 2 - ‖y‖ ^ 2) * (1 - Real.cos (InnerProductGeometry.angle x y) ^ 2) := by
    have h1 : 0 ≤ 1 - Real.cos (InnerProductGeometry.angle x y) ^ 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right
      (show inner ℝ w w - ‖y‖ ^ 2 ≤ p0 ^ 2 - ‖y‖ ^ 2 by linarith) h1
    linarith [hgram]
  have hF := s4c_quad ‖x‖ ‖y‖ (inner ℝ w (‖x‖⁻¹ • x)) (Real.cos (InnerProductGeometry.angle x y)) p0
    hx0 hxy hy hwx hκ1 hκ2 hsq
  have hn : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ‖x‖ * ‖y‖ * Real.cos (InnerProductGeometry.angle x y) := by
    rw [norm_sub_sq_real, ← InnerProductGeometry.cos_angle_mul_norm_mul_norm x y]
    ring
  have hθ0 := InnerProductGeometry.angle_nonneg x y
  have hθπ := InnerProductGeometry.angle_le_pi x y
  have hs0 : 0 ≤ Real.sin (InnerProductGeometry.angle x y / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hcos2 : Real.cos (InnerProductGeometry.angle x y) = 2 * Real.cos (InnerProductGeometry.angle x y / 2) ^ 2 - 1 := by
    have h := Real.cos_two_mul (InnerProductGeometry.angle x y / 2)
    rw [show 2 * (InnerProductGeometry.angle x y / 2) = InnerProductGeometry.angle x y by ring] at h
    exact h
  have hsin2 : Real.sin (InnerProductGeometry.angle x y / 2) ^ 2 = (1 - Real.cos (InnerProductGeometry.angle x y)) / 2 := by
    have h := Real.sin_sq_add_cos_sq (InnerProductGeometry.angle x y / 2)
    linarith
  have hY : (2 * p0 * Real.sin (InnerProductGeometry.angle x y / 2)) ^ 2
      = 2 * p0 ^ 2 * (1 - Real.cos (InnerProductGeometry.angle x y)) := by
    have h : (2 * p0 * Real.sin (InnerProductGeometry.angle x y / 2)) ^ 2
        = 4 * p0 ^ 2 * Real.sin (InnerProductGeometry.angle x y / 2) ^ 2 := by ring
    rw [h, hsin2]
    ring
  have hXY : ‖x - y‖ ^ 2 ≤ (2 * p0 * Real.sin (InnerProductGeometry.angle x y / 2)) ^ 2 := by
    rw [hY, hn]
    linarith [hF]
  nlinarith [norm_nonneg (x - y), mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hp0) hs0]

/-! ### 引理 8.1（第 595 至 652 行），对每次钻孔的测地线 -/

/-- 原稿第 599 行：「故两个不交换元素在 $x$ 处的位移不能同时小于 $\log3$。改写回 $X,Y$，得
$\max\{d(Xx,Yx),d(X^{-1}x,Y^{-1}x)\}\ge\log3$」。 -/
theorem margulis_pair {i : ℕ} (hi : i < D.drillCount) (pr : D.LiftPair i) {n : ℕ} (hn : 1 ≤ n) :
    Real.log 3 ≤ max (D.dispBwd pr n) (D.dispFwd pr n) := by
  have hcusp : 1 ≤ D.cusps i := by
    rw [au.cusps_succ i hi.le]
    omega
  have hb1 : 1 ≤ D.KlB1 (D.groupM i) := le_trans hcusp (au.b1_ge_cusps i hi.le hcusp)
  have hinf : D.KlInfVol (D.kerGroup pr n) := au.kernel_infinite_volume i hi pr n hn hb1
  have hmar := lit.margulis_log_three (D.kerGroup pr n) (Or.inl hinf)
  have h : Real.log 3 ≤ max (D.KlDisp (D.kerA pr n) (D.midPt pr)) (D.KlDisp (D.kerB pr n) (D.midPt pr)) :=
    hmar (D.kerA pr n) (D.kerB pr n) (D.midPt pr) (au.lift_noncommuting i hi pr n hn)
  rw [(au.displacement_rewrite i hi pr n hn).1, (au.displacement_rewrite i hi pr n hn).2] at h
  exact h

/-- 式 (8.1)：「$S^2=A^2+(C\sin p-B\cos p)^2\ge\sinh^2(\frac12\log3)=\frac13$」。 -/
theorem eight_one {i : ℕ} (hi : i < D.drillCount) (pr : D.LiftPair i) {n : ℕ} (hn : 1 ≤ n) :
    1 / 3 ≤ sSq n (D.len i) (D.pairTheta pr) (D.pairR pr) (D.pairP pr) := by
  have hm := margulis_pair D lit au hi pr hn
  obtain ⟨-, -, -, -, -, hFw, hBw⟩ := au.model_placement i hi pr n hn
  have hF := helix_halfTurn_sSq n (D.len i) (D.pairTheta pr) (D.pairR pr) (D.pairP pr)
  have hB := helixInv_halfTurn_sSq n (D.len i) (D.pairTheta pr) (D.pairR pr) (D.pairP pr)
  have hc3 := s4c_cosh_log_three
  have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  rcases le_max_iff.mp hm with h | h
  · have hle : Real.cosh (Real.log 3) ≤ Real.cosh (D.dispBwd pr n) :=
      Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg h3, abs_of_nonneg (le_trans h3 h)]; exact h)
    linarith
  · have hle : Real.cosh (Real.log 3) ≤ Real.cosh (D.dispFwd pr n) :=
      Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg h3, abs_of_nonneg (le_trans h3 h)]; exact h)
    linarith

/-- 原稿第 613 至 650 行：「先证 $r>r_0$……处处与 (8.1) 矛盾」。 -/
theorem pairR_gt_tubeR0 {i : ℕ} (hi : i < D.drillCount) (pr : D.LiftPair i) : tubeR0 < D.pairR pr := by
  by_contra hcon
  push_neg at hcon
  have hℓ0 : 0 ≤ D.len i := (au.drilled_length i hi).1.le
  have hℓ1 : D.len i ≤ lenL := (au.drilled_length i hi).2.le
  obtain ⟨hr0, hθ0, hθ1, hp0, hp1, -, -⟩ := au.model_placement i hi pr 1 le_rfl
  obtain ⟨n, hn, hlt⟩ := exists_sSq_lt (D.len i) (D.pairR pr) (D.pairTheta pr) (D.pairP pr)
    hℓ0 hℓ1 hr0 hcon hθ0 hθ1 hp0 hp1
  have hn1 : 1 ≤ n := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    omega
  have := eight_one D lit au hi pr hn1
  linarith

/-- 原稿第 650 行：「因此最大嵌入管半径 $R\ge r_0$」。 -/
theorem tube_ge_tubeR0 {i : ℕ} (hi : i < D.drillCount) : tubeR0 ≤ D.tube i := by
  exact au.tube_ge_of_pairs i hi tubeR0 (fun pr => pairR_gt_tubeR0 D lit au hi pr)

/-- 钻孔序列的每个 $M_i$（$i\le j$）都是双曲流形，由 $M_0$ 双曲与钻孔双曲性归纳得出。 -/
private theorem s4c_hypM_le : ∀ i : ℕ, i ≤ D.drillCount → D.hypM i := by
  intro i
  induction i with
  | zero => intro _; exact au.knot_hyperbolic
  | succ k ih => intro hk; exact au.drill_hyperbolic k (by omega) (ih (by omega))

/-- 引理 8.1（原稿第 593、652 行）：长度 $\ell\le L$ 的本原闭测地线的最大嵌入管半径严格大于 $\operatorname{artanh}(1/2)$。
这里对每次钻去的测地线陈述。 -/
theorem lemma_8_1 {i : ℕ} (hi : i < D.drillCount) : tubeR1 < D.tube i := by
  exact tube_radius_gt_r1 (tube_ge_tubeR0 D lit au hi) (au.drilled_length i hi).2.le
    (lit.tube_area i hi (s4c_hypM_le D lit au i hi.le))

/-! ### 第一步：钻孔体积与终止性（第 674 至 700 行） -/

/-- 原稿第 674 行：「具有大于 $\operatorname{artanh}(1/2)\approx0.549>0.531$ 的嵌入管半径」。 -/
theorem tube_gt_0531 {i : ℕ} (hi : i < D.drillCount) : 531 / 1000 < D.tube i := by
  exact lt_trans artanh_half_gt (lemma_8_1 D lit au hi)

omit lit au in
/-- 原稿第 674、677 行的 $B^{-1}(2\pi\ell)$（「反函数取递减支」）存在：$0\le\ell\le L$ 时递减支上有 $z_0$ 使 $B(z_0)=2\pi\ell$。 -/
theorem inverse_branch_exists {ℓ : ℝ} (h0 : 0 ≤ ℓ) (h1 : ℓ ≤ lenL) :
    ∃ z₀ : ℝ, Real.sqrt (Real.sqrt 5 - 2) ≤ z₀ ∧ z₀ ≤ 1 ∧ hkB z₀ = 2 * π * ℓ := by
  obtain ⟨hlt, hanti⟩ := hkB_strictAntiOn
  have hlow1 : Real.sqrt (Real.sqrt 5 - 2) ≤ 1 := hlt.le.trans (by norm_num)
  have hcont : ContinuousOn hkB (Set.Icc (Real.sqrt (Real.sqrt 5 - 2)) 1) := by
    unfold hkB
    refine ContinuousOn.div ?_ ?_ ?_
    · exact (by fun_prop : Continuous fun z : ℝ => tubeK * z * (1 - z ^ 2)).continuousOn
    · exact (by fun_prop : Continuous fun z : ℝ => 1 + z ^ 2).continuousOn
    · intro z _
      positivity
  have hkB1 : hkB 1 = 0 := by
    unfold hkB
    norm_num
  have hL : 2 * π * ℓ ≤ 2 * π * lenL := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hval := tubeH1_values_gt.2.1
  have hkey : 4 * tubeK / 15 ≤ tubeK * (16 / 25) * (369 / 881) := by
    unfold tubeK
    norm_num
  have h16 : hkB (16 / 25) ≤ hkB (Real.sqrt (Real.sqrt 5 - 2)) :=
    hanti.antitoneOn ⟨le_rfl, hlow1⟩ ⟨hlt.le, by norm_num⟩ hlt.le
  rw [hkB_sixteen_twentyfifths_eq] at h16
  have hmem : 2 * π * ℓ ∈ Set.Icc (hkB 1) (hkB (Real.sqrt (Real.sqrt 5 - 2))) := by
    constructor
    · rw [hkB1]
      exact mul_nonneg (by positivity) h0
    · linarith
  obtain ⟨z₀, hz₀, hfz⟩ := intermediate_value_Icc' hlow1 hcont hmem
  exact ⟨z₀, hz₀.1, hz₀.2, hfz⟩

/-- 原稿第 697 行：「$\Delta V\le\ldots<\frac{7}{25}$」：每次钻孔的体积增量小于 $7/25$。 -/
theorem drill_increment_lt {i : ℕ} (hi : i < D.drillCount) : D.vol (i + 1) - D.vol i < 7 / 25 := by
  obtain ⟨hℓ0, hℓ1⟩ := au.drilled_length i hi
  obtain ⟨z₀, hz0, hz1, hB⟩ := inverse_branch_exists hℓ0.le hℓ1.le
  have hz16 : 16 / 25 < z₀ := lower_limit_gt hℓ1.le hz0 hz1 hB
  have hinc := au.drill_volume_increment i hi (tube_gt_0531 D lit au hi) z₀ hz0 hz1 hB
  exact lt_of_le_of_lt hinc (delta_v_lt hz16.le hz1)

/-- 钻去前 $i\le j$ 次时体积增量之和：$V_i-V_K\le 7i/25$。 -/
private theorem s4c_vol_le : ∀ i : ℕ, i ≤ D.drillCount → D.vol i - D.volK ≤ 7 * i / 25 := by
  intro i
  induction i with
  | zero =>
    intro _
    simp [KnotData.volK]
  | succ k ih =>
    intro hk
    have h1 := drill_increment_lt D lit au (show k < D.drillCount by omega)
    have h2 := ih (by omega)
    push_cast
    linarith

/-- 原稿第 700 行：「经 $j$ 次后……体积至多为 $V_K+7j/25$」；$j\ge1$ 时严格。 -/
theorem vol_drill_le :
    D.vol D.drillCount - D.volK ≤ 7 * D.drillCount / 25 ∧
      (1 ≤ D.drillCount → D.vol D.drillCount - D.volK < 7 * D.drillCount / 25) := by
  refine ⟨s4c_vol_le D lit au D.drillCount le_rfl, fun h1 => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, D.drillCount = k + 1 := ⟨D.drillCount - 1, by omega⟩
  have h1' := drill_increment_lt D lit au (show k < D.drillCount by omega)
  have h2 := s4c_vol_le D lit au k (by omega)
  rw [hk]
  push_cast
  linarith

/-- 原稿第 700 行：「而由 Adams [1]，$(j+1)$-尖点双曲流形体积至少为 $(j+1)v_3$（$v_3>7/25$）。故 $j$ 必有限」：
$j\le V_K/(v_3-7/25)$。 -/
theorem drill_count_bound : (D.drillCount : ℝ) ≤ D.volK / (v3 - 7 / 25) := by
  have hv : (7 / 25 : ℝ) < v3 := by
    unfold v3
    exact three_lobachevsky_pi_div_three_gt
  have hc : (D.cusps D.drillCount : ℝ) = (D.drillCount : ℝ) + 1 := by
    rw [au.cusps_succ D.drillCount le_rfl]
    push_cast
    ring
  have had := lit.adams D.drillCount le_rfl (s4c_hypM_le D lit au D.drillCount le_rfl)
  rw [hc] at had
  have hvol := (vol_drill_le D lit au).1
  exact drill_count_le hv D.drillCount (by linarith)

/-! ### 第二步：尖点与紧部分离网（第 702 至 714 行） -/

/-- 原稿第 704 行：「当至少有 $3$ 个尖点时，$b_1(P)\ge3$」：由 $b_1(M)\ge k$（第 595 行，`b1_ge_cusps`）取 $M=P$ 推出。 -/
theorem b1_ge_three : 3 ≤ D.cusps D.drillCount → 3 ≤ D.KlB1 D.groupP := by
  intro h
  exact le_trans h (au.b1_ge_cusps D.drillCount le_rfl (by omega))

/-- 原稿第 704 行：「因 $We^{s/2}$ 在两种情形下分别为 $1$ 与 $16/15\le2/\sqrt3$」：所选腰长扩张 $s/2$ 后仍可同时嵌入。 -/
theorem top_embeds : D.cuspEmbeds (D.waist * Real.exp (sepS / 2)) := by
  have hs3 : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rcases le_or_gt (D.cusps D.drillCount) 2 with h | h
  · have hW : D.waist = 3 * latA := by
      unfold KnotData.waist waistOf
      rw [if_pos h]
    have e : 3 * latA * (2 / Real.sqrt 3) = 1 := by
      rw [latA_eq]
      field_simp
      nlinarith [hsq]
    rw [hW, s4c_exp_half_sepS, e]
    exact au.jorgensen_embedding
  · have hW : D.waist = 16 * latA / 5 := by
      unfold KnotData.waist waistOf
      rw [if_neg (by omega)]
    have e : 16 * latA / 5 * (2 / Real.sqrt 3) = 16 / 15 := by
      rw [latA_eq]
      field_simp
      nlinarith [hsq]
    have hle : (16 : ℝ) / 15 ≤ 2 / Real.sqrt 3 := by
      rw [le_div_iff₀ hs3]
      nlinarith [hsq, hs3]
    have h3 : 3 ≤ D.cusps D.drillCount := by omega
    have hM : MargulisAt D D.groupP (Real.log 3) :=
      lit.margulis_log_three D.groupP (Or.inr (b1_ge_three D lit au h3))
    rw [hW, s4c_exp_half_sepS, e]
    exact au.embeds_mono (2 / Real.sqrt 3) (16 / 15) (au.margulis_embedding hM) (by norm_num) hle

/-- 原稿第 704 行：「所选截面（称顶层）界定的极限球内部不交，且普适覆盖中不同顶层极限球间距至少为 $s$」。 -/
theorem top_sep_holds : D.topSep := by
  exact au.top_separated (top_embeds D lit au)

/-- 原稿第 706 行：「$n=\lfloor H/a\rfloor\ge2$……每个尖点商截面含 $3n\ge6$ 个网点」。 -/
theorem top_count_ge_six (c : D.Cusp) : 6 ≤ D.topCount c := by
  obtain ⟨hcnt, -⟩ := au.top_count c
  obtain ⟨h2n, -, -⟩ := row_count_and_spacing s4c_latA_pos (s4c_waist_ge D) (au.reduced_basis c).2
  rw [hcnt]
  omega

/-- 原稿第 706 至 712 行：「必可在长 $p/2$ 的闭弧内选得……得平面覆盖半径平方满足……$<\frac34a^2$」。 -/
theorem planarCovSq_lt (c : D.Cusp) : D.planarCovSq c < 3 / 4 * latA ^ 2 := by
  have hW : 3 * latA ≤ D.waist := s4c_waist_ge D
  obtain ⟨h2n, hlo, hhi⟩ := row_count_and_spacing s4c_latA_pos hW (au.reduced_basis c).2
  set n : ℤ := ⌊D.latH c / latA⌋ with hn_def
  have hm2 : 2 ≤ n.toNat := by omega
  have hpW : 0 < D.waist / 3 := by linarith [s4c_waist_ge D, s4c_latA_pos]
  obtain ⟨i, hi, m, hm1, hm2'⟩ :=
    exists_offset (p := D.waist / 3) (x₀ := D.latTau c / (n.toNat : ℝ)) hpW hm2
  obtain ⟨u, hu0, hu1, hcov⟩ := au.planar_cover c ⟨i, hi, m, hm1, hm2'⟩
  have hp1 : D.waist / 3 ≤ 16 * latA / 15 := by
    rcases s4c_waist_cases D with h | h <;> rw [h] <;> linarith [s4c_latA_pos]
  have hcr := cover_radius_le s4c_latA_pos hlo hhi.le hpW hp1 hu0 hu1
  have hA2 : 0 < latA ^ 2 := pow_pos s4c_latA_pos 2
  have hfin := mul_lt_mul_of_pos_left cover_radius_numeric.2 hA2
  linarith [le_trans hcov hcr, hfin]

/-- 原稿第 714 行：「在 $z_-,z_+$ 处右端除以 $a^2$ 均为 $37/49>3/4$，由关于 $z'$ 的凹性知」：高度带内平面覆盖半径平方
小于 $2z'\cosh s-z'^2-1$。 -/
theorem planarCovSq_lt_band (c : D.Cusp) {z : ℝ} (h0 : zMinus ≤ z) (h1 : z ≤ zPlus) :
    D.planarCovSq c < 2 * z * Real.cosh sepS - z ^ 2 - 1 := by
  exact lt_trans (planarCovSq_lt D lit au c) (band_cover h0 h1)

/-- 原稿第 714 行：网点的 $s$-球覆盖全部有限体积部分。 -/
theorem net_covers_holds : D.netCovers := by
  exact au.net_covers (au.band_covered (fun c z h0 h1 => planarCovSq_lt_band D lit au c h0 h1))

/-! ### 第三步：等变 Delaunay 剖分（第 716 至 718 行） -/

/-- 原稿第 716 行：紧胞与非紧胞都有半径不超过 $s$ 的空球。 -/
theorem delaunay_small_holds : D.delaunaySmall := by
  exact au.delaunay_small (net_covers_holds D lit au)
    (lit.deBlois (s4c_hypM_le D lit au D.drillCount le_rfl) au.net_separated)
    (fun c => planarCovSq_lt_band D lit au c (by unfold zMinus zPlus; norm_num) le_rfl)

/-- 原稿第 718 行：「$b_1(P)>0$」：由 `b1_ge_cusps` 与 `cusps_succ` 推出。 -/
theorem b1_pos : 0 < D.KlB1 D.groupP := by
  have hc : 1 ≤ D.cusps D.drillCount := by
    rw [au.cusps_succ D.drillCount le_rfl]
    omega
  have h := au.b1_ge_cusps D.drillCount le_rfl hc
  show 0 < D.KlB1 (D.groupM D.drillCount)
  omega

/-- 原稿第 718 行：混合剖分的每条有限边落在半径至多 $s$ 的空支撑球上。 -/
theorem support_balls_holds : D.supportBalls := by
  exact au.support_balls (lit.boyer_rolfsen_wiest (b1_pos D lit au) au.irreducible_orientable)
    (delaunay_small_holds D lit au)

/-! ### 第四步：核心体积与邻点数上界（第 720 至 758 行） -/

/-- 原稿第 720 行：「因 $s<0.292$，由 [8, 定理 1.5(4)]，在 $v$ 处位移小于 $s$ 的覆盖变换彼此交换」。 -/
theorem short_commute_P : ShortCommute D D.groupP sepS := by
  intro g h x hg hh
  by_contra hc
  have hM : 292 / 1000 ≤ max (D.KlDisp g x) (D.KlDisp h x) :=
    lit.margulis_0292 D.groupP (by have := b1_pos D lit au; omega) g h x hc
  have hs := sepS_lt_0292
  have : max (D.KlDisp g x) (D.KlDisp h x) < 292 / 1000 :=
    max_lt (lt_trans hg hs) (lt_trans hh hs)
  linarith

/-- 原稿第 720 行：「故此类非平凡元至多为本原元 $g$ 与 $g^{-1}$」。 -/
theorem short_cyclic_holds : D.shortCyclic := by
  exact au.short_elements (short_commute_P D lit au) au.final_systole
    (by linarith [s4c_waist_ge D, s4c_latA_pos])

/-- 原稿第 723 行：「对体积元 $\sinh^2x\,dx\,d\omega$ 积分得 $\operatorname{Vol}(D_v\cap B(v,L))\ge\pi[(1+\cosh(2L))\tanh(L/2)-L]=E$」。 -/
theorem core_ge_E (v : D.NetPt) : coreE ≤ D.coreVol v := by
  have h1 := au.core_ge_integral (short_cyclic_holds D lit au) v
  have h2 := core_volume_integral
  have h3 := coreE_eq_formula
  linarith

/-- 原稿第 726、776 行：顶层网点的核心体积是整球体积 $B(L)=\pi(\sinh(2L)-2L)$。 -/
theorem top_core_eq {v : D.NetPt} (hv : (D.topCusp v).isSome) :
    D.coreVol v = π * (Real.sinh (2 * lenL) - 2 * lenL) := by
  rw [au.top_core_full (top_sep_holds D lit au) v hv, s4c_integral_sinh_sq]

/-- 原稿第 728 至 731 行：「故后一界恒成立，结合 Poincaré 距离公式有 $\sin\frac\vartheta2\ge\frac{\sinh(d(h_1,h_2)/2)}{\sinh(2s)}$」。 -/
theorem nbr_sin_half_angle_ge {v : D.NetPt} {h₁ h₂ : D.Nbr v} (hne : h₁ ≠ h₂) :
    Real.sinh (D.nbrDist h₁ h₂ / 2) / Real.sinh (2 * sepS) ≤ Real.sin (D.nbrAngle h₁ h₂ / 2) := by
  have hsb := support_balls_holds D lit au
  have hnorm := au.nbr_norm hsb
  have hs0 : 0 < sepS := s4c_sepS_pos
  have hsinh : 0 < Real.sinh (2 * sepS) := Real.sinh_pos_iff.mpr (by linarith)
  have hbound : ∀ g k : D.Nbr v, g ≠ k → ‖D.nbrPos g‖ ≤ ‖D.nbrPos k‖ →
      ‖D.nbrPos g - D.nbrPos k‖ / Real.sqrt ((1 - ‖D.nbrPos g‖ ^ 2) * (1 - ‖D.nbrPos k‖ ^ 2))
        ≤ Real.sinh (2 * sepS) * Real.sin (InnerProductGeometry.angle (D.nbrPos g) (D.nbrPos k) / 2) := by
    intro g k hgk hle
    obtain ⟨w, hw, hwk, hwg⟩ := au.support_diameter hsb v g k hgk hle
    have hdel := s4c_chord_bound (hnorm v g).1 hle (hnorm v k).2 hw hwk hwg
    exact poincare_bound hs0 (hnorm v g).1.le (hnorm v g).2 (hnorm v k).1.le (hnorm v k).2
      (norm_nonneg _) hdel
  have hmain : Real.sinh (D.nbrDist h₁ h₂ / 2)
      ≤ Real.sinh (2 * sepS) * Real.sin (D.nbrAngle h₁ h₂ / 2) := by
    rw [au.poincare_distance v h₁ h₂]
    rcases le_total ‖D.nbrPos h₁‖ ‖D.nbrPos h₂‖ with hle | hle
    · exact hbound h₁ h₂ hne hle
    · have h' := hbound h₂ h₁ hne.symm hle
      rw [norm_sub_rev, mul_comm (1 - ‖D.nbrPos h₂‖ ^ 2), InnerProductGeometry.angle_comm] at h'
      exact h'
  rw [div_le_iff₀ hsinh]
  linarith [hmain]

/-- 原稿第 734 行：「间距不小于 $s$ 的两邻点对应球冠内部不交」：方向角距至少 $2\alpha$。 -/
theorem nbr_caps_disjoint {v : D.NetPt} {h₁ h₂ : D.Nbr v} (hne : h₁ ≠ h₂) (hd : sepS ≤ D.nbrDist h₁ h₂) :
    2 * Real.arcsin capU ≤ D.nbrAngle h₁ h₂ := by
  exact caps_disjoint hd (InnerProductGeometry.angle_nonneg (D.nbrPos h₁) (D.nbrPos h₂))
    (InnerProductGeometry.angle_le_pi (D.nbrPos h₁) (D.nbrPos h₂))
    (nbr_sin_half_angle_ge D lit au hne)

/-- 原稿第 734 行：「对于间距小于 $s$ 的例外点对……其方向角距仍至少为 $2\beta$」。 -/
theorem nbr_caps_exceptional {v : D.NetPt} {h₁ h₂ : D.Nbr v} (hne : h₁ ≠ h₂) :
    2 * Real.arcsin capSinBeta ≤ D.nbrAngle h₁ h₂ := by
  exact caps_exceptional (au.nbr_dist_ge (short_cyclic_holds D lit au) v h₁ h₂ hne)
    (InnerProductGeometry.angle_nonneg (D.nbrPos h₁) (D.nbrPos h₂))
    (InnerProductGeometry.angle_le_pi (D.nbrPos h₁) (D.nbrPos h₂))
    (nbr_sin_half_angle_ge D lit au hne)

/-- 原稿第 742 行：「故每条链至多 $8$ 个点」。 -/
theorem chainSize_le_eight (v : D.NetPt) (i : Fin (D.chainCount v)) : D.chainSize v i ≤ 8 := by
  have h := au.chain_length (short_cyclic_holds D lit au) v i
  have h4 := four_sepS_eq
  have hL := s4c_lenL_pos
  have hlt : ((D.chainSize v i : ℝ) - 1) < 8 := by
    by_contra hc
    push_neg at hc
    nlinarith
  have h9 : (D.chainSize v i : ℝ) < 9 := by linarith
  have h9' : D.chainSize v i < 9 := by exact_mod_cast h9
  omega

/-- 原稿第 742 行：「例外边数不超过邻点数 $k_v$ 的 $7/8$」。 -/
theorem excEdges_le (v : D.NetPt) : (D.excEdgeCount v : ℝ) ≤ 7 / 8 * D.kv v := by
  obtain ⟨h1, h2, h3⟩ := au.chain_structure (short_cyclic_holds D lit au) v
  have hc : ∀ i, 1 ≤ D.chainSize v i ∧ D.chainSize v i ≤ 8 :=
    fun i => ⟨h3 i, chainSize_le_eight D lit au v i⟩
  have hcast : (D.excEdgeCount v : ℝ) = ∑ i, ((D.chainSize v i : ℝ) - 1) := by
    rw [h1, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [Nat.cast_sub (h3 i), Nat.cast_one])
  have hsum : (∑ i, (D.chainSize v i : ℝ)) = D.kv v := by
    rw [← Nat.cast_sum, h2]
  have hb := chain_edges_le (D.chainSize v) hc
  rw [hcast]
  rw [hsum] at hb
  exact hb

/-- 原稿第 744 行：「故 $k_v(A-7O/8)\le4\pi$」。 -/
theorem kv_cap_ineq (v : D.NetPt) : (D.kv v : ℝ) * (capArea - 7 * lensArea / 8) ≤ 4 * π := by
  have hcap := au.cap_union v
    (fun h₁ h₂ hne hd => nbr_caps_disjoint D lit au hne hd)
    (fun h₁ h₂ hne _ => au.lens_overlap (D.nbrAngle h₁ h₂) (nbr_caps_exceptional D lit au hne)
      (InnerProductGeometry.angle_le_pi (D.nbrPos h₁) (D.nbrPos h₂)))
  have hlens : 0 ≤ lensArea := by
    have := (capArea_lensArea_bounds).2.2.1
    linarith
  have he := excEdges_le D lit au v
  have hmul := mul_le_mul_of_nonneg_right he hlens
  linarith

/-- 原稿第 758 行：「从而对所有有限网点一致有 $k_v\le107$」。 -/
theorem kv_le_107 (v : D.NetPt) : D.kv v ≤ 107 := by
  exact kv_le (kv_cap_ineq D lit au v)

/-! ### 第五步：骨架坍缩与体积结算（第 760 至 789 行） -/

/-- 原稿第 763 行：「即 $M=\frac12\sum_vk_v-m+b$」。 -/
theorem mixedTetra_eq :
    (D.mixedTetra : ℝ) = 1 / 2 * ∑ v, (D.kv v : ℝ) - Fintype.card D.NetPt + D.topNum := by
  exact tetra_count au.corner_count

/-- 原稿第 771 行：「故真顶点数至多为 $M-2b-(m-b)=\sum_v(k_v/2-2)$」。 -/
theorem trueVerts_le_sum : (D.trueVerts : ℝ) ≤ ∑ v, ((D.kv v : ℝ) / 2 - 2) := by
  have hM := mixedTetra_eq D lit au
  have hc := au.collapse_true_vertices
  have hsum : ∑ v, ((D.kv v : ℝ) / 2 - 2)
      = 1 / 2 * ∑ v, (D.kv v : ℝ) - 2 * (Fintype.card D.NetPt : ℝ) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hsum]
  linarith

/-- 原稿第 774 行：「故存在拓扑理想剖分满足 $T\le\sum_v(k_v/2-2)$」。 -/
theorem T_le_sum : (D.T : ℝ) ≤ ∑ v, ((D.kv v : ℝ) / 2 - 2) := by
  have h1 : D.T ≤ D.trueVerts :=
    lit.matveev (s4c_hypM_le D lit au D.drillCount le_rfl) au.collapse_is_spine
  have h2 : (D.T : ℝ) ≤ (D.trueVerts : ℝ) := by exact_mod_cast h1
  linarith [trueVerts_le_sum D lit au]

/-- 原稿第 776 行：「令密度 $D=103/(2E)$。因 $k_v/2-2\le103/2$ 而每个网点核心体积至少为 $E$，按密度 $D$ 分配核心体积即可支付
全部 $T$ 片四面体」：$T\le\frac{103}{2E}\cdot mE$。 -/
theorem T_le_payment : (D.T : ℝ) ≤ 103 / (2 * coreE) * (Fintype.card D.NetPt * coreE) := by
  have hE : 0 < coreE := coreE_bound.1
  have h1 : ∑ v, ((D.kv v : ℝ) / 2 - 2) ≤ ∑ _v : D.NetPt, (103 / 2 : ℝ) :=
    Finset.sum_le_sum (fun v _ => kv_half_sub_le (kv_le_107 D lit au v))
  have h2 : ∑ _v : D.NetPt, (103 / 2 : ℝ) = Fintype.card D.NetPt * (103 / 2) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h3 : 103 / (2 * coreE) * (Fintype.card D.NetPt * coreE) = Fintype.card D.NetPt * (103 / 2) := by
    field_simp
  linarith [T_le_sum D lit au]

/-- 原稿第 782 行：「有 $1$ 或 $2$ 个尖点时（$W=3a$）有 $Q>11/50$；至少 $3$ 个尖点时（$W=16a/5$）有 $Q>13/50$」：深尖点体积的下界。 -/
theorem deep_vol_gt (c : D.Cusp) :
    (D.cusps D.drillCount ≤ 2 → 11 / 50 < D.deepVol c) ∧ (3 ≤ D.cusps D.drillCount → 13 / 50 < D.deepVol c) := by
  have hb := au.deep_cusp_vol c
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hW : D.waist = 3 * latA := by
      unfold KnotData.waist waistOf
      rw [if_pos h]
    have := deep_cusp_volume.1
    rw [hW] at hb
    linarith
  · have hW : D.waist = 16 * latA / 5 := by
      unfold KnotData.waist waistOf
      rw [if_neg (by omega)]
    have := deep_cusp_volume.2
    rw [hW] at hb
    linarith

/-- 原稿第 782 行：「每个尖点至少有 $6$ 个顶层点，计入各点 $>1/300$ 的余量，两种情形下每尖点未用于支付四面体的闲置体积分别大于
$6/25$ 与 $7/25$」：闲置体积 = 深尖点体积 + 该尖点各顶层点的余量 $B(L)-E$。 -/
theorem idle_per_cusp (c : D.Cusp) :
    (D.cusps D.drillCount ≤ 2 →
        6 / 25 < D.deepVol c + D.topCount c * (π * (Real.sinh (2 * lenL) - 2 * lenL) - coreE)) ∧
      (3 ≤ D.cusps D.drillCount →
        7 / 25 < D.deepVol c + D.topCount c * (π * (Real.sinh (2 * lenL) - 2 * lenL) - coreE)) := by
  have hbs := ball_surplus
  have hx : 1 / 300 < π * (Real.sinh (2 * lenL) - 2 * lenL) - coreE := by
    linarith [hbs.1, hbs.2.1, hbs.2.2.2]
  have hx0 : 0 ≤ π * (Real.sinh (2 * lenL) - 2 * lenL) - coreE := by linarith
  have h6 : (6 : ℝ) ≤ D.topCount c := by exact_mod_cast top_count_ge_six D lit au c
  have hprod : 6 * (π * (Real.sinh (2 * lenL) - 2 * lenL) - coreE)
      ≤ D.topCount c * (π * (Real.sinh (2 * lenL) - 2 * lenL) - coreE) :=
    mul_le_mul_of_nonneg_right h6 hx0
  constructor
  · intro h
    have hQ := (deep_vol_gt D lit au c).1 h
    have := (idle_volume hx).1 hQ
    linarith
  · intro h
    have hQ := (deep_vol_gt D lit au c).2 h
    have := (idle_volume hx).2 hQ
    linarith

/-- 原稿第 782、784 行：核心体积按 $E$ 支付四面体，其余（顶层点余量与深尖点）是闲置体积；两者之和不超过 $P$ 的体积。 -/
theorem volume_budget :
    Fintype.card D.NetPt * coreE +
        ∑ c, (D.deepVol c + D.topCount c * (π * (Real.sinh (2 * lenL) - 2 * lenL) - coreE)) ≤
      D.vol D.drillCount := by
  classical
  have hdis := au.volume_disjoint (au.deep_disjoint (heights_lt).1 (heights_lt).2)
  have hcount : ∀ c : D.Cusp, (D.topCount c : ℝ)
      = ∑ v, (if D.topCusp v = some c then (1 : ℝ) else 0) := by
    intro c
    rw [← (au.top_count c).2, Finset.card_filter]
    push_cast
    rfl
  have hfib : ∑ c, (D.topCount c : ℝ) * (π * (Real.sinh (2 * lenL) - 2 * lenL) - coreE)
      = ∑ v, (if (D.topCusp v).isSome then (π * (Real.sinh (2 * lenL) - 2 * lenL) - coreE) else 0) := by
    simp_rw [hcount, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    cases h : D.topCusp v with
    | none => simp [h]
    | some c0 => simp [h]
  have hlow : ∀ v, (if (D.topCusp v).isSome then (π * (Real.sinh (2 * lenL) - 2 * lenL) - coreE) else 0)
      ≤ D.coreVol v - coreE := by
    intro v
    by_cases hv : (D.topCusp v).isSome
    · rw [if_pos hv, top_core_eq D lit au hv]
    · rw [if_neg hv]
      linarith [core_ge_E D lit au v]
  have hsum_low := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset D.NetPt)) => hlow v)
  have hsplit : ∑ v, (D.coreVol v - coreE) = ∑ v, D.coreVol v - Fintype.card D.NetPt * coreE := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.sum_add_distrib]
  linarith [hfib, hsum_low, hsplit, hdis]

/-- 原稿第 784 至 789 行：「结算钻孔总代价（每次 $<7/25$）……三种情形均保留至少 $1/5$ 的原始体积」：$mE<V_K-1/5$。 -/
theorem payment_lt : Fintype.card D.NetPt * coreE < D.volK - 1 / 5 := by
  have hcusp : (Fintype.card D.Cusp : ℝ) = (D.drillCount : ℝ) + 1 := by
    rw [au.card_cusp, au.cusps_succ D.drillCount le_rfl]
    push_cast
    ring
  have : Nonempty D.Cusp :=
    Fintype.card_pos_iff.mp (by rw [au.card_cusp, au.cusps_succ D.drillCount le_rfl]; omega)
  set idle : ℝ := ∑ c, (D.deepVol c + D.topCount c * (π * (Real.sinh (2 * lenL) - 2 * lenL) - coreE))
    with hidle
  have hbud : (Fintype.card D.NetPt : ℝ) * coreE + idle ≤ D.vol D.drillCount := volume_budget D lit au
  have hkey : 1 / 5 < idle - (D.vol D.drillCount - D.volK) := by
    obtain ⟨s1, s2, s3⟩ := settlement (j := D.drillCount) (idle := idle)
      (cost := D.vol D.drillCount - D.volK)
    have hcost := (vol_drill_le D lit au).2
    rcases Nat.lt_or_ge D.drillCount 2 with hj | hj
    · have hfa : ∀ c : D.Cusp,
          (6 / 25 : ℝ) < D.deepVol c + D.topCount c * (π * (Real.sinh (2 * lenL) - 2 * lenL) - coreE) :=
        fun c => (idle_per_cusp D lit au c).1 (by rw [au.cusps_succ D.drillCount le_rfl]; omega)
      have hid : ((Fintype.card D.Cusp : ℕ) : ℝ) * (6 / 25) < idle :=
        s4c_card_mul_lt_sum (fun c : D.Cusp =>
          D.deepVol c + D.topCount c * (π * (Real.sinh (2 * lenL) - 2 * lenL) - coreE)) (6 / 25) hfa
      rw [hcusp] at hid
      rcases (show D.drillCount = 0 ∨ D.drillCount = 1 by omega) with h0 | h1
      · have hc0 : (D.drillCount : ℝ) = 0 := by rw [h0]; simp
        have hv0 : D.vol D.drillCount - D.volK = 0 := by simp [h0, KnotData.volK]
        have h6 : (6 / 25 : ℝ) < idle := by linarith
        have := s1 h0 h6
        linarith
      · have hc1 : (D.drillCount : ℝ) = 1 := by rw [h1]; simp
        have hcst : D.vol D.drillCount - D.volK < 7 / 25 := by
          have := hcost (by omega)
          linarith
        have h12 : ((2 : ℕ) : ℝ) * (6 / 25) < idle := by
          push_cast
          linarith
        exact s2 h1 h12 hcst
    · have hfa : ∀ c : D.Cusp,
          (7 / 25 : ℝ) < D.deepVol c + D.topCount c * (π * (Real.sinh (2 * lenL) - 2 * lenL) - coreE) :=
        fun c => (idle_per_cusp D lit au c).2 (by rw [au.cusps_succ D.drillCount le_rfl]; omega)
      have hid : ((Fintype.card D.Cusp : ℕ) : ℝ) * (7 / 25) < idle :=
        s4c_card_mul_lt_sum (fun c : D.Cusp =>
          D.deepVol c + D.topCount c * (π * (Real.sinh (2 * lenL) - 2 * lenL) - coreE)) (7 / 25) hfa
      rw [hcusp] at hid
      have hcst : D.vol D.drillCount - D.volK < (D.drillCount : ℝ) * (7 / 25) := by
        have := hcost (by omega)
        linarith
      exact s3 hj hid hcst
  linarith [hbud, hkey]

/-- 命题 9.1（原稿第 666 至 670、789 行）：「又 $T$ 为整数，故 $T\le\lfloor D(V_K-1/5)\rfloor$」。 -/
theorem proposition_9_1 : (D.T : ℤ) ≤ ⌊103 / (2 * coreE) * (D.volK - 1 / 5)⌋ := by
  apply Int.le_floor.mpr
  have hE : 0 < coreE := coreE_bound.1
  have hD : 0 < 103 / (2 * coreE) := div_pos (by norm_num) (by linarith)
  have h1 := T_le_payment D lit au
  have h2 := payment_lt D lit au
  have h3 : 103 / (2 * coreE) * (Fintype.card D.NetPt * coreE)
      ≤ 103 / (2 * coreE) * (D.volK - 1 / 5) :=
    mul_le_mul_of_nonneg_left h2.le hD.le
  push_cast
  linarith

end LinearVolumeBound
