module

public import LinearVolumeBound.KnotPremises
public import LinearVolumeBound.Lemma81Group
public import LinearVolumeBound.CuspGeometry
public import LinearVolumeBound.Step4
public import LinearVolumeBound.CoreVolume
public import LinearVolumeBound.CuspBridge
public import LinearVolumeBound.Collapse

/-!
# 引理 8.1 与命题 9.1 的拼接（原稿第 591 至 652 行、第 662 至 789 行）

命题 9.1：钻孔后的外部 $P$ 有拓扑理想剖分，四面体数 $T\le\lfloor\frac{103}{2E}(V_K-\frac15)\rfloor$。

本文件的每条定理由前提结构的字段（文献字段与标准事实在 `GeomLiterature`，构造在 `ConstructionFacts`，作者断言在
`AuthorAssertions`，定理前提在 `TheoremPremises`，作者写了论证、尚未转写的字段在 `GeomAuthor`）、
`HyperboloidModel.lean` 的模型计算与第 8、9 节已证的数值定理推出。陈述顺序照原稿：
引理 8.1（第 595 至 652 行），第 9 节第一步至第五步（第 674 至 789 行）。

作者写出了推导的几步（覆盖半径、透镜面积、球冠并的面积估计、四面体角的双计数）在这里写成定理（`planar_cover`、
`lens_overlap`、`cap_union`、`corner_count`），从标准事实 `GeomStandard` 照原稿的步骤推出。`drill_hyperbolic` 与
`matveev` 由文献字段与作者字段拼出。

没有被用到的字段：`link_components`、`reduced_basis` 的 $|\tau|\le W/2$ 在本文件的拼接里没有被用到，只起说明作用。
`adams` 被 `drill_count_bound` 与 `volume_budget`（取 $\mathrm{vol}\ge0$）用到；`drill_count_bound` 不在命题 9.1 的推导链上
（钻孔的终止性由数据预设，见下段）。

钻孔次数 $j$ 是数据 `drillCount`，所以原稿第 700 行「$j$ 必有限」在本模型里以数据的形式预设；
`drill_count_bound` 陈述的是原稿同一句给出的定量内容 $j\le V_K/(v_3-7/25)$。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Finset Matrix

variable (D : KnotData) (lit : GeomLiterature D) (au : GeomAuthor D) (con : ConstructionFacts D)
  (asr : AuthorAssertions D) (thm : TheoremPremises D)
include lit au con asr thm

/-! ### 辅助引理 -/

omit lit au con asr thm in
/-- $a=1/(2\sqrt3)>0$。 -/
private theorem s4c_latA_pos : 0 < latA := by
  rw [latA_eq]
  positivity

omit lit au con asr thm in
/-- 腰长只取两种值：$1$ 或 $2$ 个尖点时 $3a$，至少 $3$ 个尖点时 $16a/5$。 -/
private theorem s4c_waist_cases : D.waist = 3 * latA ∨ D.waist = 16 * latA / 5 := by
  unfold KnotData.waist waistOf
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

omit lit au con asr thm in
/-- 腰长不小于 $3a$。 -/
private theorem s4c_waist_ge : 3 * latA ≤ D.waist := by
  rcases s4c_waist_cases D with h | h <;> rw [h] <;> linarith [s4c_latA_pos]

omit lit au con asr thm in
/-- $L>0$。 -/
private theorem s4c_lenL_pos : 0 < lenL := by
  unfold lenL
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

omit lit au con asr thm in
/-- $s>0$。 -/
private theorem s4c_sepS_pos : 0 < sepS := by
  unfold sepS
  exact Real.log_pos (by norm_num)

omit lit au con asr thm in
/-- 半角恒等式 $(\cosh d-1)/2=\sinh^2(d/2)$：式 (8.1) 的 $S^2$ 因此写成 $\sinh^2$ 的形式。 -/
private theorem eight_one_half_angle (d : ℝ) : (Real.cosh d - 1) / 2 = Real.sinh (d / 2) ^ 2 := by
  have h := Real.cosh_two_mul (d / 2)
  have h2 : 2 * (d / 2) = d := by ring
  rw [h2] at h
  have h3 := Real.cosh_sq (d / 2)
  linarith

omit lit au con asr thm in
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

omit lit au con asr thm in
/-- 有限非空类型上，各项都大于 $a$ 时，项数乘 $a$ 小于和。 -/
private theorem s4c_card_mul_lt_sum {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (a : ℝ)
    (h : ∀ i, a < f i) : (Fintype.card ι : ℝ) * a < ∑ i, f i := by
  have := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := ι))
    (fun i (_ : i ∈ Finset.univ) => h i)
  simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using this

omit lit au con asr thm in
/-- 支撑向量给出的弦界：$\|x\|\le\|y\|\le p_0$，$w$ 满足 $\|w\|\le p_0$、$\langle w,\hat y\rangle=\|y\|$、
$\langle w,\hat x\rangle\le\|x\|$ 时，$\|x-y\|\le2p_0\sin(\vartheta/2)$，$\vartheta$ 为 $x,y$ 的夹角。 -/
private theorem s4c_chord_bound {x y w : EuclideanSpace ℝ (Fin 3)} {p0 : ℝ}
    (hx0 : 0 < ‖x‖) (hxy : ‖x‖ ≤ ‖y‖) (hy : ‖y‖ ≤ p0) (hw : ‖w‖ ≤ p0)
    (hwy : inner ℝ w (‖y‖⁻¹ • y) = ‖y‖) (hwx : inner ℝ w (‖x‖⁻¹ • x) ≤ ‖x‖) :
    ‖x - y‖ ≤ 2 * p0 * Real.sin (InnerProductGeometry.angle x y / 2) := by
  have hy0 : 0 < ‖y‖ := lt_of_lt_of_le hx0 hxy
  have he : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne']
  have hf : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0.ne']
  have hef : inner ℝ (‖x‖⁻¹ • x) (‖y‖⁻¹ • y) = Real.cos (InnerProductGeometry.angle x y) := by
    rw [real_inner_smul_left, real_inner_smul_right,
      ← InnerProductGeometry.cos_angle_mul_norm_mul_norm x y]
    field_simp
  have hb := b_ge_of_decomp he hf (InnerProductGeometry.angle_nonneg x y)
    (InnerProductGeometry.angle_le_pi x y) hef hw hwy hwx hy
  have h := norm_sub_le_of_decomp he hf (InnerProductGeometry.angle_nonneg x y)
    (InnerProductGeometry.angle_le_pi x y) hef hx0 hxy hy hb
  have ex : ‖x‖ • (‖x‖⁻¹ • x) = x := by rw [smul_smul, mul_inv_cancel₀ hx0.ne', one_smul]
  have ey : ‖y‖ • (‖y‖⁻¹ • y) = y := by rw [smul_smul, mul_inv_cancel₀ hy0.ne', one_smul]
  rwa [ex, ey] at h

omit lit au con asr thm in
/-- $0<\sin\beta<U<1$。 -/
private theorem n3g_cap_bounds : 0 < capSinBeta ∧ capSinBeta < capU ∧ capU < 1 := by
  have hs := s4c_sepS_pos
  have hL := s4c_lenL_pos
  have hpos2 : 0 < Real.sinh (2 * sepS) := Real.sinh_pos_iff.2 (by linarith)
  have hU0 : 0 < capU := div_pos (Real.sinh_pos_iff.2 (by linarith)) hpos2
  refine ⟨div_pos (Real.sinh_pos_iff.2 (by linarith)) hpos2, ?_, ?_⟩
  · unfold capSinBeta capU
    exact div_lt_div_of_pos_right (Real.sinh_lt_sinh.2 (by rw [lenL_eq_half_sepS]; linarith)) hpos2
  · have hU2 := cap_exact.1
    nlinarith

omit au con asr thm in
/-- 邻点距离对称：邻点距离是两个提升之间的距离。 -/
private theorem n3g_nbrDist_symm {v : D.NetPt} (h₁ h₂ : D.Nbr v) : D.nbrDist h₁ h₂ = D.nbrDist h₂ h₁ :=
  dist_comm _ _

omit lit au con asr thm in
open Classical in
/-- 一个角落在有限网点时，对网点求和的指示函数和为 $1$，否则为 $0$。 -/
private theorem n3g_sum_inl (x : D.NetPt ⊕ D.Cusp) :
    ∑ v : D.NetPt, (if x = Sum.inl v then 1 else 0 : ℕ) = if x.isLeft then 1 else 0 := by
  cases x with
  | inl w => simp
  | inr c => simp

omit lit au con asr thm in
open Classical in
/-- 一个角落在理想顶点时，对尖点求和的指示函数和为 $1$，否则为 $0$。 -/
private theorem n3g_sum_inr (x : D.NetPt ⊕ D.Cusp) :
    ∑ c : D.Cusp, (if x = Sum.inr c then 1 else 0 : ℕ) = if x.isRight then 1 else 0 := by
  cases x with
  | inl w => simp
  | inr c => simp

omit lit au con asr thm in
open Classical in
/-- 顶层网点对尖点求和的指示函数和为 $1$，非顶层网点为 $0$。 -/
private theorem n3g_sum_some (o : Option D.Cusp) :
    ∑ c : D.Cusp, (if o = some c then 1 else 0 : ℕ) = if o.isSome then 1 else 0 := by
  cases o with
  | none => simp
  | some c => simp

/-! ### 引理 8.1（第 595 至 652 行），对每次钻孔的测地线 -/

/-- 原稿第 599 行：「故两个不交换元素在 $x$ 处的位移不能同时小于 $\log3$。改写回 $X,Y$，得
$\max\{d(Xx,Yx),d(X^{-1}x,Y^{-1}x)\}\ge\log3$」。 -/
theorem margulis_pair {i : ℕ} (hM : D.hypM i) (hi : i < D.drillCount) (pr : D.LiftPair i) {n : ℕ}
    (hn : 1 ≤ n) : Real.log 3 ≤ max (D.dispBwd pr n) (D.dispFwd pr n) := by
  have hcusp : 1 ≤ D.cusps i := by
    rw [lit.std.cusps_succ i hi.le]
    omega
  have hb1 : 1 ≤ D.b1 i := le_trans hcusp (b1_ge_cusps D lit.std i hi.le)
  have hinf : D.InfVol i (D.kerH i) := kernel_infinite_volume D lit.std hM hi.le hb1
  have hmar := lit.margulis_log_three i hi.le hM (D.kerH i) (Or.inl hinf)
  have h : Real.log 3 ≤ max (dist (D.kerA pr n • D.midPt pr) (D.midPt pr))
      (dist (D.kerB pr n • D.midPt pr) (D.midPt pr)) :=
    hmar ⟨D.kerA pr n, kerA_mem D con hi pr n⟩ ⟨D.kerB pr n, kerB_mem D con hi pr n⟩ (D.midPt pr)
      (lift_noncommuting D lit.std hM hi pr hn)
  rw [(displacement_rewrite D pr n).1, (displacement_rewrite D pr n).2] at h
  exact h

/-- 式 (8.1)：「$S^2=A^2+(C\sin p-B\cos p)^2\ge\sinh^2(\frac12\log3)=\frac13$」。 -/
theorem eight_one {i : ℕ} (hM : D.hypM i) (hi : i < D.drillCount) (pr : D.LiftPair i) {n : ℕ}
    (hn : 1 ≤ n) : 1 / 3 ≤ sSq n (D.len i) (D.pairTheta pr) (D.pairR pr) (D.pairP pr) := by
  have hm := margulis_pair D lit au con asr thm hM hi pr hn
  obtain ⟨-, -, -, -, -, hFw, hBw⟩ := lit.std.model_placement i hi hM pr n hn
  have hF := helix_halfTurn_sSq n (D.len i) (D.pairTheta pr) (D.pairR pr) (D.pairP pr)
  have hB := helixInv_halfTurn_sSq n (D.len i) (D.pairTheta pr) (D.pairR pr) (D.pairP pr)
  have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hhalf : 0 ≤ 1 / 2 * Real.log 3 := mul_nonneg (by norm_num) h3
  rcases le_max_iff.mp hm with h | h
  · have hsq : Real.sinh (1 / 2 * Real.log 3) ^ 2 ≤ Real.sinh (D.dispBwd pr n / 2) ^ 2 := by
      have hpos : 0 ≤ Real.sinh (1 / 2 * Real.log 3) := Real.sinh_nonneg_iff.mpr hhalf
      have hsin : Real.sinh (1 / 2 * Real.log 3) ≤ Real.sinh (D.dispBwd pr n / 2) :=
        Real.sinh_le_sinh.mpr (by linarith)
      nlinarith [mul_self_le_mul_self hpos hsin]
    have hd := eight_one_half_angle (D.dispBwd pr n)
    linarith [sinh_sq_half_log_three]
  · have hsq : Real.sinh (1 / 2 * Real.log 3) ^ 2 ≤ Real.sinh (D.dispFwd pr n / 2) ^ 2 := by
      have hpos : 0 ≤ Real.sinh (1 / 2 * Real.log 3) := Real.sinh_nonneg_iff.mpr hhalf
      have hsin : Real.sinh (1 / 2 * Real.log 3) ≤ Real.sinh (D.dispFwd pr n / 2) :=
        Real.sinh_le_sinh.mpr (by linarith)
      nlinarith [mul_self_le_mul_self hpos hsin]
    have hd := eight_one_half_angle (D.dispFwd pr n)
    linarith [sinh_sq_half_log_three]

/-- 原稿第 613 至 650 行：「先证 $r>r_0$……处处与 (8.1) 矛盾」。 -/
theorem pairR_gt_tubeR0 {i : ℕ} (hM : D.hypM i) (hi : i < D.drillCount) (pr : D.LiftPair i) :
    tubeR0 < D.pairR pr := by
  by_contra hcon
  push_neg at hcon
  have hℓ0 : 0 ≤ D.len i := (con.drilled_length i hi).1.le
  have hℓ1 : D.len i ≤ lenL := (con.drilled_length i hi).2.le
  obtain ⟨hr0, hθ0, hθ1, hp0, hp1, -, -⟩ := lit.std.model_placement i hi hM pr 1 le_rfl
  obtain ⟨n, hn, hlt⟩ := exists_sSq_lt (D.len i) (D.pairR pr) (D.pairTheta pr) (D.pairP pr)
    hℓ0 hℓ1 hr0 hcon hθ0 hθ1 hp0 hp1
  have hn1 : 1 ≤ n := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    omega
  have := eight_one D lit au con asr thm hM hi pr hn1
  linarith

/-- 原稿第 650 行：「因此最大嵌入管半径 $R\ge r_0$」。 -/
theorem tube_ge_tubeR0 {i : ℕ} (hM : D.hypM i) (hi : i < D.drillCount) : tubeR0 ≤ D.tube i := by
  exact lit.std.tube_ge_of_pairs i hi tubeR0 (fun pr => pairR_gt_tubeR0 D lit au con asr thm hM hi pr)

/-- 原稿第 680 行：钻去短的简单闭测地线后流形仍是双曲的。由 Gabai–Meyerhoff–Milley 的引理（`gmm_drill`）推出；
测地线简单由 `drilled_simple` 与 $R\ge r_0>0$（`tube_ge_tubeR0`）给出。 -/
theorem drill_hyperbolic : ∀ i < D.drillCount, D.hypM i → D.hypM (i + 1) := by
  intro i hi h
  have hr0 : 0 < tubeR0 := by
    unfold tubeR0
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  exact lit.gmm_drill i hi h (lit.std.drilled_simple i hi (lt_of_lt_of_le hr0 (tube_ge_tubeR0 D lit au con asr thm h hi)))

/-- 钻孔序列的每个 $M_i$（$i\le j$）都是双曲流形，由 $M_0$ 双曲与钻孔双曲性归纳得出。 -/
private theorem s4c_hypM_le : ∀ i : ℕ, i ≤ D.drillCount → D.hypM i := by
  intro i
  induction i with
  | zero => intro _; exact thm.knot_hyperbolic
  | succ k ih => intro hk; exact drill_hyperbolic D lit au con asr thm k (by omega) (ih (by omega))

/-- 引理 8.1（原稿第 593、652 行）：长度 $\ell\le L$ 的本原闭测地线的最大嵌入管半径严格大于 $\operatorname{artanh}(1/2)$。
这里对每次钻去的测地线陈述。 -/
theorem lemma_8_1 {i : ℕ} (hi : i < D.drillCount) : tubeR1 < D.tube i := by
  exact tube_radius_gt_r1 (tube_ge_tubeR0 D lit au con asr thm (s4c_hypM_le D lit au con asr thm i hi.le) hi)
    (con.drilled_length i hi).2.le
    (lit.tube_area i hi (s4c_hypM_le D lit au con asr thm i hi.le))

/-! ### 第一步：钻孔体积与终止性（第 674 至 700 行） -/

/-- 原稿第 674 行：「具有大于 $\operatorname{artanh}(1/2)\approx0.549>0.531$ 的嵌入管半径」。 -/
theorem tube_gt_0531 {i : ℕ} (hi : i < D.drillCount) : 531 / 1000 < D.tube i := by
  exact lt_trans artanh_half_gt (lemma_8_1 D lit au con asr thm hi)

omit lit au con asr thm in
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
  obtain ⟨g1, g2, g3⟩ := hkB_sixteen_twentyfifths_gt
  have h16 : hkB (16 / 25) ≤ hkB (Real.sqrt (Real.sqrt 5 - 2)) :=
    hanti.antitoneOn ⟨le_rfl, hlow1⟩ ⟨hlt.le, by norm_num⟩ hlt.le
  have hmem : 2 * π * ℓ ∈ Set.Icc (hkB 1) (hkB (Real.sqrt (Real.sqrt 5 - 2))) := by
    constructor
    · rw [hkB1]
      exact mul_nonneg (by positivity) h0
    · linarith
  obtain ⟨z₀, hz₀, hfz⟩ := intermediate_value_Icc' hlow1 hcont hmem
  exact ⟨z₀, hz₀.1, hz₀.2, hfz⟩

/-- 原稿第 697 行：「$\Delta V\le\ldots<\frac{7}{25}$」：每次钻孔的体积增量小于 $7/25$。 -/
theorem drill_increment_lt {i : ℕ} (hi : i < D.drillCount) : D.vol (i + 1) - D.vol i < 7 / 25 := by
  obtain ⟨hℓ0, hℓ1⟩ := con.drilled_length i hi
  obtain ⟨z₀, hz0, hz1, hB⟩ := inverse_branch_exists hℓ0.le hℓ1.le
  have hz16 : 16 / 25 < z₀ := lower_limit_gt hℓ1.le hz0 hz1 hB
  have hinc := au.drill_volume_increment i hi (tube_gt_0531 D lit au con asr thm hi) z₀ hz0 hz1 hB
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
    have h1 := drill_increment_lt D lit au con asr thm (show k < D.drillCount by omega)
    have h2 := ih (by omega)
    push_cast
    linarith

/-- 原稿第 700 行：「经 $j$ 次后……体积至多为 $V_K+7j/25$」；$j\ge1$ 时严格。 -/
theorem vol_drill_le :
    D.vol D.drillCount - D.volK ≤ 7 * D.drillCount / 25 ∧
      (1 ≤ D.drillCount → D.vol D.drillCount - D.volK < 7 * D.drillCount / 25) := by
  refine ⟨s4c_vol_le D lit au con asr thm D.drillCount le_rfl, fun h1 => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, D.drillCount = k + 1 := ⟨D.drillCount - 1, by omega⟩
  have h1' := drill_increment_lt D lit au con asr thm (show k < D.drillCount by omega)
  have h2 := s4c_vol_le D lit au con asr thm k (by omega)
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
    rw [lit.std.cusps_succ D.drillCount le_rfl]
    push_cast
    ring
  have had := lit.adams D.drillCount le_rfl (s4c_hypM_le D lit au con asr thm D.drillCount le_rfl)
  rw [hc] at had
  have hvol := (vol_drill_le D lit au con asr thm).1
  exact drill_count_le hv D.drillCount (by linarith)

/-! ### 第二步：尖点与紧部分离网（第 702 至 714 行） -/

/-- 原稿第 704 行：「当至少有 $3$ 个尖点时，$b_1(P)\ge3$」：由 $b_1(M)\ge k$（第 595 行，`b1_ge_cusps`）取 $M=P$ 推出。 -/
theorem b1_ge_three : 3 ≤ D.cusps D.drillCount → 3 ≤ D.b1 D.drillCount := by
  intro h
  exact le_trans h (b1_ge_cusps D lit.std D.drillCount le_rfl)

/-- 原稿第 704 行：「因 $We^{s/2}$ 在两种情形下分别为 $1$ 与 $16/15\le2/\sqrt3$」：所选腰长扩张 $s/2$ 后仍可同时嵌入。 -/
theorem top_embeds : D.cuspEmbeds (D.waist * Real.exp (sepS / 2)) := by
  obtain ⟨e1, e2, hle⟩ := width_exp_values
  rcases le_or_gt (D.cusps D.drillCount) 2 with h | h
  · have hW : D.waist = 3 * latA := by
      unfold KnotData.waist waistOf
      rw [if_pos h]
    rw [hW, e1]
    exact jorgensen_embedding D lit asr (s4c_hypM_le D lit au con asr thm D.drillCount le_rfl)
  · have hW : D.waist = 16 * latA / 5 := by
      unfold KnotData.waist waistOf
      rw [if_neg (by omega)]
    have h3 : 3 ≤ D.cusps D.drillCount := by omega
    have hM : MargulisSub D (⊤ : Subgroup (D.Γ D.drillCount)) (Real.log 3) :=
      lit.margulis_log_three D.drillCount le_rfl (s4c_hypM_le D lit au con asr thm D.drillCount le_rfl) ⊤
        (Or.inr ⟨rfl, b1_ge_three D lit au con asr thm h3⟩)
    rw [hW, e2]
    exact lit.std.embeds_mono (2 / Real.sqrt 3) (16 / 15)
      (margulis_embedding D asr (s4c_hypM_le D lit au con asr thm D.drillCount le_rfl) hM) (by norm_num) hle

/-- 原稿第 704 行：「所选截面（称顶层）界定的极限球内部不交，且普适覆盖中不同顶层极限球间距至少为 $s$」。 -/
theorem top_sep_holds : D.TopSep :=
  D.top_separated lit.std con (s4c_hypM_le D lit au con asr thm D.drillCount le_rfl) (top_embeds D lit au con asr thm)

/-- 原稿第 706 行：「$n=\lfloor H/a\rfloor\ge2$……每个尖点商截面含 $3n\ge6$ 个网点」。 -/
theorem top_count_ge_six (c : D.Cusp) : 6 ≤ D.topCount c := by
  obtain ⟨hcnt, -⟩ := con.top_count c
  obtain ⟨h2n, -, -⟩ := row_count_and_spacing s4c_latA_pos (s4c_waist_ge D) (lit.std.reduced_basis c).2
  have hW : 0 < D.waist := by linarith [s4c_waist_ge D, s4c_latA_pos]
  have hH : 0 < D.latH c := by
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    exact lt_of_lt_of_le (div_pos (mul_pos hs3 hW) two_pos) (lit.std.reduced_basis c).2
  rw [hcnt, D.top_index c hW hH (by omega)]
  omega

/-- 原稿第 706 至 709 行：「构造超晶格基……调整整数 $i$……若选得 $u\in[p/4,p/2]$……沿短对角线剖分网格平行四边形，
得平面覆盖半径平方满足 $\le\frac{(h^2+u^2)(h^2+(p-u)^2)}{4h^2}$」，$p=W/3$、$n=\lfloor H/a\rfloor$、$h=H/n$。
晶格的覆盖半径不超过剖分三角形的外接圆半径（标准事实 `lattice_cover`）；三角形 $(0,(p,0),(u,h))$ 的外接圆半径平方
就是右端（`triCircumRadSq_basis`）。第二个基向量的横坐标取 $\pm u$ 两种情形：取 $-u$ 时改用基 $(p,0)$、$(p-u,h)$，
晶格不变，用的是另一条（同为短的）对角线。 -/
theorem planar_cover : ∀ c : D.Cusp,
    (∃ i : ℕ, i < (⌊D.latH c / latA⌋).toNat ∧ ∃ m : ℤ,
        D.waist / 3 / 4 ≤ |D.latTau c / ((⌊D.latH c / latA⌋).toNat : ℝ) +
            i * (D.waist / 3 / ((⌊D.latH c / latA⌋).toNat : ℝ)) - m * (D.waist / 3)| ∧
        |D.latTau c / ((⌊D.latH c / latA⌋).toNat : ℝ) +
            i * (D.waist / 3 / ((⌊D.latH c / latA⌋).toNat : ℝ)) - m * (D.waist / 3)| ≤ D.waist / 3 / 2) →
      ∃ u : ℝ, D.waist / 3 / 4 ≤ u ∧ u ≤ D.waist / 3 / 2 ∧
        D.planarCovSq c ≤ ((D.latH c / ⌊D.latH c / latA⌋) ^ 2 + u ^ 2) *
          ((D.latH c / ⌊D.latH c / latA⌋) ^ 2 + (D.waist / 3 - u) ^ 2) / (4 * (D.latH c / ⌊D.latH c / latA⌋) ^ 2) := by
  intro c hex
  have hex' : ∃ i, D.TopShiftOK c i := hex
  have hspec : D.TopShiftOK c (D.topShift c) := by
    unfold KnotData.topShift
    simp only [hex', ↓reduceDIte]
    exact Classical.choose_spec hex'
  obtain ⟨hi, m, hm1, hm2⟩ := hspec
  have hn0 : 0 < (⌊D.latH c / latA⌋).toNat := by omega
  have hNpos : (0 : ℝ) < ((⌊D.latH c / latA⌋).toNat : ℝ) := by exact_mod_cast hn0
  have hnN : ((⌊D.latH c / latA⌋ : ℤ) : ℝ) = ((⌊D.latH c / latA⌋).toNat : ℝ) := by
    have h0 : 0 ≤ ⌊D.latH c / latA⌋ := by omega
    exact_mod_cast (Int.toNat_of_nonneg h0).symm
  have hW : 0 < D.waist := by linarith [s4c_waist_ge D, s4c_latA_pos]
  have hp0 : 0 < D.waist / 3 := by linarith
  have hH : 0 < D.latH c := by
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    exact lt_of_lt_of_le (div_pos (mul_pos hs3 hW) two_pos) (lit.std.reduced_basis c).2
  set N : ℝ := ((⌊D.latH c / latA⌋).toNat : ℝ) with hN
  set p : ℝ := D.waist / 3 with hp
  set x : ℝ := D.latTau c / N + D.topShift c * (p / N) with hx
  set h : ℝ := D.latH c / N with hh
  have hh0 : 0 < h := div_pos hH hNpos
  have hbound : ∀ j : ℤ, D.planarCovSq c ≤ triCircumRadSq (p, 0) (x + j * p, h) := by
    intro j
    have hdet : (p, (0 : ℝ)).1 * (x + j * p, h).2 - (p, (0 : ℝ)).2 * (x + j * p, h).1 ≠ 0 := by
      simp only [zero_mul, sub_zero]
      positivity
    have hcov := (lit.std.lattice_cover (p, 0) (x + j * p, h) hdet).mono (latticeOf_shift p x h j)
    have hR0 : 0 ≤ triCircumRadSq (p, 0) (x + j * p, h) := by
      rw [triCircumRadSq_basis hp0.ne' hh0.ne']
      positivity
    exact covRadSq_le hR0 hcov
  rw [hnN]
  rcases le_or_gt 0 (x - m * p) with hy | hy
  · rw [abs_of_nonneg hy] at hm1 hm2
    refine ⟨x - m * p, hm1, hm2, ?_⟩
    have hb := hbound (-m)
    rw [triCircumRadSq_basis hp0.ne' hh0.ne'] at hb
    have e : x + ((-m : ℤ) : ℝ) * p = x - m * p := by push_cast; ring
    rw [e] at hb
    exact hb
  · rw [abs_of_neg hy] at hm1 hm2
    refine ⟨-(x - m * p), hm1, hm2, ?_⟩
    have hb := hbound (-m + 1)
    rw [triCircumRadSq_basis hp0.ne' hh0.ne'] at hb
    have e : (h ^ 2 + (x + ((-m + 1 : ℤ) : ℝ) * p) ^ 2) * (h ^ 2 + (p - (x + ((-m + 1 : ℤ) : ℝ) * p)) ^ 2) /
        (4 * h ^ 2) = (h ^ 2 + (-(x - m * p)) ^ 2) * (h ^ 2 + (p - -(x - m * p)) ^ 2) / (4 * h ^ 2) := by
      push_cast
      ring
    rw [e] at hb
    exact hb

/-- 原稿第 706 至 712 行：「必可在长 $p/2$ 的闭弧内选得……得平面覆盖半径平方满足……$<\frac34a^2$」。 -/
theorem planarCovSq_lt (c : D.Cusp) : D.planarCovSq c < 3 / 4 * latA ^ 2 := by
  have hW : 3 * latA ≤ D.waist := s4c_waist_ge D
  obtain ⟨h2n, hlo, hhi⟩ := row_count_and_spacing s4c_latA_pos hW (lit.std.reduced_basis c).2
  set n : ℤ := ⌊D.latH c / latA⌋ with hn_def
  have hm2 : 2 ≤ n.toNat := by omega
  have hpW : 0 < D.waist / 3 := by linarith [s4c_waist_ge D, s4c_latA_pos]
  obtain ⟨i, hi, m, hm1, hm2'⟩ :=
    exists_offset (p := D.waist / 3) (x₀ := D.latTau c / (n.toNat : ℝ)) hpW hm2
  obtain ⟨u, hu0, hu1, hcov⟩ := planar_cover D lit au con asr thm c ⟨i, hi, m, hm1, hm2'⟩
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
  exact lt_trans (planarCovSq_lt D lit au con asr thm c) (band_cover h0 h1)

/-- 原稿第 714 行：网点的 $s$-球覆盖有限体积部分的紧部与高度带；深部不在内（同 `KnotData.netCovers`）。 -/
theorem net_covers_holds : D.NetCovers :=
  D.net_covers con (band_covered D lit.std (fun c z h0 h1 => planarCovSq_lt_band D lit au con asr thm c h0 h1))

/-! ### 第三步：等变 Delaunay 剖分（第 716 至 718 行） -/

/-- 原稿第 716 行：紧胞与非紧胞都有半径不超过 $s$ 的空球。 -/
theorem delaunay_small_holds : D.DelaunaySmall :=
  D.delaunay_small lit.std con asr (s4c_hypM_le D lit au con asr thm D.drillCount le_rfl) (top_embeds D lit au con asr thm)
    (net_covers_holds D lit au con asr thm)
    (lit.deBlois (s4c_hypM_le D lit au con asr thm D.drillCount le_rfl) con.net_separated)
    (fun c => planarCovSq_lt_band D lit au con asr thm c (by unfold zMinus zPlus; norm_num) le_rfl)

/-- 原稿第 718 行：「$b_1(P)>0$」：由 `b1_ge_cusps` 与 `cusps_succ` 推出。 -/
theorem b1_pos : 0 < D.b1 D.drillCount := by
  have hc : 1 ≤ D.cusps D.drillCount := by
    rw [lit.std.cusps_succ D.drillCount le_rfl]
    omega
  have h := b1_ge_cusps D lit.std D.drillCount le_rfl
  omega

/-- 原稿第 718 行：混合剖分的每条有限边落在半径至多 $s$ 的空支撑球上。 -/
theorem support_balls_holds : D.SupportBalls := by
  exact D.support_balls con
    (lit.boyer_rolfsen_wiest (b1_pos D lit au con asr thm)
      (lit.std.irreducible_orientable (s4c_hypM_le D lit au con asr thm D.drillCount le_rfl)))
    (lit.deBlois (s4c_hypM_le D lit au con asr thm D.drillCount le_rfl) con.net_separated)
    (delaunay_small_holds D lit au con asr thm)

/-! ### 第四步：核心体积与邻点数上界（第 720 至 758 行） -/

/-- 原稿第 720 行：「因 $s<0.292$，由 [8, 定理 1.5(4)]，在 $v$ 处位移小于 $s$ 的覆盖变换彼此交换」。 -/
theorem short_commute_P : ShortCommuteP D sepS := by
  intro g h x hg hh
  by_contra hc
  have hM : 292 / 1000 ≤ max (dist (g • x) x) (dist (h • x) x) :=
    lit.margulis_0292 D.drillCount le_rfl (s4c_hypM_le D lit au con asr thm D.drillCount le_rfl)
      (by have := b1_pos D lit au con asr thm; omega)
      ⟨g, Subgroup.mem_top g⟩ ⟨h, Subgroup.mem_top h⟩ x hc
  have hs := sepS_lt_0292
  have : max (dist (g • x) x) (dist (h • x) x) < 292 / 1000 :=
    max_lt (lt_trans hg hs) (lt_trans hh hs)
  linarith

/-- 原稿第 720 行：「故此类非平凡元至多为本原元 $g$ 与 $g^{-1}$」。 -/
theorem short_cyclic_holds : D.ShortCyclic := by
  exact D.short_elements lit.std con (s4c_hypM_le D lit au con asr thm D.drillCount le_rfl) (top_embeds D lit au con asr thm)
    (short_commute_P D lit au con asr thm) con.final_systole (by linarith [s4c_waist_ge D, s4c_latA_pos])

/-- 原稿第 723 行：「对体积元 $\sinh^2x\,dx\,d\omega$ 积分得 $\operatorname{Vol}(D_v\cap B(v,L))\ge\pi[(1+\cosh(2L))\tanh(L/2)-L]=E$」。 -/
theorem core_ge_E (v : D.NetPt) : coreE ≤ D.coreVol v := by
  have h1 := D.core_ge_integral lit.std (s4c_hypM_le D lit au con asr thm D.drillCount le_rfl) con.net_separated con.final_systole
    (short_cyclic_holds D lit au con asr thm) v
  have h2 := core_volume_integral
  have h3 := coreE_eq_formula
  linarith

/-- 原稿第 726、776 行：顶层网点的核心体积是整球体积 $B(L)=\pi(\sinh(2L)-2L)$。 -/
theorem top_core_eq {v : D.NetPt} (hv : (D.topCusp v).isSome) :
    D.coreVol v = π * (Real.sinh (2 * lenL) - 2 * lenL) := by
  rw [D.top_core_full lit.std con (s4c_hypM_le D lit au con asr thm D.drillCount le_rfl) (top_embeds D lit au con asr thm)
    (by linarith [s4c_waist_ge D, s4c_latA_pos]) con.net_separated (top_sep_holds D lit au con asr thm) v hv,
    s4c_integral_sinh_sq]

/-- 原稿第 728 至 731 行：「故后一界恒成立，结合 Poincaré 距离公式有 $\sin\frac\vartheta2\ge\frac{\sinh(d(h_1,h_2)/2)}{\sinh(2s)}$」。 -/
theorem nbr_sin_half_angle_ge {v : D.NetPt} {h₁ h₂ : D.Nbr v} (hne : h₁ ≠ h₂) :
    Real.sinh (D.nbrDist h₁ h₂ / 2) / Real.sinh (2 * sepS) ≤ Real.sin (D.nbrAngle h₁ h₂ / 2) := by
  have hsb := support_balls_holds D lit au con asr thm
  have hnorm := D.nbr_norm lit.std con (s4c_hypM_le D lit au con asr thm D.drillCount le_rfl) hsb
  have hs0 : 0 < sepS := s4c_sepS_pos
  have hsinh : 0 < Real.sinh (2 * sepS) := Real.sinh_pos_iff.mpr (by linarith)
  have hbound : ∀ g k : D.Nbr v, g ≠ k → ‖D.nbrPos g‖ ≤ ‖D.nbrPos k‖ →
      ‖D.nbrPos g - D.nbrPos k‖ / Real.sqrt ((1 - ‖D.nbrPos g‖ ^ 2) * (1 - ‖D.nbrPos k‖ ^ 2))
        ≤ Real.sinh (2 * sepS) * Real.sin (InnerProductGeometry.angle (D.nbrPos g) (D.nbrPos k) / 2) := by
    intro g k hgk hle
    obtain ⟨w, hw, hwk, hwg⟩ := D.support_diameter lit.std con (s4c_hypM_le D lit au con asr thm D.drillCount le_rfl) hsb v g k hgk hle
    have hdel := s4c_chord_bound (hnorm v g).1 hle (hnorm v k).2 hw hwk hwg
    exact poincare_bound hs0 (hnorm v g).1.le (hnorm v g).2 (hnorm v k).1.le (hnorm v k).2
      (norm_nonneg _) hdel
  have hmain : Real.sinh (D.nbrDist h₁ h₂ / 2)
      ≤ Real.sinh (2 * sepS) * Real.sin (D.nbrAngle h₁ h₂ / 2) := by
    rw [D.poincare_distance lit.std con (s4c_hypM_le D lit au con asr thm D.drillCount le_rfl) v h₁ h₂]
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
    (nbr_sin_half_angle_ge D lit au con asr thm hne)

/-- 原稿第 734 行：「对于间距小于 $s$ 的例外点对……其方向角距仍至少为 $2\beta$」。 -/
theorem nbr_caps_exceptional {v : D.NetPt} {h₁ h₂ : D.Nbr v} (hne : h₁ ≠ h₂) :
    2 * Real.arcsin capSinBeta ≤ D.nbrAngle h₁ h₂ := by
  exact caps_exceptional (D.nbr_dist_ge lit.std con (s4c_hypM_le D lit au con asr thm D.drillCount le_rfl) con.net_separated con.final_systole
      (short_cyclic_holds D lit au con asr thm) v h₁ h₂ hne)
    (InnerProductGeometry.angle_nonneg (D.nbrPos h₁) (D.nbrPos h₂))
    (InnerProductGeometry.angle_le_pi (D.nbrPos h₁) (D.nbrPos h₂))
    (nbr_sin_half_angle_ge D lit au con asr thm hne)

/-- 原稿第 742 行：「故每条链至多 $8$ 个点」。 -/
theorem chainSize_le_eight (v : D.NetPt) (i : Fin (D.chainCount v)) : D.chainSize v i ≤ 8 := by
  have h := D.chain_length lit.std con (s4c_hypM_le D lit au con asr thm D.drillCount le_rfl) (support_balls_holds D lit au con asr thm) con.net_separated
    con.final_systole (short_cyclic_holds D lit au con asr thm) v i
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
  obtain ⟨h1, h2, h3⟩ := D.chain_structure lit.std con (s4c_hypM_le D lit au con asr thm D.drillCount le_rfl) con.net_separated con.final_systole
    (short_cyclic_holds D lit au con asr thm) v
  have hc : ∀ i, 1 ≤ D.chainSize v i ∧ D.chainSize v i ≤ 8 :=
    fun i => ⟨h3 i, chainSize_le_eight D lit au con asr thm v i⟩
  have hcast : (D.excEdgeCount v : ℝ) = ∑ i, ((D.chainSize v i : ℝ) - 1) := by
    rw [h1, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [Nat.cast_sub (h3 i), Nat.cast_one])
  have hsum : (∑ i, (D.chainSize v i : ℝ)) = D.kv v := by
    rw [← Nat.cast_sum, h2]
  have hb := chain_edges_le (D.chainSize v) hc
  rw [hcast]
  rw [hsum] at hb
  exact hb

/-- 原稿第 744 行：「两球冠在冠心距 $2\beta$ 处重叠面积最大，由球面等腰三角形与 Gauss–Bonnet 公式（两小圆弧张角各 $2\arccos t$，
两角外转角各 $2\arcsin v_0$，测地曲率积分各 $2c\arccos t$），得球面透镜面积 $O=2\pi-4\arcsin v_0-4c\arccos t$」。
三个量由直角三角形的边角关系与小圆的弧长、测地曲率推出（$c=\cos\alpha$、$v_0=\sin\beta/\sin\alpha$、$t=\tan\beta/\tan\alpha$），
再由 Gauss–Bonnet 公式拼成 $O$；重叠面积的单调性是作者断言 `AuthorAssertions.cap_overlap_antitone`，原稿只断言。 -/
theorem lens_overlap : ∀ ϑ : ℝ, 2 * Real.arcsin capSinBeta ≤ ϑ → ϑ ≤ π → D.capOverlap ϑ ≤ lensArea := by
  intro ϑ h1 h2
  obtain ⟨hb0, hbU, hU1⟩ := n3g_cap_bounds
  have hβ0 : 0 < Real.arcsin capSinBeta := Real.arcsin_pos.2 hb0
  have hβα : Real.arcsin capSinBeta < Real.arcsin capU := Real.arcsin_lt_arcsin (by linarith) hbU hU1.le
  have hsinα : Real.sin (Real.arcsin capU) = capU := Real.sin_arcsin (by linarith) hU1.le
  have hsinβ : Real.sin (Real.arcsin capSinBeta) = capSinBeta := Real.sin_arcsin (by linarith) (by linarith)
  have h0 : 0 < 2 * Real.arcsin capSinBeta := by linarith
  have h2α : 2 * Real.arcsin capSinBeta < 2 * Real.arcsin capU := by linarith
  have std := lit.std
  have hmono := asr.cap_overlap_antitone (2 * Real.arcsin capSinBeta) ϑ h0.le h1 h2
  have hGB := std.gauss_bonnet_lens _ h0 h2α
  obtain ⟨hext, harc⟩ := au.lens_isosceles _ h0 h2α
  have hlen := std.small_circle_length _ h0 h2α
  have hcurv := std.small_circle_curvature _ h0 h2α
  obtain ⟨-, hc1, hcs⟩ := std.right_triangle_sin _ h0 h2α
  obtain ⟨hd0, hd1, hdc⟩ := std.right_triangle_cos _ h0 h2α
  have hhalf : 2 * Real.arcsin capSinBeta / 2 = Real.arcsin capSinBeta := by ring
  rw [hhalf, hsinβ, hsinα] at hcs
  rw [hhalf] at hdc
  -- 两角外转角各 $2\arcsin v_0$
  have hcorner : D.lensHalfCorner (2 * Real.arcsin capSinBeta) = Real.arcsin capV0 := by
    have hc0 : -(π / 2) ≤ D.lensHalfCorner (2 * Real.arcsin capSinBeta) := by
      linarith [std.right_triangle_sin _ h0 h2α |>.1, Real.pi_pos]
    unfold capV0
    rw [← hcs, Real.arcsin_sin hc0 hc1]
  -- 两小圆弧张角各 $2\arccos t$
  have hcenter : D.lensHalfCenter (2 * Real.arcsin capSinBeta) = Real.arccos capT := by
    unfold capT
    rw [← hdc, Real.arccos_cos hd0 (by linarith [Real.pi_pos])]
  -- 测地曲率积分各 $2c\arccos t$
  have hcurv' : D.lensArcCurv (2 * Real.arcsin capSinBeta) = capC * D.lensArc (2 * Real.arcsin capSinBeta) := by
    have hU0 : capU ≠ 0 := (hb0.trans hbU).ne'
    rw [hcurv, hlen, hsinα]
    unfold capC
    field_simp
  have hO : D.capOverlap (2 * Real.arcsin capSinBeta) = lensArea := by
    unfold lensArea
    rw [← hcorner, ← hcenter]
    linear_combination hGB - 2 * hcurv' - 2 * hext - 2 * capC * harc
  linarith

/-- 原稿第 734、744 行：「间距不小于 $s$ 的两邻点对应球冠内部不交」「球冠并面积不超过 $4\pi$」：
$k_vA-(\text{例外边数})\cdot O\le4\pi$。以各邻点方向为冠心作角半径 $\alpha$ 的球冠：并的面积不超过球面面积 $4\pi$
（标准事实），又不小于各球冠面积之和减两两交集面积之和（容斥下界 `bonferroni_two`）；交集面积在非例外点对为 $0$、
在例外点对不超过 $O$（标准事实与 `capOverlap` 的含义）。 -/
theorem cap_union : ∀ v : D.NetPt,
    (∀ h₁ h₂ : D.Nbr v, h₁ ≠ h₂ → sepS ≤ D.nbrDist h₁ h₂ → 2 * Real.arcsin capU ≤ D.nbrAngle h₁ h₂) →
    (∀ h₁ h₂ : D.Nbr v, h₁ ≠ h₂ → D.nbrDist h₁ h₂ < sepS → D.capOverlap (D.nbrAngle h₁ h₂) ≤ lensArea) →
      (D.kv v : ℝ) * capArea - D.excEdgeCount v * lensArea ≤ 4 * π := by
  intro v H1 H2
  classical
  have std := lit.std
  obtain ⟨hb0, hbU, hU1⟩ := n3g_cap_bounds
  have hα0 : 0 ≤ Real.arcsin capU := Real.arcsin_nonneg.2 (by linarith)
  have hαπ : Real.arcsin capU ≤ π := (Real.arcsin_le_pi_div_two _).trans (by linarith [Real.pi_pos])
  have hne : ∀ h : D.Nbr v, D.nbrPos h ≠ 0 := fun h =>
    norm_pos_iff.1 ((D.nbr_norm lit.std con (s4c_hypM_le D lit au con asr thm D.drillCount le_rfl) (support_balls_holds D lit au con asr thm)) v h).1
  let A : D.Nbr v → Set (EuclideanSpace ℝ (Fin 3)) := fun h => sphCap (D.nbrPos h) (Real.arcsin capU)
  have hbon := bonferroni_two sphereArea A (fun h => measurableSet_sphCap _ _) Finset.univ
  have hunion : sphereArea.real (⋃ h ∈ Finset.univ, A h) ≤ 4 * π := by
    calc sphereArea.real (⋃ h ∈ Finset.univ, A h) ≤ sphereArea.real Set.univ :=
          MeasureTheory.measureReal_mono (Set.subset_univ _)
      _ = 4 * π := by
          rw [MeasureTheory.measureReal_def, std.sphere_area, ENNReal.toReal_ofReal (by positivity)]
  have hcap : ∀ h, sphereArea.real (A h) = capArea := by
    intro h
    have hc : 0 ≤ 2 * π * (1 - Real.cos (Real.arcsin capU)) :=
      mul_nonneg (by positivity) (by linarith [Real.cos_le_one (Real.arcsin capU)])
    rw [MeasureTheory.measureReal_def, std.sphere_cap.cap_area _ (hne h) _ hα0 hαπ, ENNReal.toReal_ofReal hc]
    rfl
  have hlens0 : 0 ≤ lensArea := by
    have := (capArea_lensArea_bounds).2.2.1
    linarith
  have hpair : ∀ h₁ h₂ : D.Nbr v, h₁ ≠ h₂ →
      sphereArea.real (A h₁ ∩ A h₂) ≤ if D.nbrDist h₁ h₂ < sepS then lensArea else 0 := by
    intro h₁ h₂ hne12
    split_ifs with hd
    · rw [MeasureTheory.measureReal_def, std.cap_inter_eq _ _ (hne h₁) (hne h₂), ENNReal.toReal_ofReal']
      exact max_le (H2 h₁ h₂ hne12 hd) hlens0
    · rw [MeasureTheory.measureReal_def, std.cap_inter_null _ _ (hne h₁) (hne h₂) _ hα0 (H1 h₁ h₂ hne12 (not_lt.1 hd)),
        ENNReal.toReal_zero]
  set S := Finset.univ.filter fun e : D.Nbr v × D.Nbr v => e.1 ≠ e.2 ∧ D.nbrDist e.1 e.2 < sepS with hS
  have hinner : ∀ i : D.Nbr v, ∑ j ∈ Finset.univ.erase i, (if D.nbrDist i j < sepS then lensArea else 0) =
      ∑ j, (if i ≠ j ∧ D.nbrDist i j < sepS then lensArea else 0) := by
    intro i
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [ne_eq, not_true_eq_false, false_and, ite_false, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp [hij]
  have hsum : ∑ i, ∑ j ∈ Finset.univ.erase i, sphereArea.real (A i ∩ A j) ≤ S.card * lensArea := by
    calc ∑ i, ∑ j ∈ Finset.univ.erase i, sphereArea.real (A i ∩ A j)
        ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, (if D.nbrDist i j < sepS then lensArea else 0) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
            hpair i j (Finset.ne_of_mem_erase hj).symm
      _ = S.card * lensArea := by
          simp_rw [hinner]
          rw [hS, Finset.card_filter, Nat.cast_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
          apply Finset.sum_congr rfl
          intro e _
          split_ifs <;> simp
  have hsymm : ∀ i j : D.Nbr v, D.nbrDist i j < sepS → D.nbrDist j i < sepS := by
    intro i j h
    rwa [n3g_nbrDist_symm D lit]
  obtain ⟨k, hk⟩ := even_card_offDiag_symm (fun i j : D.Nbr v => D.nbrDist i j < sepS) hsymm
  have hexc : D.excEdgeCount v = S.card / 2 := by
    unfold KnotData.excEdgeCount excEdgeCountOf
    rw [hS]
  have hexcR : (D.excEdgeCount v : ℝ) = S.card / 2 := by
    rw [hexc]
    have hSk : S.card = k + k := by rw [hS]; convert hk
    rw [hSk, show (k + k) / 2 = k by omega]
    push_cast
    ring
  have hkv : (D.kv v : ℝ) = Fintype.card (D.Nbr v) := by rfl
  have hsumA : ∑ i, sphereArea.real (A i) = Fintype.card (D.Nbr v) * capArea := by
    simp only [hcap, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hkv, hexcR]
  linarith [hbon, hsum, hunion, hsumA]

/-- 原稿第 744 行：「故 $k_v(A-7O/8)\le4\pi$」。 -/
theorem kv_cap_ineq (v : D.NetPt) : (D.kv v : ℝ) * (capArea - 7 * lensArea / 8) ≤ 4 * π := by
  have hcap := cap_union D lit au con asr thm v
    (fun h₁ h₂ hne hd => nbr_caps_disjoint D lit au con asr thm hne hd)
    (fun h₁ h₂ hne _ => lens_overlap D lit au con asr thm (D.nbrAngle h₁ h₂) (nbr_caps_exceptional D lit au con asr thm hne)
      (InnerProductGeometry.angle_le_pi (D.nbrPos h₁) (D.nbrPos h₂)))
  have hlens : 0 ≤ lensArea := by
    have := (capArea_lensArea_bounds).2.2.1
    linarith
  have he := excEdges_le D lit au con asr thm v
  have hmul := mul_le_mul_of_nonneg_right he hlens
  linarith

/-- 原稿第 758 行：「从而对所有有限网点一致有 $k_v\le107$」。 -/
theorem kv_le_107 (v : D.NetPt) : D.kv v ≤ 107 := by
  exact kv_le (kv_cap_ineq D lit au con asr thm v)

/-! ### 第五步：骨架坍缩与体积结算（第 760 至 789 行） -/

omit lit au con asr thm in
open Classical in
/-- 落在理想顶点的四面体角数：按尖点数（各尖点链环的三角形数之和）等于按四面体数（各四面体的理想角数之和）。 -/
private theorem n3g_ideal_corners_eq : ∑ c, D.cuspLinkTris c = ∑ t, D.idealCorners t := by
  unfold KnotData.cuspLinkTris KnotData.idealCorners
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  simp_rw [n3g_sum_inr]
  exact Fintype.sum_prod_type' (fun t i => if (D.cornerAt t i).isRight then 1 else 0)

omit lit au con asr thm in
open Classical in
/-- 四面体的全部角数 $4M$ 等于落在有限网点的角数加落在理想顶点的角数。 -/
private theorem n3g_all_corners : ∑ v, D.linkTris v + ∑ c, D.cuspLinkTris c = 4 * D.mixedTetra := by
  unfold KnotData.linkTris KnotData.cuspLinkTris KnotData.mixedTetra
  simp only [Finset.card_filter]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset D.Cusp))]
  simp_rw [n3g_sum_inl, n3g_sum_inr, ← Finset.sum_add_distrib]
  have h1 : ∀ x : D.Tet × Fin 4,
      ((if (D.cornerAt x.1 x.2).isLeft then 1 else 0) + (if (D.cornerAt x.1 x.2).isRight then 1 else 0) : ℕ) = 1 := by
    intro x
    cases D.cornerAt x.1 x.2 <;> simp
  simp_rw [h1]
  simp [Finset.card_univ, Fintype.card_prod, mul_comm]

omit lit au con asr thm in
open Classical in
/-- 顶层网点个数 $b$ 等于各尖点的顶层网点数之和。 -/
private theorem n3g_topNum_eq : D.topNum = ∑ c, (Finset.univ.filter fun v : D.NetPt => D.topCusp v = some c).card := by
  unfold KnotData.topNum topNumOf
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  simp_rw [n3g_sum_some]

omit lit asr thm in
/-- 每个四面体至多一个理想角（`one_ideal_corner`），所以各四面体的理想角数之和等于含理想顶点的四面体数。 -/
private theorem n3g_idealCorners_sum : ∑ t, D.idealCorners t = D.idealTetCount := by
  classical
  unfold KnotData.idealTetCount
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro t _
  have hle := con.one_ideal_corner t
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    have hpos : 0 < D.idealCorners t :=
      Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
    omega
  · push Not at h
    unfold KnotData.idealCorners
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    simp [h i]

/-- 原稿第 760 行：「每个含理想顶点的四面体底面为顶层环面三角形，环面三角剖分的三角形数恰为顶点数两倍，
故含理想顶点的四面体共 $2b$ 个」。含理想顶点的四面体数等于理想角数（`n3g_idealCorners_sum`），理想角数是各尖点链环
（环面）的三角形数之和（构造字段 `cusp_link_is_torus` 与标准事实 `torus_triangulation_faces`），链环的顶点是该尖点的顶层网点。 -/
theorem ideal_tetra_count : D.idealTetCount = 2 * D.topNum := by
  classical
  rw [← n3g_idealCorners_sum D au con, ← n3g_ideal_corners_eq D, n3g_topNum_eq D, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [lit.std.torus_triangulation_faces _ _ (con.cusp_link_is_torus c), con.cusp_link_vertices c]

/-- 原稿第 760 行：「按入射重数逐有限顶点计数四面体角（允许同一四面体的多个角投影至同一商顶点），
得 $4(M-2b)+3(2b)=2\sum_vk_v-4m+2b$」。按四面体数：$4M$ 个角减去 $2b$ 个理想角（`ideal_tetra_count`，每个含理想顶点的
四面体恰有一个理想角）；按有限顶点数：非顶层点贡献 $2k_v-4$、顶层点 $2(k_v+1)-4$（球面三角剖分的三角形数，
构造字段 `link_is_sphere` 与标准事实 `sphere_triangulation_faces`）。 -/
theorem corner_count : 4 * ((D.mixedTetra : ℝ) - 2 * D.topNum) + 3 * (2 * (D.topNum : ℝ)) =
    2 * ∑ v, (D.kv v : ℝ) - 4 * (Fintype.card D.NetPt : ℝ) + 2 * D.topNum := by
  classical
  -- 按四面体数：落在有限网点的角数 = $4M-2b$
  have hall := n3g_all_corners D
  have hideal : ∑ c, D.cuspLinkTris c = 2 * D.topNum := by
    rw [n3g_ideal_corners_eq D, n3g_idealCorners_sum D au con, ideal_tetra_count D lit au con asr thm]
  rw [hideal] at hall
  have hallR : (∑ v, (D.linkTris v : ℝ)) + 2 * D.topNum = 4 * D.mixedTetra := by
    exact_mod_cast hall
  -- 按有限顶点数：落在有限网点的角数 = $\sum_v(2k_v-4)+2b$
  have hlink : ∀ v, (D.linkTris v : ℝ) = 2 * D.kv v + 2 * (if (D.topCusp v).isSome then (1 : ℝ) else 0) - 4 := by
    intro v
    have h1 := lit.std.sphere_triangulation_faces _ _ (con.link_is_sphere v)
    rw [con.link_vertices v] at h1
    have h2 : ((D.linkTris v + 4 : ℕ) : ℝ) = ((2 * (D.kv v + if (D.topCusp v).isSome then 1 else 0) : ℕ) : ℝ) := by
      rw [h1]
    push_cast at h2
    linarith
  have htop : (D.topNum : ℝ) = ∑ v, (if (D.topCusp v).isSome then (1 : ℝ) else 0) := by
    unfold KnotData.topNum topNumOf
    rw [Finset.card_filter]
    push_cast
    rfl
  have hF : (∑ v, (D.linkTris v : ℝ)) = 2 * ∑ v, (D.kv v : ℝ) + 2 * D.topNum - 4 * Fintype.card D.NetPt := by
    simp_rw [hlink]
    rw [htop, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  linarith

/-- 原稿第 763 行：「即 $M=\frac12\sum_vk_v-m+b$」。 -/
theorem mixedTetra_eq :
    (D.mixedTetra : ℝ) = 1 / 2 * ∑ v, (D.kv v : ℝ) - Fintype.card D.NetPt + D.topNum := by
  exact tetra_count (corner_count D lit au con asr thm)

/-- 原稿第 771 行：「故真顶点数至多为 $M-2b-(m-b)=\sum_v(k_v/2-2)$」。 -/
theorem trueVerts_le_sum : (D.trueVerts : ℝ) ≤ ∑ v, ((D.kv v : ℝ) / 2 - 2) := by
  have hM := mixedTetra_eq D lit au con asr thm
  have hc := D.collapse_true_vertices lit.std asr con (s4c_hypM_le D lit au con asr thm D.drillCount le_rfl) (ideal_tetra_count D lit au con asr thm)
  have hsum : ∑ v, ((D.kv v : ℝ) / 2 - 2)
      = 1 / 2 * ∑ v, (D.kv v : ℝ) - 2 * (Fintype.card D.NetPt : ℝ) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hsum]
  linarith

/-- 原稿第 774 行：「由 Matveev 复杂度定理 [14, 定理 7.5；7, 命题 4.13 证明]，有尖点有限体积双曲流形的最小理想四面体数
等于几乎单骨架的最少真顶点数」：第 2 节的剖分取最少的（`triangulation_minimal`），最少四面体数等于复杂度
（`matveev_ideal`），复杂度等于 $c^{\rm alm}$（`martelli_alm`），$c^{\rm alm}$ 不超过坍缩所得 spine 的真顶点数。 -/
theorem matveev : D.hypM D.drillCount → D.isSpine → D.T ≤ D.trueVerts := by
  intro hh hs
  rw [con.triangulation_minimal, lit.matveev_ideal hh, ← lit.martelli_alm]
  exact con.spine_complexity hs

/-- 原稿第 774 行：「故存在拓扑理想剖分满足 $T\le\sum_v(k_v/2-2)$」。 -/
theorem T_le_sum : (D.T : ℝ) ≤ ∑ v, ((D.kv v : ℝ) / 2 - 2) := by
  have h1 : D.T ≤ D.trueVerts :=
    matveev D lit au con asr thm (s4c_hypM_le D lit au con asr thm D.drillCount le_rfl) au.collapse_is_spine
  have h2 : (D.T : ℝ) ≤ (D.trueVerts : ℝ) := by exact_mod_cast h1
  linarith [trueVerts_le_sum D lit au con asr thm]

/-- 原稿第 776 行：「令密度 $D=103/(2E)$。因 $k_v/2-2\le103/2$ 而每个网点核心体积至少为 $E$，按密度 $D$ 分配核心体积即可支付
全部 $T$ 片四面体」：$T\le\frac{103}{2E}\cdot mE$。 -/
theorem T_le_payment : (D.T : ℝ) ≤ 103 / (2 * coreE) * (Fintype.card D.NetPt * coreE) := by
  have hE : 0 < coreE := coreE_bound.1
  have h1 : ∑ v, ((D.kv v : ℝ) / 2 - 2) ≤ ∑ _v : D.NetPt, (103 / 2 : ℝ) :=
    Finset.sum_le_sum (fun v _ => kv_half_sub_le (kv_le_107 D lit au con asr thm v))
  have h2 : ∑ _v : D.NetPt, (103 / 2 : ℝ) = Fintype.card D.NetPt * (103 / 2) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h3 : 103 / (2 * coreE) * (Fintype.card D.NetPt * coreE) = Fintype.card D.NetPt * (103 / 2) := by
    field_simp
  linarith [T_le_sum D lit au con asr thm]

/-- 原稿第 782 行：「有 $1$ 或 $2$ 个尖点时（$W=3a$）有 $Q>11/50$；至少 $3$ 个尖点时（$W=16a/5$）有 $Q>13/50$」：深尖点体积的下界。 -/
theorem deep_vol_gt (c : D.Cusp) :
    (D.cusps D.drillCount ≤ 2 → 11 / 50 < D.deepVol c) ∧ (3 ≤ D.cusps D.drillCount → 13 / 50 < D.deepVol c) := by
  have hb := deep_cusp_vol D lit.std (s4c_hypM_le D lit au con asr thm D.drillCount le_rfl) c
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
  have h6 : (6 : ℝ) ≤ D.topCount c := by exact_mod_cast top_count_ge_six D lit au con asr thm c
  have hprod : 6 * (π * (Real.sinh (2 * lenL) - 2 * lenL) - coreE)
      ≤ D.topCount c * (π * (Real.sinh (2 * lenL) - 2 * lenL) - coreE) :=
    mul_le_mul_of_nonneg_right h6 hx0
  constructor
  · intro h
    have hQ := (deep_vol_gt D lit au con asr thm c).1 h
    have := (idle_volume hx).1 hQ
    linarith
  · intro h
    have hQ := (deep_vol_gt D lit au con asr thm c).2 h
    have := (idle_volume hx).2 hQ
    linarith

/-- 原稿第 782、784 行：核心体积按 $E$ 支付四面体，其余（顶层点余量与深尖点）是闲置体积；两者之和不超过 $P$ 的体积。 -/
theorem volume_budget :
    Fintype.card D.NetPt * coreE +
        ∑ c, (D.deepVol c + D.topCount c * (π * (Real.sinh (2 * lenL) - 2 * lenL) - coreE)) ≤
      D.vol D.drillCount := by
  classical
  have hvol : 0 ≤ D.vol D.drillCount := by
    have had := lit.adams D.drillCount le_rfl (s4c_hypM_le D lit au con asr thm D.drillCount le_rfl)
    have hv3 : 0 < v3 := by linarith [v3_bounds.1]
    exact le_trans (mul_nonneg (Nat.cast_nonneg _) hv3.le) had
  have hdis := D.volume_disjoint con
    (D.deep_disjoint lit.std con (s4c_hypM_le D lit au con asr thm D.drillCount le_rfl) (top_embeds D lit au con asr thm) (heights_lt).1 (heights_lt).2) hvol
  have hcount : ∀ c : D.Cusp, (D.topCount c : ℝ)
      = ∑ v, (if D.topCusp v = some c then (1 : ℝ) else 0) := by
    intro c
    rw [← (con.top_count c).2, Finset.card_filter]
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
    · rw [if_pos hv, top_core_eq D lit au con asr thm hv]
    · rw [if_neg hv]
      linarith [core_ge_E D lit au con asr thm v]
  have hsum_low := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset D.NetPt)) => hlow v)
  have hsplit : ∑ v, (D.coreVol v - coreE) = ∑ v, D.coreVol v - Fintype.card D.NetPt * coreE := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.sum_add_distrib]
  linarith [hfib, hsum_low, hsplit, hdis]

/-- 原稿第 784 至 789 行：「结算钻孔总代价（每次 $<7/25$）……三种情形均保留至少 $1/5$ 的原始体积」：$mE<V_K-1/5$。 -/
theorem payment_lt : Fintype.card D.NetPt * coreE < D.volK - 1 / 5 := by
  have hcusp : (Fintype.card D.Cusp : ℝ) = (D.drillCount : ℝ) + 1 := by
    rw [con.card_cusp, lit.std.cusps_succ D.drillCount le_rfl]
    push_cast
    ring
  have : Nonempty D.Cusp :=
    Fintype.card_pos_iff.mp (by rw [con.card_cusp, lit.std.cusps_succ D.drillCount le_rfl]; omega)
  set idle : ℝ := ∑ c, (D.deepVol c + D.topCount c * (π * (Real.sinh (2 * lenL) - 2 * lenL) - coreE))
    with hidle
  have hbud : (Fintype.card D.NetPt : ℝ) * coreE + idle ≤ D.vol D.drillCount := volume_budget D lit au con asr thm
  have hkey : 1 / 5 < idle - (D.vol D.drillCount - D.volK) := by
    obtain ⟨s1, s2, s3⟩ := settlement (j := D.drillCount) (idle := idle)
      (cost := D.vol D.drillCount - D.volK)
    have hcost := (vol_drill_le D lit au con asr thm).2
    rcases Nat.lt_or_ge D.drillCount 2 with hj | hj
    · have hfa : ∀ c : D.Cusp,
          (6 / 25 : ℝ) < D.deepVol c + D.topCount c * (π * (Real.sinh (2 * lenL) - 2 * lenL) - coreE) :=
        fun c => (idle_per_cusp D lit au con asr thm c).1 (by rw [lit.std.cusps_succ D.drillCount le_rfl]; omega)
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
        fun c => (idle_per_cusp D lit au con asr thm c).2 (by rw [lit.std.cusps_succ D.drillCount le_rfl]; omega)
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
  have h1 := T_le_payment D lit au con asr thm
  have h2 := payment_lt D lit au con asr thm
  have h3 : 103 / (2 * coreE) * (Fintype.card D.NetPt * coreE)
      ≤ 103 / (2 * coreE) * (D.volK - 1 / 5) :=
    mul_le_mul_of_nonneg_left h2.le hD.le
  push_cast
  linarith

end LinearVolumeBound
