module

public import LinearVolumeBound.UHSMetric

/-!
# Poincaré 球坐标（玩具模型用）

见证用的玩具模型，不是原稿内容。以网点 $o$ 为中心的 Cayley 变换把上半空间的点 $q$ 映到欧氏单位球内的点 $\mathrm{ballC}(o,q)$，使 $\|\mathrm{ballC}(o,q)\|=\tanh(d(o,q)/2)$；由此得到的距离公式 $\sinh(d(x,y)/2)=\|\mathrm{ballC}(o,x)-\mathrm{ballC}(o,y)\|/\sqrt{(1-\|\cdot\|^2)(1-\|\cdot\|^2)}$ 是 `ball_dist_gen`。
-/

@[expose] public section

namespace LinearVolumeBound

open Real

theorem cay_normsq (u₁ u₂ t : ℝ) (hD : 0 < u₁ ^ 2 + u₂ ^ 2 + (t + 1) ^ 2) :
    (2 * u₁ / (u₁ ^ 2 + u₂ ^ 2 + (t + 1) ^ 2)) ^ 2 + (2 * u₂ / (u₁ ^ 2 + u₂ ^ 2 + (t + 1) ^ 2)) ^ 2 +
      ((u₁ ^ 2 + u₂ ^ 2 + t ^ 2 - 1) / (u₁ ^ 2 + u₂ ^ 2 + (t + 1) ^ 2)) ^ 2 =
      (u₁ ^ 2 + u₂ ^ 2 + (t - 1) ^ 2) / (u₁ ^ 2 + u₂ ^ 2 + (t + 1) ^ 2) := by
  field_simp
  ring

theorem cay_distsq (u₁ u₂ t v₁ v₂ r : ℝ) (hD : 0 < u₁ ^ 2 + u₂ ^ 2 + (t + 1) ^ 2)
    (hE : 0 < v₁ ^ 2 + v₂ ^ 2 + (r + 1) ^ 2) :
    (2 * u₁ / (u₁ ^ 2 + u₂ ^ 2 + (t + 1) ^ 2) - 2 * v₁ / (v₁ ^ 2 + v₂ ^ 2 + (r + 1) ^ 2)) ^ 2 +
      (2 * u₂ / (u₁ ^ 2 + u₂ ^ 2 + (t + 1) ^ 2) - 2 * v₂ / (v₁ ^ 2 + v₂ ^ 2 + (r + 1) ^ 2)) ^ 2 +
      ((u₁ ^ 2 + u₂ ^ 2 + t ^ 2 - 1) / (u₁ ^ 2 + u₂ ^ 2 + (t + 1) ^ 2) -
        (v₁ ^ 2 + v₂ ^ 2 + r ^ 2 - 1) / (v₁ ^ 2 + v₂ ^ 2 + (r + 1) ^ 2)) ^ 2 =
      4 * ((u₁ - v₁) ^ 2 + (u₂ - v₂) ^ 2 + (t - r) ^ 2) /
        ((u₁ ^ 2 + u₂ ^ 2 + (t + 1) ^ 2) * (v₁ ^ 2 + v₂ ^ 2 + (r + 1) ^ 2)) := by
  field_simp
  ring

noncomputable def nU₁ (o q : (ℝ × ℝ) × ℝ) : ℝ := (q.1.1 - o.1.1) / o.2

noncomputable def nU₂ (o q : (ℝ × ℝ) × ℝ) : ℝ := (q.1.2 - o.1.2) / o.2

noncomputable def nT (o q : (ℝ × ℝ) × ℝ) : ℝ := q.2 / o.2

noncomputable def cayD (o q : (ℝ × ℝ) × ℝ) : ℝ := nU₁ o q ^ 2 + nU₂ o q ^ 2 + (nT o q + 1) ^ 2

noncomputable def ballC (o q : (ℝ × ℝ) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * nU₁ o q / cayD o q, 2 * nU₂ o q / cayD o q,
    (nU₁ o q ^ 2 + nU₂ o q ^ 2 + nT o q ^ 2 - 1) / cayD o q]

theorem euc3_norm_sq (x : EuclideanSpace ℝ (Fin 3)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

theorem ballC_0 (o q : (ℝ × ℝ) × ℝ) : ballC o q 0 = 2 * nU₁ o q / cayD o q := by simp [ballC]
theorem ballC_1 (o q : (ℝ × ℝ) × ℝ) : ballC o q 1 = 2 * nU₂ o q / cayD o q := by simp [ballC]
theorem ballC_2 (o q : (ℝ × ℝ) × ℝ) :
    ballC o q 2 = (nU₁ o q ^ 2 + nU₂ o q ^ 2 + nT o q ^ 2 - 1) / cayD o q := by simp [ballC]

theorem cayD_pos {o q : (ℝ × ℝ) × ℝ} (ho : 0 < o.2) (hq : 0 < q.2) : 0 < cayD o q := by
  have : 0 < nT o q := div_pos hq ho
  unfold cayD
  positivity

theorem ballC_normsq {o q : (ℝ × ℝ) × ℝ} (ho : 0 < o.2) (hq : 0 < q.2) :
    ‖ballC o q‖ ^ 2 = (nU₁ o q ^ 2 + nU₂ o q ^ 2 + (nT o q - 1) ^ 2) / cayD o q := by
  rw [euc3_norm_sq, ballC_0, ballC_1, ballC_2]
  exact cay_normsq _ _ _ (cayD_pos ho hq)

theorem one_sub_ballC_normsq {o q : (ℝ × ℝ) × ℝ} (ho : 0 < o.2) (hq : 0 < q.2) :
    1 - ‖ballC o q‖ ^ 2 = 4 * nT o q / cayD o q := by
  have hD := cayD_pos ho hq
  rw [ballC_normsq ho hq, eq_div_iff hD.ne', sub_mul, div_mul_cancel₀ _ hD.ne']
  unfold cayD
  ring

theorem ballC_normsq_lt_one {o q : (ℝ × ℝ) × ℝ} (ho : 0 < o.2) (hq : 0 < q.2) : ‖ballC o q‖ ^ 2 < 1 := by
  have h := one_sub_ballC_normsq ho hq
  have : 0 < 4 * nT o q / cayD o q := div_pos (by have := div_pos hq ho; unfold nT; linarith) (cayD_pos ho hq)
  linarith

theorem ballC_distsq {o q q' : (ℝ × ℝ) × ℝ} (ho : 0 < o.2) (hq : 0 < q.2) (hq' : 0 < q'.2) :
    ‖ballC o q - ballC o q'‖ ^ 2 =
      4 * ((nU₁ o q - nU₁ o q') ^ 2 + (nU₂ o q - nU₂ o q') ^ 2 + (nT o q - nT o q') ^ 2) /
        (cayD o q * cayD o q') := by
  rw [euc3_norm_sq]
  simp only [PiLp.sub_apply, ballC_0, ballC_1, ballC_2]
  exact cay_distsq _ _ _ _ _ _ (cayD_pos ho hq) (cayD_pos ho hq')

theorem uhsCosh_eq_ball {o q q' : (ℝ × ℝ) × ℝ} (ho : 0 < o.2) (hq : 0 < q.2) (hq' : 0 < q'.2) :
    uhsCosh q q' = 1 + 2 * ‖ballC o q - ballC o q'‖ ^ 2 /
      ((1 - ‖ballC o q‖ ^ 2) * (1 - ‖ballC o q'‖ ^ 2)) := by
  rw [ballC_distsq ho hq hq', one_sub_ballC_normsq ho hq, one_sub_ballC_normsq ho hq']
  have hD := (cayD_pos ho hq).ne'
  have hD' := (cayD_pos ho hq').ne'
  generalize cayD o q = D at hD ⊢
  generalize cayD o q' = D' at hD' ⊢
  unfold uhsCosh nU₁ nU₂ nT
  have ho' := ho.ne'
  have hq0 := hq.ne'
  have hq0' := hq'.ne'
  field_simp
  ring

theorem ball_dist_gen {o q q' : (ℝ × ℝ) × ℝ} (ho : 0 < o.2) (hq : 0 < q.2) (hq' : 0 < q'.2) :
    Real.sinh (uhsDist q q' / 2) =
      ‖ballC o q - ballC o q'‖ / Real.sqrt ((1 - ‖ballC o q‖ ^ 2) * (1 - ‖ballC o q'‖ ^ 2)) := by
  have hX := ballC_normsq_lt_one ho hq
  have hY := ballC_normsq_lt_one ho hq'
  have hP : 0 < (1 - ‖ballC o q‖ ^ 2) * (1 - ‖ballC o q'‖ ^ 2) := mul_pos (by linarith) (by linarith)
  have hL : 0 ≤ Real.sinh (uhsDist q q' / 2) :=
    Real.sinh_nonneg_iff.2 (by linarith [uhsDist_nonneg hq hq'])
  have hR : 0 ≤ ‖ballC o q - ballC o q'‖ / Real.sqrt ((1 - ‖ballC o q‖ ^ 2) * (1 - ‖ballC o q'‖ ^ 2)) := by
    positivity
  refine (pow_left_inj₀ hL hR two_ne_zero).1 ?_
  rw [sinh_half_sq, cosh_uhsDist hq hq', uhsCosh_eq_ball ho hq hq', div_pow, Real.sq_sqrt hP.le]
  ring

theorem ballC_self (o : (ℝ × ℝ) × ℝ) (ho : 0 < o.2) : ballC o o = 0 := by
  have h1 : nU₁ o o = 0 := by simp [nU₁]
  have h2 : nU₂ o o = 0 := by simp [nU₂]
  have h3 : nT o o = 1 := by simp [nT, ho.ne']
  ext i
  fin_cases i <;> simp [ballC, h1, h2, h3]

theorem cosh_dist_origin {o q : (ℝ × ℝ) × ℝ} (ho : 0 < o.2) (hq : 0 < q.2) :
    Real.cosh (uhsDist q o) = (1 + ‖ballC o q‖ ^ 2) / (1 - ‖ballC o q‖ ^ 2) := by
  have hX := ballC_normsq_lt_one ho hq
  rw [cosh_uhsDist hq ho, uhsCosh_eq_ball ho hq ho, ballC_self o ho, sub_zero, norm_zero]
  field_simp
  ring

theorem ball_norm_gen {o q : (ℝ × ℝ) × ℝ} (ho : 0 < o.2) (hq : 0 < q.2) :
    ‖ballC o q‖ = Real.tanh (uhsDist o q / 2) := by
  have hX := ballC_normsq_lt_one ho hq
  have hd := uhsDist_nonneg ho hq
  have hc := cosh_dist_origin ho hq
  rw [uhsDist_comm] at hc
  have hT : 0 ≤ Real.tanh (uhsDist o q / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.2 (by linarith)) (Real.cosh_pos _).le
  refine (pow_left_inj₀ (norm_nonneg _) hT two_ne_zero).1 ?_
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, sinh_half_sq, cosh_half_sq, hc]
  have h1 : (1 : ℝ) - ‖ballC o q‖ ^ 2 ≠ 0 := by linarith
  field_simp
  ring

theorem ball_cmp_aux (A B P : ℝ) (hA : A < 1) (hB : B < 1) (hA0 : 0 ≤ A) :
    (1 + 2 * (A - 2 * P + B) / ((1 - A) * (1 - B)) < 1 + 2 * A / (1 - A) ↔
      B < 2 / (1 + A) * P) := by
  have h1 : 0 < 1 - A := by linarith
  have h2 : 0 < 1 - B := by linarith
  have h3 : 0 < 1 + A := by linarith
  rw [add_lt_add_iff_left, div_lt_div_iff₀ (by positivity) h1,
    show 2 / (1 + A) * P = 2 * P / (1 + A) by ring, lt_div_iff₀ h3]
  constructor <;> intro h <;> nlinarith [mul_pos h1 h2, mul_pos h1 h1]

theorem ball_cmp_aux' (A B P : ℝ) (hA : A < 1) (hB : B < 1) (hA0 : 0 ≤ A) :
    (1 + 2 * A / (1 - A) < 1 + 2 * (A - 2 * P + B) / ((1 - A) * (1 - B)) ↔
      2 / (1 + A) * P < B) := by
  have h1 : 0 < 1 - A := by linarith
  have h2 : 0 < 1 - B := by linarith
  have h3 : 0 < 1 + A := by linarith
  rw [add_lt_add_iff_left, div_lt_div_iff₀ h1 (by positivity),
    show 2 / (1 + A) * P = 2 * P / (1 + A) by ring, div_lt_iff₀ h3]
  constructor <;> intro h <;> nlinarith [mul_pos h1 h2, mul_pos h1 h1]

theorem ball_sphere_gen {o c : (ℝ × ℝ) × ℝ} (ho : 0 < o.2) (hc : 0 < c.2) :
    ∃ w : EuclideanSpace ℝ (Fin 3), ‖w‖ = Real.tanh (uhsDist c o) ∧
      ∀ x : (ℝ × ℝ) × ℝ, 0 < x.2 →
        (uhsDist c x < uhsDist c o ↔ ‖ballC o x‖ ^ 2 < inner ℝ (ballC o x) w) ∧
        (uhsDist c x = uhsDist c o ↔ ‖ballC o x‖ ^ 2 = inner ℝ (ballC o x) w) := by
  have hC := ballC_normsq_lt_one ho hc
  have hA0 : 0 ≤ ‖ballC o c‖ ^ 2 := by positivity
  have h1 : (1 : ℝ) - ‖ballC o c‖ ^ 2 ≠ 0 := by linarith
  have h2 : (1 : ℝ) + ‖ballC o c‖ ^ 2 ≠ 0 := by positivity
  refine ⟨(2 / (1 + ‖ballC o c‖ ^ 2)) • ballC o c, ?_, ?_⟩
  · have hco := cosh_dist_origin ho hc
    have hd := uhsDist_nonneg hc ho
    have hsinh : Real.sinh (uhsDist c o) = 2 * ‖ballC o c‖ / (1 - ‖ballC o c‖ ^ 2) := by
      have hS : 0 ≤ Real.sinh (uhsDist c o) := Real.sinh_nonneg_iff.2 hd
      have hR : 0 ≤ 2 * ‖ballC o c‖ / (1 - ‖ballC o c‖ ^ 2) := div_nonneg (by positivity) (by linarith)
      refine (pow_left_inj₀ hS hR two_ne_zero).1 ?_
      have := Real.cosh_sq (uhsDist c o)
      rw [hco] at this
      rw [div_pow]
      field_simp at this ⊢
      nlinarith [this]
    rw [norm_smul, Real.tanh_eq_sinh_div_cosh, hsinh, hco, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 2 / (1 + ‖ballC o c‖ ^ 2))]
    field_simp
  · intro x hx
    have hX := ballC_normsq_lt_one ho hx
    have hcx := uhsCosh_eq_ball ho hc hx
    have hco := uhsCosh_eq_ball ho hc ho
    rw [ballC_self o ho, sub_zero, norm_zero, zero_pow two_ne_zero, sub_zero, mul_one] at hco
    rw [norm_sub_sq_real] at hcx
    have hd1 := uhsDist_nonneg hc hx
    have hd2 := uhsDist_nonneg hc ho
    have hlt : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a < b ↔ Real.cosh a < Real.cosh b) := by
      intro a b ha hb
      rw [Real.cosh_lt_cosh, abs_of_nonneg ha, abs_of_nonneg hb]
    have hin : inner ℝ (ballC o x) ((2 / (1 + ‖ballC o c‖ ^ 2)) • ballC o c) =
        2 / (1 + ‖ballC o c‖ ^ 2) * inner ℝ (ballC o c) (ballC o x) := by
      rw [inner_smul_right, real_inner_comm]
    have e1 : uhsDist c x < uhsDist c o ↔
        ‖ballC o x‖ ^ 2 < inner ℝ (ballC o x) ((2 / (1 + ‖ballC o c‖ ^ 2)) • ballC o c) := by
      rw [hlt _ _ hd1 hd2, cosh_uhsDist hc hx, cosh_uhsDist hc ho, hcx, hco, hin]
      exact ball_cmp_aux _ _ _ hC hX hA0
    have e2 : uhsDist c o < uhsDist c x ↔
        inner ℝ (ballC o x) ((2 / (1 + ‖ballC o c‖ ^ 2)) • ballC o c) < ‖ballC o x‖ ^ 2 := by
      rw [hlt _ _ hd2 hd1, cosh_uhsDist hc hx, cosh_uhsDist hc ho, hcx, hco, hin]
      exact ball_cmp_aux' _ _ _ hC hX hA0
    refine ⟨e1, ?_⟩
    constructor
    · intro h
      rcases lt_trichotomy (‖ballC o x‖ ^ 2) (inner ℝ (ballC o x) ((2 / (1 + ‖ballC o c‖ ^ 2)) • ballC o c))
        with h' | h' | h'
      · exact absurd (e1.2 h') (by rw [h]; exact lt_irrefl _)
      · exact h'
      · exact absurd (e2.2 h') (by rw [h]; exact lt_irrefl _)
    · intro h
      rcases lt_trichotomy (uhsDist c x) (uhsDist c o) with h' | h' | h'
      · exact absurd (e1.1 h') (by rw [h]; exact lt_irrefl _)
      · exact h'
      · exact absurd (e2.1 h') (by rw [h]; exact lt_irrefl _)

end LinearVolumeBound
