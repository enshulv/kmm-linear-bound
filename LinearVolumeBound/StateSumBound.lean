module

public import LinearVolumeBound.KnotPremises

/-!
# 式 (2.1)：状态和的上界（原稿第 97 至 101 行）

原稿第 97 至 101 行：「剖分固定后，边着色的总方案数至多为 $r^{\#\text{边}}$；边权中的量子整数 $\sin(mh)/\sin h$
在固定 $a$ 时至多按 $r$ 的多项式阶增长（分子模长不超过 $1$，且对充分大的 $r$ 有 $|\sin h|\asymp r^{-1}$）。
将每个公共三角面的权因子开方分配至两侧四面体，即得本文采用的对称 $6j$-符号规范 [6, 第 2 节]。逐项取模并代入假设，得
$|U_r(P;q)|\le C_{a,P}r^{d_{a,P}}e^{cT/h}$」。

`AuthorAssertions.stateSum_bound` 照这四步证出：

1. 着色数：`card_admissibleColorings_le`。
2. 边权：`abs_qInt_le`，$|[m]|\le1/|\sin h|$，$|\sin h|\ge\sin(\pi/r)\ge2/r$。
3. 面权开方分到两侧：`prod_faceWeight_eq`（每个面属于两个四面体面位）与 `symSixj_eq`（单个四面体的恒等式）。
   $6j$-符号 `D.sixj` 是不透明数据，它与四面体因子相等用的是作者断言 `racah_pow_two`（原稿第 169 行）。
4. 逐项取模代入 `SixjBoundAt`；剩下有限个较小的 $r$ 并入常数 $C$。

## 约定值

- `qBracket` 与 `qInt` 在 $\sin h=0$ 时都按除以 0 得 0，所以 `qBracket_qOf` 不需要前提。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Finset

/-- $e^{iz}-e^{-iz}=2i\sin z$。 -/
private theorem n3a_exp_sub_exp (z : ℂ) :
    Complex.exp (z * Complex.I) - Complex.exp (-(z * Complex.I)) = 2 * Complex.sin z * Complex.I := by
  rw [Complex.sin]
  have h : Complex.exp (-(z * Complex.I)) = Complex.exp (-z * Complex.I) := by ring_nf
  rw [h]
  linear_combination (Complex.exp (z * Complex.I) - Complex.exp (-z * Complex.I)) * Complex.I_mul_I

/-- $q=e^{ih}$ 时 $[n]=(q^n-q^{-n})/(q-q^{-1})=\sin(nh)/\sin h$。 -/
theorem qBracket_qOf (a r n : ℕ) : qBracket (qOf a r) n = ((qInt (stepH a r) n : ℝ) : ℂ) := by
  unfold qBracket qOf qInt
  rw [← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have e1 : (n : ℂ) * (Complex.I * (stepH a r : ℂ)) = (((n : ℝ) * stepH a r : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have e2 : (n : ℂ) * -(Complex.I * (stepH a r : ℂ)) = -((((n : ℝ) * stepH a r : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  have e3 : Complex.I * (stepH a r : ℂ) = (stepH a r : ℂ) * Complex.I := by ring
  rw [e1, e2, e3, n3a_exp_sub_exp, n3a_exp_sub_exp, ← Complex.ofReal_sin, ← Complex.ofReal_sin,
    mul_div_mul_right _ _ Complex.I_ne_zero, mul_div_mul_left _ _ two_ne_zero]
  push_cast
  rfl

/-- 状态和 $U_r$ 是实数：把 $[n]$ 换成实数 $\sin(nh)/\sin h$ 算出的状态和。 -/
theorem KnotData.U_eq_ofReal (D : KnotData) (a r : ℕ) :
    D.U a r = ((stateSumOf D.tetEdge D.faceEdge (qInt (stepH a r)) r : ℝ) : ℂ) := by
  have h := map_stateSumOf Complex.ofRealHom D.tetEdge D.faceEdge (qInt (stepH a r)) r
  rw [Complex.ofRealHom_eq_coe] at h
  rw [h]
  unfold KnotData.U
  congr 1
  funext n
  exact qBracket_qOf a r n

/-- 「边权中的量子整数 $\sin(mh)/\sin h$ 在固定 $a$ 时至多按 $r$ 的多项式阶增长（分子模长不超过 $1$，且对充分大的
$r$ 有 $|\sin h|\asymp r^{-1}$）」：$r\ge3$ 为与 $a$ 互素的奇数时 $|[m]|\le r$。 -/
theorem abs_qInt_le {a r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) (hcop : Nat.Coprime a r) (m : ℕ) :
    |qInt (stepH a r) m| ≤ r := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hsin := abs_sin_ge (m := 1) hr hr3 hcop le_rfl (by omega)
  rw [Nat.cast_one, one_mul] at hsin
  have hx0 : 0 ≤ π / r := div_nonneg Real.pi_pos.le hr0.le
  have hx2 : π / r ≤ π / 2 := by
    apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
    exact_mod_cast (show 2 ≤ r by omega)
  have hjordan := Real.mul_le_sin hx0 hx2
  have e : 2 / π * (π / r) = 2 / r := by field_simp
  rw [e] at hjordan
  have hlow : 2 / (r : ℝ) ≤ |Real.sin (stepH a r)| := hjordan.trans hsin
  have hpos : 0 < |Real.sin (stepH a r)| := lt_of_lt_of_le (by positivity) hlow
  unfold qInt
  rw [abs_div, div_le_iff₀ hpos]
  calc |Real.sin (m * stepH a r)| ≤ 1 := Real.abs_sin_le_one _
    _ = r * (2 / r) / 2 := by field_simp
    _ ≤ r * |Real.sin (stepH a r)| / 2 := by gcongr
    _ ≤ r * |Real.sin (stepH a r)| := by linarith [mul_nonneg hr0.le hpos.le]

/-- 零着色可容许（自然数减法截断时 $r<3$ 也成立）。 -/
theorem admissible_zero (r : ℕ) : Admissible r (fun _ => 0) := by
  refine ⟨fun _ => ⟨⟨0, rfl⟩, Nat.zero_le _⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Tri]
  · simp [Tri]
  · simp [Tri]
  · simp [Tri]
  · intro i
    fin_cases i <;> simp [faceSum]

/-- 「$a$ 为 $\ge4$ 的 2 的幂」与奇数 $r$ 互素。 -/
theorem IsPowTwoGe4.coprime {a r : ℕ} (ha : IsPowTwoGe4 a) (hr : Odd r) : Nat.Coprime a r := by
  obtain ⟨k, _, rfl⟩ := ha
  exact Nat.Coprime.pow_left k (Nat.coprime_two_left.2 hr)

/-- 式 (2.1) 对一个充分大的 $r$：着色数、边权、面权开方分到两侧、逐项代入假设，
$|U_r|\le r^{2\#E}B^T$，$B=C_ar^{b_a}e^{c/h}$。 -/
private theorem n3a_stateSum_le_big {D : KnotData} {c : ℝ} {a : ℕ} {Ca ba : ℝ} {r₀ : ℕ}
    (ha : IsPowTwoGe4 a) (h6j : SixjBoundAt D c a Ca ba r₀) {r₁ : ℕ}
    (hrac : ∀ r : ℕ, r₁ ≤ r → Odd r → ∀ col : Fin 6 → ℕ, Admissible r col →
      D.sixj a r col = |∑ k ∈ Icc (kMin col) (qMin col), racahTerm (stepH a r) col k|)
    {r : ℕ} (hr0 : r₀ ≤ r) (hr1 : r₁ ≤ r) (hr3 : 3 ≤ r) (hodd : Odd r) :
    0 ≤ Ca * (r : ℝ) ^ ba * Real.exp (c / stepH a r) ∧
      ‖D.U a r‖ ≤ (r : ℝ) ^ Fintype.card D.Edge * (r : ℝ) ^ Fintype.card D.Edge *
        (Ca * (r : ℝ) ^ ba * Real.exp (c / stepH a r)) ^ D.T := by
  set h := stepH a r with hh
  set B := Ca * (r : ℝ) ^ ba * Real.exp (c / h) with hB
  have ha1 : 1 ≤ a := by
    obtain ⟨k, hk, rfl⟩ := ha
    exact Nat.one_le_two_pow
  have hcop := ha.coprime hodd
  have hrR : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  -- 每个四面体因子就是 `D.sixj`
  have hsixj : ∀ col : Fin 6 → ℕ, Admissible r col →
      |tetWeight (qInt h) col| / ∏ i, √|faceWeight (qInt h) fun j => col (faceEdgeList i j)| = D.sixj a r col := by
    intro col hcol
    rw [symSixj_eq ha1 hodd hr3 hcop hcol, hrac r hr1 hodd col hcol]
  have hB0 : 0 ≤ B := by
    have h1 := h6j r hr0 hodd (fun _ => 0) (admissible_zero r)
    rw [hrac r hr1 hodd _ (admissible_zero r)] at h1
    exact (abs_nonneg _).trans h1
  refine ⟨hB0, ?_⟩
  -- 单个着色的项
  have hterm : ∀ col ∈ admissibleColorings D.tetEdge r,
      |(∏ e, edgeWeight (qInt h) (col e)) * (∏ t, tetWeight (qInt h) fun i => col (D.tetEdge t i)) /
          ∏ f, faceWeight (qInt h) fun j => col (D.faceEdge f j)| ≤
        (r : ℝ) ^ Fintype.card D.Edge * B ^ D.T := by
    intro col hcol
    obtain ⟨-, hadm⟩ := mem_admissibleColorings.mp hcol
    rw [abs_div, abs_mul, Finset.abs_prod, Finset.abs_prod, Finset.abs_prod,
      prod_faceWeight_eq D.tetEdge D.tetFace D.faceEdge D.tetFace_edges D.face_two, mul_div_assoc,
      ← Finset.prod_div_distrib]
    apply mul_le_mul
    · calc ∏ e, |edgeWeight (qInt h) (col e)| ≤ ∏ _e : D.Edge, (r : ℝ) := by
            apply Finset.prod_le_prod₀ (fun e _ => abs_nonneg _)
            intro e _
            unfold edgeWeight
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            exact abs_qInt_le hodd hr3 hcop _
        _ = (r : ℝ) ^ Fintype.card D.Edge := by rw [Finset.prod_const, Finset.card_univ]
    · calc ∏ t, |tetWeight (qInt h) (fun i => col (D.tetEdge t i))| /
            ∏ i, √|faceWeight (qInt h) fun j => col (D.tetEdge t (faceEdgeList i j))|
          = ∏ t, D.sixj a r (fun i => col (D.tetEdge t i)) :=
            Finset.prod_congr rfl fun t _ => hsixj _ (hadm t)
        _ ≤ ∏ _t : Fin D.T, B := by
            apply Finset.prod_le_prod₀
            · intro t _
              rw [hrac r hr1 hodd _ (hadm t)]
              exact abs_nonneg _
            · intro t _
              exact h6j r hr0 hodd _ (hadm t)
        _ = B ^ D.T := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · exact Finset.prod_nonneg fun t _ => div_nonneg (abs_nonneg _) (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _)
    · exact pow_nonneg hrR _
  rw [KnotData.U_eq_ofReal, Complex.norm_real, Real.norm_eq_abs]
  unfold stateSumOf
  calc _ ≤ ∑ col ∈ admissibleColorings D.tetEdge r,
        |(∏ e, edgeWeight (qInt h) (col e)) * (∏ t, tetWeight (qInt h) fun i => col (D.tetEdge t i)) /
          ∏ f, faceWeight (qInt h) fun j => col (D.faceEdge f j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _col ∈ admissibleColorings D.tetEdge r, (r : ℝ) ^ Fintype.card D.Edge * B ^ D.T :=
        Finset.sum_le_sum hterm
    _ = ((admissibleColorings D.tetEdge r).card : ℝ) * ((r : ℝ) ^ Fintype.card D.Edge * B ^ D.T) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (r : ℝ) ^ Fintype.card D.Edge * ((r : ℝ) ^ Fintype.card D.Edge * B ^ D.T) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast card_admissibleColorings_le D.tetEdge r
    _ = _ := by ring

/-- 式 (2.1)（原稿第 97 至 101 行）：若对称量子 $6j$-符号满足命题 2.1 的假设，则
$|U_r(P;q)|\le C_{a,P}r^{d_{a,P}}e^{cT/h}$。 -/
theorem AuthorAssertions.stateSum_bound {D : KnotData} (asr : AuthorAssertions D) :
    ∀ (c : ℝ) (a : ℕ) (Ca ba : ℝ) (r₀ : ℕ), 0 ≤ c → IsPowTwoGe4 a →
      SixjBoundAt D c a Ca ba r₀ →
        ∃ C d : ℝ, ∀ r : ℕ, r₀ ≤ r → Odd r → ‖D.U a r‖ ≤ C * (r : ℝ) ^ d * Real.exp (c * D.T / stepH a r) := by
  intro c a Ca ba r₀ hc ha h6j
  obtain ⟨r₁, hrac⟩ := asr.racah_pow_two a ha
  set R := max r₁ 3 with hR
  set nE := Fintype.card D.Edge with hnE
  set M := ∑ s ∈ Finset.range R, ‖D.U a s‖ with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun s _ => norm_nonneg _
  refine ⟨max (|Ca| ^ D.T) M, ((2 * nE : ℕ) : ℝ) + |ba| * D.T, fun r hr hodd => ?_⟩
  have hr1 : 1 ≤ r := hodd.pos
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hr0R : (0 : ℝ) < r := by linarith
  have hd0 : 0 ≤ ((2 * nE : ℕ) : ℝ) + |ba| * D.T := by positivity
  have hpow1 : 1 ≤ (r : ℝ) ^ (((2 * nE : ℕ) : ℝ) + |ba| * D.T) := Real.one_le_rpow hrR hd0
  have hh0 : 0 ≤ stepH a r := by unfold stepH; positivity
  have hexp1 : 1 ≤ Real.exp (c * D.T / stepH a r) := Real.one_le_exp (by positivity)
  by_cases hbig : R ≤ r
  · have hr1' : r₁ ≤ r := le_trans (le_max_left _ _) hbig
    have hr3 : 3 ≤ r := le_trans (le_max_right _ _) hbig
    obtain ⟨hB0, hU⟩ := n3a_stateSum_le_big ha h6j hrac hr hr1' hr3 hodd
    have hexp : Real.exp (c / stepH a r) ^ D.T = Real.exp (c * D.T / stepH a r) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hrpow : ((r : ℝ) ^ ba) ^ D.T ≤ (r : ℝ) ^ (|ba| * D.T) := by
      rw [← Real.rpow_mul_natCast hr0R.le]
      exact Real.rpow_le_rpow_of_exponent_le hrR (mul_le_mul_of_nonneg_right (le_abs_self ba) (by positivity))
    have hsplit : (r : ℝ) ^ (((2 * nE : ℕ) : ℝ) + |ba| * D.T) =
        (r : ℝ) ^ nE * (r : ℝ) ^ nE * (r : ℝ) ^ (|ba| * D.T) := by
      rw [Real.rpow_add hr0R, Real.rpow_natCast]
      ring
    have hCa : |Ca| ^ D.T ≤ max (|Ca| ^ D.T) M := le_max_left _ _
    calc ‖D.U a r‖ ≤ (r : ℝ) ^ nE * (r : ℝ) ^ nE * (Ca * (r : ℝ) ^ ba * Real.exp (c / stepH a r)) ^ D.T := hU
      _ ≤ (r : ℝ) ^ nE * (r : ℝ) ^ nE * (|Ca| ^ D.T * (r : ℝ) ^ (|ba| * D.T) * Real.exp (c * D.T / stepH a r)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [mul_pow, mul_pow, hexp]
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          calc Ca ^ D.T * ((r : ℝ) ^ ba) ^ D.T ≤ |Ca| ^ D.T * ((r : ℝ) ^ ba) ^ D.T := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                rw [← abs_pow]
                exact le_abs_self _
            _ ≤ |Ca| ^ D.T * (r : ℝ) ^ (|ba| * D.T) := mul_le_mul_of_nonneg_left hrpow (by positivity)
      _ = |Ca| ^ D.T * (r : ℝ) ^ (((2 * nE : ℕ) : ℝ) + |ba| * D.T) * Real.exp (c * D.T / stepH a r) := by
          rw [hsplit]
          ring
      _ ≤ max (|Ca| ^ D.T) M * (r : ℝ) ^ (((2 * nE : ℕ) : ℝ) + |ba| * D.T) * Real.exp (c * D.T / stepH a r) := by
          gcongr
  · -- 有限个较小的 $r$ 并入常数
    have hsmall : ‖D.U a r‖ ≤ M :=
      Finset.single_le_sum (f := fun s => ‖D.U a s‖) (fun s _ => norm_nonneg _)
        (Finset.mem_range.mpr (by omega))
    have hCM : M ≤ max (|Ca| ^ D.T) M := le_max_right _ _
    have hC0 : 0 ≤ max (|Ca| ^ D.T) M := le_trans hM0 hCM
    calc ‖D.U a r‖ ≤ max (|Ca| ^ D.T) M * 1 * 1 := by linarith
      _ ≤ max (|Ca| ^ D.T) M * (r : ℝ) ^ (((2 * nE : ℕ) : ℝ) + |ba| * D.T) * Real.exp (c * D.T / stepH a r) := by
          gcongr

end LinearVolumeBound
