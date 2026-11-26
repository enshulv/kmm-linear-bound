module

public import LinearVolumeBound.Section2
public import LinearVolumeBound.Proposition91

/-!
# 短版主定理 $L(K)<34800\,V_K$（原稿第 75、805 行）

原稿第 75 行：「若仅需较短的证明，在读完第 2、3 节的单项估计后，直接结合第 4' 节的绝对值常数与命题 9.1，
即可得到 $L(K)<34800V_K$」；第 805 行：「若改用第 4' 节的绝对值常数 $c_{\mathrm{abs}}<29/5$，则直接得到 $L(K)<34800V_K$」。

拼接：Racah 公式用到 $a=2^k$ 的一步（作者断言 `racah_pow_two`，原稿第 169 行）把 $6j$-符号的模等同于上限 $\min_jQ_j$
的显式和，第 175 行的截断（`abs_sum_qMin_eq_sixjAbs`）把它换成 `sixjAbs`，`sixjAbs_le` 给出命题 2.1 的假设（$c=c_{\mathrm{abs}}$）；
命题 2.1 给出 $L(K)\le c_{\mathrm{abs}}T$；命题 9.1 给出 $T\le\lfloor\frac{103}{2E}(V_K-\frac15)\rfloor$；
再用 $c_{\mathrm{abs}}<29/5$（`cAbs_bounds`）与 $103/(2E)<6000$（`coreE_bound`）。

## $L(K)$ 的写法

$L(K)=\limsup_N\frac{2\pi}{N}\log\max\{1,|j_N(K)|\}$。不用 Lean 的 `limsup`（对无界序列取约定值），
把「$L(K)\le X$」写成 `LLe D X`：对任意 $\varepsilon>0$，最终 $\frac{2\pi}{N}\log\max(1,|j_N|)\le X+\varepsilon$。
「$L(K)<34800V_K$」写成：存在 $X<34800V_K$ 使 `LLe D X`。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Filter

/-- 「$L(K)\le X$」：对任意 $\varepsilon>0$，最终 $\frac{2\pi}{N}\log\max(1,|j_N(K)|)\le X+\varepsilon$。 -/
def LLe (D : KnotData) (X : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, 2 * π / N * Real.log (max 1 ‖D.jN N‖) ≤ X + ε

/-- 锚点（下方向）：$\log\max(1,\cdot)\ge0$，所以 $L(K)\le-1$ 对任何数据都不成立。上方向的锚点见
`PremisesToy.lean` 的 `toyData_LLe_zero`。 -/
theorem not_LLe_neg_one (D : KnotData) : ¬ LLe D (-1) := by
  intro h
  obtain ⟨N, hP, -⟩ := ((h (1 / 2) (by norm_num)).and (Filter.eventually_ge_atTop 1)).exists
  have hlog : 0 ≤ Real.log (max 1 ‖D.jN N‖) := Real.log_nonneg (le_max_left _ _)
  have hnn : 0 ≤ 2 * π / (N : ℝ) * Real.log (max 1 ‖D.jN N‖) :=
    mul_nonneg (by positivity) hlog
  linarith

/-- 由命题 2.1 形式的界推出增长率上界：$X\ge0$、$|j_N|\le AN^pe^{XN/(2\pi)}$ 对一切 $N\ge1$ 成立时 $L(K)\le X$。
$X<0$ 时结论不成立（左端恒 $\ge0$，见 `not_LLe_neg_one`），所以要 $X\ge0$。 -/
theorem lle_of_bound (D : KnotData) {X A p : ℝ} (hX : 0 ≤ X)
    (h : ∀ N : ℕ, 1 ≤ N → ‖D.jN N‖ ≤ A * (N : ℝ) ^ p * Real.exp (X * N / (2 * π))) : LLe D X := by
  intro ε hε
  -- 记 $C=\max(1,A)$，$M_N=\max(1,N^p)$：对 $N\ge1$，$\max(1,|j_N|)\le C\,M_N\,e^{XN/(2\pi)}$。
  -- 这里不需要 $A\ge0$：$A\le C$ 且 $N^p\ge0$ 时 $AN^p\le CM_N$ 在两种符号下都成立。
  have hC1 : (1 : ℝ) ≤ max 1 A := le_max_left _ _
  have hbound : ∀ N : ℕ, 1 ≤ N →
      max 1 ‖D.jN N‖ ≤ max 1 A * max 1 ((N : ℝ) ^ p) * Real.exp (X * N / (2 * π)) := by
    intro N hN
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hrp : 0 ≤ (N : ℝ) ^ p := Real.rpow_nonneg hN0 p
    have hE1 : 1 ≤ Real.exp (X * N / (2 * π)) :=
      Real.one_le_exp (div_nonneg (mul_nonneg hX hN0) (by positivity))
    have hM1 : (1 : ℝ) ≤ max 1 ((N : ℝ) ^ p) := le_max_left _ _
    have hAC : A * (N : ℝ) ^ p ≤ max 1 A * max 1 ((N : ℝ) ^ p) :=
      mul_le_mul (le_max_right _ _) (le_max_right _ _) hrp (by linarith)
    have hj : ‖D.jN N‖ ≤ max 1 A * max 1 ((N : ℝ) ^ p) * Real.exp (X * N / (2 * π)) :=
      (h N hN).trans (mul_le_mul_of_nonneg_right hAC (Real.exp_pos _).le)
    refine max_le ?_ hj
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC1 hM1) hE1
  have hlogM : ∀ N : ℕ, 1 ≤ N → Real.log (max 1 ((N : ℝ) ^ p)) ≤ |p| * Real.log N := by
    intro N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hlN : 0 ≤ Real.log N := Real.log_nonneg hN1
    rcases le_total ((N : ℝ) ^ p) 1 with hle | hle
    · rw [max_eq_left hle, Real.log_one]
      exact mul_nonneg (abs_nonneg p) hlN
    · rw [max_eq_right hle, Real.log_rpow (by linarith) p]
      exact mul_le_mul_of_nonneg_right (le_abs_self p) hlN
  have hlogbound : ∀ N : ℕ, 1 ≤ N → Real.log (max 1 ‖D.jN N‖) ≤
      Real.log (max 1 A) + |p| * Real.log N + X * N / (2 * π) := by
    intro N hN
    have hCpos : 0 < max 1 A := lt_of_lt_of_le one_pos hC1
    have hMpos : 0 < max 1 ((N : ℝ) ^ p) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hjpos : 0 < max 1 ‖D.jN N‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hEpos : 0 < Real.exp (X * N / (2 * π)) := Real.exp_pos _
    calc Real.log (max 1 ‖D.jN N‖)
        ≤ Real.log (max 1 A * max 1 ((N : ℝ) ^ p) * Real.exp (X * N / (2 * π))) :=
          Real.log_le_log hjpos (hbound N hN)
      _ = Real.log (max 1 A) + Real.log (max 1 ((N : ℝ) ^ p)) + X * N / (2 * π) := by
          rw [Real.log_mul (mul_pos hCpos hMpos).ne' hEpos.ne', Real.log_mul hCpos.ne' hMpos.ne',
            Real.log_exp]
      _ ≤ Real.log (max 1 A) + |p| * Real.log N + X * N / (2 * π) := by
          linarith [hlogM N hN]
  -- 误差项 $\frac{2\pi\log C}{N}+\frac{2\pi|p|\log N}{N}$ 趋于 $0$。
  have hT2 : Tendsto (fun N : ℕ => Real.log N / (N : ℝ)) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hF : Tendsto (fun N : ℕ => 2 * π * Real.log (max 1 A) / (N : ℝ) +
      2 * π * |p| * (Real.log N / (N : ℝ))) atTop (nhds 0) := by
    have h1 := tendsto_const_div_atTop_nhds_zero_nat (2 * π * Real.log (max 1 A))
    have h2 := hT2.const_mul (2 * π * |p|)
    simpa using h1.add h2
  have hev := (tendsto_order.1 hF).2 ε hε
  filter_upwards [hev, eventually_ge_atTop 1] with N hFN hN
  have hNpos : (0 : ℝ) < N := by
    have : 0 < N := hN
    exact_mod_cast this
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have hmul := mul_le_mul_of_nonneg_left (hlogbound N hN) (by positivity : (0 : ℝ) ≤ 2 * π / N)
  have heq : 2 * π / (N : ℝ) * (Real.log (max 1 A) + |p| * Real.log N + X * N / (2 * π))
      = 2 * π * Real.log (max 1 A) / (N : ℝ) + 2 * π * |p| * (Real.log N / (N : ℝ)) + X := by
    field_simp
  rw [heq] at hmul
  linarith

/-- 命题 2.1 的假设对 $c=c_{\mathrm{abs}}$ 成立：原稿第 169 行的 Racah 公式把 $6j$-符号的模等同于上限 $\min_jQ_j$ 的
显式和，第 175 行的截断把它换成 `sixjAbs`，再用 `sixjAbs_le`（第 3 节逐项取模版，对一切 $a\ge1$、与 $a$ 互素的奇数 $r\ge3$）。 -/
theorem sixjHyp_cAbs (D : KnotData) (asr : AuthorAssertions D) : SixjHyp D cAbs := by
  unfold SixjHyp SixjHypOf
  intro a ha
  obtain ⟨k, hk2, rfl⟩ := ha
  obtain ⟨r₀, hr₀⟩ := asr.racah_pow_two (2 ^ k) ⟨k, hk2, rfl⟩
  obtain ⟨Ca, ba, hC⟩ := sixjAbs_le (2 ^ k) Nat.one_le_two_pow
  refine ⟨Ca, ba, max r₀ 3, ?_⟩
  unfold SixjBoundAtOf
  intro r hr hodd col hcol
  have hr3 : 3 ≤ r := le_trans (le_max_right _ _) hr
  have hr0 : r₀ ≤ r := le_trans (le_max_left _ _) hr
  rw [hr₀ r hr0 hodd col hcol, abs_sum_qMin_eq_sixjAbs _ (by omega) col]
  exact hC r hodd hr3 (Nat.Coprime.pow_left k (Nat.coprime_two_left.2 hodd)) col hcol

/-- $c_{\mathrm{abs}}\ge0$（由 `cAbs_bounds` 的下界 $41/10$）。 -/
private theorem s4d_cAbs_nonneg : 0 ≤ cAbs := by
  linarith [cAbs_bounds.1]

/-- 中间结论：$L(K)\le c_{\mathrm{abs}}T$（命题 2.1 取 $c=c_{\mathrm{abs}}\ge0$）。 -/
theorem L_le_cAbs_mul_T (D : KnotData) (lit₂ : Sec2Literature D) (s2 : Sec2Standard D) (asr : AuthorAssertions D) :
    LLe D (cAbs * D.T) := by
  obtain ⟨A, p, hA⟩ := proposition_2_1 D lit₂ s2 asr (c := cAbs) s4d_cAbs_nonneg (sixjHyp_cAbs D asr)
  exact lle_of_bound D (mul_nonneg s4d_cAbs_nonneg (Nat.cast_nonneg _)) hA

/-- 「$c_{\mathrm{abs}}<29/5$」与「$103/(2E)<6000$」相乘：$c_{\mathrm{abs}}\cdot\frac{103}{2E}<\frac{29}{5}\cdot6000=34800$。 -/
theorem cAbs_mul_density_lt : cAbs * (103 / (2 * coreE)) < 34800 := by
  obtain ⟨hE, hd⟩ := coreE_bound
  have hd0 : 0 < 103 / (2 * coreE) := div_pos (by norm_num) (by linarith)
  calc cAbs * (103 / (2 * coreE)) < (29 / 5) * (103 / (2 * coreE)) :=
        mul_lt_mul_of_pos_right cAbs_bounds.2 hd0
    _ < (29 / 5) * 6000 := mul_lt_mul_of_pos_left hd (by norm_num)
    _ = 34800 := by norm_num

/-- 短版主定理（原稿第 75、805 行）：$L(K)<34800\,V_K$。 -/
theorem main_short (D : KnotData) (lit : LiteraturePremises D) (au : AuthorArgumentsUnverified D)
    (s2 : Sec2Standard D) (asr : AuthorAssertions D) (con : ConstructionFacts D) (thm : TheoremPremises D) :
    ∃ X : ℝ, X < 34800 * D.volK ∧ LLe D X := by
  have hT := proposition_9_1 D lit.geom au.geom con asr thm
  have hlle := L_le_cAbs_mul_T D lit.sec2 s2 asr
  refine ⟨cAbs * D.T, ?_, hlle⟩
  obtain ⟨hE, _⟩ := coreE_bound
  have hd0 : 0 < 103 / (2 * coreE) := div_pos (by norm_num) (by linarith)
  have hfl := Int.floor_le (103 / (2 * coreE) * (D.volK - 1 / 5))
  have hT' : (D.T : ℝ) ≤ 103 / (2 * coreE) * (D.volK - 1 / 5) := by
    have h1 : ((D.T : ℤ) : ℝ) ≤ ((⌊103 / (2 * coreE) * (D.volK - 1 / 5)⌋ : ℤ) : ℝ) := by
      exact_mod_cast hT
    push_cast at h1
    linarith
  have hv : 0 ≤ D.volK - 1 / 5 := by
    rcases le_or_gt 0 (D.volK - 1 / 5) with hv | hneg
    · exact hv
    · have : 103 / (2 * coreE) * (D.volK - 1 / 5) < 0 := mul_neg_of_pos_of_neg hd0 hneg
      linarith [(Nat.cast_nonneg D.T : (0 : ℝ) ≤ D.T)]
  have h1 : cAbs * (D.T : ℝ) ≤ cAbs * (103 / (2 * coreE) * (D.volK - 1 / 5)) :=
    mul_le_mul_of_nonneg_left hT' s4d_cAbs_nonneg
  have h2 : cAbs * (103 / (2 * coreE)) * (D.volK - 1 / 5) ≤ 34800 * (D.volK - 1 / 5) :=
    mul_le_mul_of_nonneg_right cAbs_mul_density_lt.le hv
  linarith

end LinearVolumeBound
