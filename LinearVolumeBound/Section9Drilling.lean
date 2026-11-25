module

public import LinearVolumeBound.Section8Numeric
public import LinearVolumeBound.LobachevskyBounds

/-!
# 第 9 节第一步（钻孔体积）与定理 1.2 的数值部分（原稿第 664、674 至 700、793 至 799 行）

- 第 664 行：$s=\log(4/3)$、$L=s/2$、$z=\tanh(L/2)=7-4\sqrt3$、$E=\pi(49z/24-L)$。
- 第 674 至 698 行：Hodgson–Kerckhoff 的体积增量公式（文献 [11]，阶段 4 以公理接入）里积分的数值上界
  $\Delta V<7/25$。本文件把积分当作给定的实积分，证明「积分下限大于 $16/25$」与「积分值乘 $k/4$ 小于 $7/25$」。
- 第 700 行：$v_3>7/25$ 与「$j$ 必有限」的算术。$v_3$ 是正则理想四面体体积，等于 $3\Lambda(\pi/3)$（标准事实，
  原稿只写 $v_3\approx 1.0149$）；Adams 的体积下界属于文献 [1]，阶段 4 接入。
- 第 793 至 799 行：$E$ 的级数与 $103/(2E)<6000$。
-/

@[expose] public section

namespace LinearVolumeBound

open Real MeasureTheory intervalIntegral

/-! ### 记号（第 664 行） -/

/-- $s=\log(4/3)$。 -/
noncomputable def sepS : ℝ := Real.log (4 / 3)

/-- $z=\tanh(L/2)$。 -/
noncomputable def zN : ℝ := Real.tanh (lenL / 2)

/-- $E=\pi(49z/24-L)$。 -/
noncomputable def coreE : ℝ := π * (49 * zN / 24 - lenL)

/-- 「$L=s/2$」。 -/
theorem lenL_eq_half_sepS : lenL = sepS / 2 := by
  unfold lenL sepS
  ring

/-- 「$z=\tanh(L/2)=7-4\sqrt3$」。 -/
theorem zN_eq : zN = 7 - 4 * Real.sqrt 3 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsexp : Real.exp (lenL / 2) ^ 2 = 2 / Real.sqrt 3 := by
    rw [← Real.exp_nat_mul]
    have h : ((2 : ℕ) : ℝ) * (lenL / 2) = lenL := by push_cast; ring
    rw [h, exp_lenL]
  have hinv : 2 / Real.sqrt 3 = 2 * Real.sqrt 3 / 3 := by
    have hs3 : Real.sqrt 3 ≠ 0 := by
      have : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
      exact this.ne'
    rw [div_eq_div_iff hs3 (by norm_num)]
    linear_combination (-2 : ℝ) * hs
  have key : ∀ t : ℝ, 0 < t → t ^ 2 = 2 / Real.sqrt 3 →
      (t - t⁻¹) / 2 / ((t + t⁻¹) / 2) = 7 - 4 * Real.sqrt 3 := by
    intro t ht h2
    have hne : t ≠ 0 := ht.ne'
    have e : (t - t⁻¹) / 2 / ((t + t⁻¹) / 2) = (t ^ 2 - 1) / (t ^ 2 + 1) := by
      field_simp
    rw [e, h2, div_eq_iff (show (2 / Real.sqrt 3 + 1 : ℝ) ≠ 0 by positivity), hinv]
    linear_combination (8 / 3 : ℝ) * hs
  unfold zN
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  exact key _ (Real.exp_pos _) hsexp

/-! ### 第一步（第 674 至 698 行）：$\Delta V<7/25$ -/

/-- $B(z')=kz'(1-z'^2)/(1+z'^2)$，$k=3.3957$（原稿第 674 行；与第 8 节的 $k=33957/10000$ 同值）。 -/
noncomputable def hkB (z : ℝ) : ℝ := tubeK * z * (1 - z ^ 2) / (1 + z ^ 2)

/-- 被积函数分子 $N=2z'^2(3-z'^2)(z'^4+4z'^2-1)$（原稿第 677、688 行）。 -/
noncomputable def hkN (z : ℝ) : ℝ := 2 * z ^ 2 * (3 - z ^ 2) * (z ^ 4 + 4 * z ^ 2 - 1)

/-- 被积函数分母 $D=(1+z'^2)^2(6z'^2-z'^4-1)$（原稿第 677、688 行）。 -/
noncomputable def hkD (z : ℝ) : ℝ := (1 + z ^ 2) ^ 2 * (6 * z ^ 2 - z ^ 4 - 1)

/-- 「由 $\operatorname{artanh}x\le x+x^3/[3(1-x^2)]$ 得 $s=2\operatorname{artanh}(1/7)<36/125$」。 -/
theorem sepS_lt : sepS = 2 * Real.artanh (1 / 7) ∧ sepS < 36 / 125 := by
  have hart : Real.artanh (1 / 7) = 1 / 2 * Real.log (4 / 3) := by
    rw [Real.artanh_eq_half_log (x := 1 / 7) ⟨by norm_num, by norm_num⟩]
    norm_num
  have hs : sepS = 2 * Real.artanh (1 / 7) := by
    rw [hart]
    unfold sepS
    ring
  refine ⟨hs, ?_⟩
  have hle := artanh_le_add_cube (x := 1 / 7) (by norm_num) (by norm_num)
  have h2 : (1 / 7 : ℝ) + (1 / 7) ^ 3 / (3 * (1 - (1 / 7) ^ 2)) = 1 / 7 + 1 / 1008 := by
    norm_num
  rw [h2] at hle
  rw [hs]
  linarith

/-- 「$B(16/25)>\frac{339}{100}\cdot\frac{16}{25}\cdot\frac{369}{881}>\frac{22}{7}\cdot\frac{36}{125}>2\pi L$」。 -/
theorem hkB_sixteen_twentyfifths_gt :
    339 / 100 * (16 / 25) * (369 / 881) < hkB (16 / 25) ∧
    22 / 7 * (36 / 125) < 339 / 100 * (16 / 25 : ℝ) * (369 / 881) ∧
    2 * π * lenL < 22 / 7 * (36 / 125) := by
  have hB : hkB (16 / 25) = tubeK * (16 / 25) * (369 / 881) := by
    unfold hkB
    ring
  have hL : 2 * π * lenL = π * sepS := by
    unfold lenL sepS
    ring
  have hsp : 0 < sepS := by
    unfold sepS
    exact Real.log_pos (by norm_num)
  have hs := sepS_lt.2
  have hπ := pi_bounds_manuscript.2
  have hπpos : 0 < π := Real.pi_pos
  refine ⟨?_, ?_, ?_⟩
  · rw [hB]
    unfold tubeK
    norm_num
  · norm_num
  · rw [hL]
    have h1 := mul_lt_mul_of_pos_left hs hπpos
    linarith

/-- 锚点：$B(16/25)=k\cdot\frac{16}{25}\cdot\frac{369}{881}$（第 685 行中间式的精确值）。 -/
theorem hkB_sixteen_twentyfifths_eq : hkB (16 / 25) = tubeK * (16 / 25) * (369 / 881) := by
  unfold hkB
  ring

private theorem hkB_hasDerivAt (z : ℝ) :
    HasDerivAt hkB (tubeK * (1 - 4 * z ^ 2 - z ^ 4) / (1 + z ^ 2) ^ 2) z := by
  have hnum := ((hasDerivAt_id' z).const_mul tubeK).mul
    ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_pow 2 z))
  have hden := (hasDerivAt_const z (1 : ℝ)).add (hasDerivAt_pow 2 z)
  have hq := hnum.div hden (show (1 + z ^ 2 : ℝ) ≠ 0 by positivity)
  convert hq using 1
  · rfl
  · norm_num
    ring

/-- 「取递减支」（原稿第 674 行）：$z_{\mathrm{pk}}=\sqrt{\sqrt5-2}$ 满足 $z_{\mathrm{pk}}<16/25$，$B$ 在 $[z_{\mathrm{pk}},1]$ 上严格递减。 -/
theorem hkB_strictAntiOn :
    Real.sqrt (Real.sqrt 5 - 2) < 16 / 25 ∧
      StrictAntiOn hkB (Set.Icc (Real.sqrt (Real.sqrt 5 - 2)) 1) := by
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hs5_2 : 2 ≤ Real.sqrt 5 := by nlinarith
  have ha2 : Real.sqrt (Real.sqrt 5 - 2) ^ 2 = Real.sqrt 5 - 2 := Real.sq_sqrt (by linarith)
  have ha0 : 0 ≤ Real.sqrt (Real.sqrt 5 - 2) := Real.sqrt_nonneg _
  refine ⟨?_, ?_⟩
  · rw [Real.sqrt_lt' (show (0 : ℝ) < 16 / 25 by norm_num)]
    nlinarith
  · refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ ?_
    · exact fun z _ => (hkB_hasDerivAt z).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      obtain ⟨hxa, _⟩ := hx
      rw [(hkB_hasDerivAt x).deriv]
      have hw : Real.sqrt 5 - 2 < x ^ 2 := by
        nlinarith [mul_pos (sub_pos.2 hxa) (show (0 : ℝ) < x + Real.sqrt (Real.sqrt 5 - 2) by linarith)]
      have hnum : 1 - 4 * x ^ 2 - x ^ 4 < 0 := by
        have h1 : 0 < x ^ 2 + 2 - Real.sqrt 5 := by linarith
        have h2 : 0 < x ^ 2 + 2 + Real.sqrt 5 := by nlinarith [sq_nonneg x]
        nlinarith [mul_pos h1 h2]
      have hK : 0 < tubeK := by
        unfold tubeK
        norm_num
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hK hnum) (by positivity)

/-- 「从而积分下限大于 $16/25$」：递减支上 $B(z_0)=2\pi\ell$、$\ell\le L$ 时 $z_0>16/25$。 -/
theorem lower_limit_gt {ℓ z₀ : ℝ} (hℓ : ℓ ≤ lenL) (hz0 : Real.sqrt (Real.sqrt 5 - 2) ≤ z₀) (hz1 : z₀ ≤ 1)
    (hB : hkB z₀ = 2 * π * ℓ) : 16 / 25 < z₀ := by
  obtain ⟨hsq16, hanti⟩ := hkB_strictAntiOn
  obtain ⟨hA, hB2, hC⟩ := hkB_sixteen_twentyfifths_gt
  by_contra hcon
  have hcon' : z₀ ≤ 16 / 25 := not_lt.mp hcon
  have hmono : hkB (16 / 25) ≤ hkB z₀ :=
    hanti.antitoneOn ⟨hz0, hz1⟩ ⟨hsq16.le, by norm_num⟩ hcon'
  have hpi : 0 ≤ 2 * π := by linarith [Real.pi_pos]
  have hle : 2 * π * ℓ ≤ 2 * π * lenL := mul_le_mul_of_nonneg_left hℓ hpi
  linarith

/-- 「令 $x=1-z'$，直接展开有 $(1-2x^2-x^3)D-N=x^4[(1-z')z'^6+7z'^5+2z'^4+(9z'-5)z'^2+z'+2]$」。 -/
theorem hk_poly_identity (z : ℝ) :
    (1 - 2 * (1 - z) ^ 2 - (1 - z) ^ 3) * hkD z - hkN z =
      (1 - z) ^ 4 * ((1 - z) * z ^ 6 + 7 * z ^ 5 + 2 * z ^ 4 + (9 * z - 5) * z ^ 2 + z + 2) := by
  unfold hkD hkN
  ring

/-- 「$\ge 0$」：$z'\in[16/25,1]$ 时方括号非负。 -/
theorem hk_bracket_nonneg {z : ℝ} (h0 : 16 / 25 ≤ z) (h1 : z ≤ 1) :
    0 ≤ (1 - z) * z ^ 6 + 7 * z ^ 5 + 2 * z ^ 4 + (9 * z - 5) * z ^ 2 + z + 2 := by
  have hz0 : 0 ≤ z := by linarith
  have ha : 0 ≤ (1 - z) * z ^ 6 := mul_nonneg (by linarith) (pow_nonneg hz0 6)
  have hb : 0 ≤ 7 * z ^ 5 := mul_nonneg (by norm_num) (pow_nonneg hz0 5)
  have hc : 0 ≤ 2 * z ^ 4 := mul_nonneg (by norm_num) (pow_nonneg hz0 4)
  have hd : 0 ≤ (9 * z - 5) * z ^ 2 := mul_nonneg (by linarith) (pow_nonneg hz0 2)
  linarith

/-- 「在 $[16/25,1]$ 上 $N,D>0$」。 -/
theorem hkN_hkD_pos {z : ℝ} (h0 : 16 / 25 ≤ z) (h1 : z ≤ 1) : 0 < hkN z ∧ 0 < hkD z := by
  have hz0 : 0 ≤ z := by linarith
  have hw : (256 / 625 : ℝ) ≤ z ^ 2 := by nlinarith
  have hw1 : z ^ 2 ≤ 1 := by nlinarith
  have hwpos : 0 < z ^ 2 := by linarith
  refine ⟨?_, ?_⟩
  · unfold hkN
    have h3 : 0 < 3 - z ^ 2 := by linarith
    have h4 : 0 < z ^ 4 + 4 * z ^ 2 - 1 := by nlinarith [sq_nonneg (z ^ 2)]
    exact mul_pos (mul_pos (mul_pos (by norm_num) hwpos) h3) h4
  · unfold hkD
    have h5 : 0 < 6 * z ^ 2 - z ^ 4 - 1 := by
      nlinarith [mul_nonneg hwpos.le (sub_nonneg.2 hw1)]
    exact mul_pos (by positivity) h5

/-- 「将被积函数放大为 $1-2x^2-x^3$」。 -/
theorem hk_integrand_le {z : ℝ} (h0 : 16 / 25 ≤ z) (h1 : z ≤ 1) :
    hkN z / hkD z ≤ 1 - 2 * (1 - z) ^ 2 - (1 - z) ^ 3 := by
  have hD := (hkN_hkD_pos h0 h1).2
  rw [div_le_iff₀ hD]
  have hid := hk_poly_identity z
  have hprod : 0 ≤ (1 - z) ^ 4 *
      ((1 - z) * z ^ 6 + 7 * z ^ 5 + 2 * z ^ 4 + (9 * z - 5) * z ^ 2 + z + 2) :=
    mul_nonneg (by positivity) (hk_bracket_nonneg h0 h1)
  linarith

/-- 「并积分」：$\int_{16/25}^1(1-2x^2-x^3)\,dz'=\frac{9}{25}-\frac23\left(\frac{9}{25}\right)^3-\frac14\left(\frac{9}{25}\right)^4$。 -/
theorem integral_hk_majorant :
    ∫ z in (16 / 25 : ℝ)..1, (1 - 2 * (1 - z) ^ 2 - (1 - z) ^ 3) =
      9 / 25 - 2 / 3 * (9 / 25) ^ 3 - 1 / 4 * (9 / 25) ^ 4 := by
  have hderiv : ∀ x ∈ Set.uIcc (16 / 25 : ℝ) 1,
      HasDerivAt (fun z : ℝ => z + 2 / 3 * (1 - z) ^ 3 + 1 / 4 * (1 - z) ^ 4)
        (1 - 2 * (1 - x) ^ 2 - (1 - x) ^ 3) x := by
    intro x _
    have h1 : HasDerivAt (fun z : ℝ => 1 - z) (0 - 1) x :=
      (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)
    have h3 := (h1.pow 3).const_mul (2 / 3 : ℝ)
    have h4 := (h1.pow 4).const_mul (1 / 4 : ℝ)
    have h := ((hasDerivAt_id' x).add h3).add h4
    convert h using 1
    norm_num
    ring
  have hint : IntervalIntegrable (fun z : ℝ => 1 - 2 * (1 - z) ^ 2 - (1 - z) ^ 3) volume
      (16 / 25 : ℝ) 1 :=
    (by fun_prop : Continuous (fun z : ℝ => 1 - 2 * (1 - z) ^ 2 - (1 - z) ^ 3)).intervalIntegrable _ _
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).trans ?_
  norm_num

/-- 「舍去末尾非正项，结合 $k/4<17/20$ 得 $\Delta V\le\frac{17}{20}\left[\frac{9}{25}-\frac23\left(\frac{9}{25}\right)^3\right]<\frac{7}{25}$」。 -/
theorem delta_v_numeric :
    tubeK / 4 < 17 / 20 ∧ (17 / 20 : ℝ) * (9 / 25 - 2 / 3 * (9 / 25) ^ 3) < 7 / 25 := by
  unfold tubeK
  norm_num

/-- 第一步的结论：积分下限 $z_0\in[16/25,1]$ 时，$\frac k4\int_{z_0}^1 N/D\,dz'<\frac{7}{25}$。 -/
theorem delta_v_lt {z₀ : ℝ} (h0 : 16 / 25 ≤ z₀) (h1 : z₀ ≤ 1) :
    tubeK / 4 * ∫ z in z₀..1, hkN z / hkD z < 7 / 25 := by
  have hNc : Continuous hkN := by
    unfold hkN
    fun_prop
  have hDc : Continuous hkD := by
    unfold hkD
    fun_prop
  have hcont : ContinuousOn (fun z => hkN z / hkD z) (Set.uIcc (16 / 25 : ℝ) 1) := by
    refine ContinuousOn.div hNc.continuousOn hDc.continuousOn ?_
    intro z hz
    rw [Set.uIcc_of_le (by norm_num : (16 / 25 : ℝ) ≤ 1)] at hz
    exact (hkN_hkD_pos hz.1 hz.2).2.ne'
  have hz0mem : z₀ ∈ Set.uIcc (16 / 25 : ℝ) 1 := Set.mem_uIcc_of_le h0 h1
  have hcontA : ContinuousOn (fun z => hkN z / hkD z) (Set.uIcc (16 / 25 : ℝ) z₀) :=
    hcont.mono (Set.uIcc_subset_uIcc Set.left_mem_uIcc hz0mem)
  have hcontB : ContinuousOn (fun z => hkN z / hkD z) (Set.uIcc z₀ 1) :=
    hcont.mono (Set.uIcc_subset_uIcc hz0mem Set.right_mem_uIcc)
  have hintA : IntervalIntegrable (fun z => hkN z / hkD z) volume (16 / 25 : ℝ) z₀ :=
    hcontA.intervalIntegrable
  have hintB : IntervalIntegrable (fun z => hkN z / hkD z) volume z₀ 1 :=
    hcontB.intervalIntegrable
  have hintFull : IntervalIntegrable (fun z => hkN z / hkD z) volume (16 / 25 : ℝ) 1 :=
    hcont.intervalIntegrable
  -- 积分下限从 z₀ 扩到 16/25：N/D 在 [16/25, z₀] 上非负，由 hkN_hkD_pos 得
  have hsplit : (∫ z in (16 / 25 : ℝ)..z₀, hkN z / hkD z) + (∫ z in z₀..1, hkN z / hkD z) =
      ∫ z in (16 / 25 : ℝ)..1, hkN z / hkD z :=
    intervalIntegral.integral_add_adjacent_intervals hintA hintB
  have hNN : 0 ≤ ∫ z in (16 / 25 : ℝ)..z₀, hkN z / hkD z := by
    apply intervalIntegral.integral_nonneg h0
    intro u hu
    have hu1 : u ≤ 1 := le_trans hu.2 h1
    exact div_nonneg (hkN_hkD_pos hu.1 hu1).1.le (hkN_hkD_pos hu.1 hu1).2.le
  -- 在 [16/25, 1] 上放大为 1-2x²-x³，再积分
  have hP : Continuous (fun z : ℝ => 1 - 2 * (1 - z) ^ 2 - (1 - z) ^ 3) := by
    fun_prop
  have hA : ∫ z in (16 / 25 : ℝ)..1, hkN z / hkD z ≤
      ∫ z in (16 / 25 : ℝ)..1, (1 - 2 * (1 - z) ^ 2 - (1 - z) ^ 3) :=
    intervalIntegral.integral_mono_on (by norm_num : (16 / 25 : ℝ) ≤ 1) hintFull
      (hP.intervalIntegrable _ _) (fun z hz => hk_integrand_le hz.1 hz.2)
  have hmaj := integral_hk_majorant
  have hI : 9 / 25 - 2 / 3 * (9 / 25) ^ 3 - 1 / 4 * (9 / 25) ^ 4 ≤ (9 / 25 : ℝ) - 2 / 3 * (9 / 25) ^ 3 := by
    norm_num
  have hB : ∫ z in z₀..1, hkN z / hkD z ≤ 9 / 25 - 2 / 3 * (9 / 25) ^ 3 := by
    linarith
  have hK : 0 < tubeK := by
    unfold tubeK
    norm_num
  have htK4 : 0 ≤ tubeK / 4 := div_nonneg hK.le (by norm_num)
  have hk17 : tubeK / 4 ≤ 17 / 20 := delta_v_numeric.1.le
  have hI1 : (0 : ℝ) ≤ 9 / 25 - 2 / 3 * (9 / 25) ^ 3 := by norm_num
  calc tubeK / 4 * ∫ z in z₀..1, hkN z / hkD z
      ≤ tubeK / 4 * (9 / 25 - 2 / 3 * (9 / 25) ^ 3) := mul_le_mul_of_nonneg_left hB htK4
    _ ≤ 17 / 20 * (9 / 25 - 2 / 3 * (9 / 25) ^ 3) := mul_le_mul_of_nonneg_right hk17 hI1
    _ < 7 / 25 := delta_v_numeric.2

/-- 「大于 $\operatorname{artanh}(1/2)\approx 0.549>0.531$」。 -/
theorem artanh_half_gt : (531 / 1000 : ℝ) < Real.artanh (1 / 2) := by
  have hart : Real.artanh (1 / 2) = 1 / 2 * (Real.log (1 + 1 / 2) - Real.log (1 - 1 / 2)) := by
    rw [Real.artanh_eq_half_log (x := 1 / 2) ⟨by norm_num, by norm_num⟩,
      Real.log_div (show (1 + 1 / 2 : ℝ) ≠ 0 by norm_num) (show (1 - 1 / 2 : ℝ) ≠ 0 by norm_num)]
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one (x := 1 / 2) (by norm_num)
  have hle := sum_le_hasSum (Finset.range 2) (fun i _ => by positivity) hs
  have h13 : (13 / 12 : ℝ) ≤ Real.log (1 + 1 / 2) - Real.log (1 - 1 / 2) := by
    refine le_trans (le_of_eq ?_) hle
    norm_num [Finset.sum_range_succ]
  rw [hart]
  linarith

/-- 「$v_3\approx 1.0149>7/25$」（原稿第 700 行）。$v_3=3\Lambda(\pi/3)$ 是正则理想四面体的体积，这一认定是标准事实
（出处待查），原稿只写 $v_3\approx1.0149$。本定理由 $\Lambda(\pi/3)>1/3$ 推出；库里另有 $\Lambda(\pi/3)<17/50$，
故 $1<v_3<51/50$。 -/
theorem three_lobachevsky_pi_div_three_gt : (7 / 25 : ℝ) < 3 * lobachevsky (π / 3) := by
  have := one_third_lt_lobachevsky_pi_div_three
  linarith

/-- 「经 $j$ 次后流形有 $j+1$ 个尖点，体积至多为 $V_K+7j/25$；而……体积至少为 $(j+1)v_3$。故 $j$ 必有限」：
$v>7/25$ 且 $(j+1)v\le V+7j/25$ 时 $j\le V/(v-7/25)$。 -/
theorem drill_count_le {v V : ℝ} (hv : 7 / 25 < v) (j : ℕ) (h : (j + 1) * v ≤ V + 7 * j / 25) :
    (j : ℝ) ≤ V / (v - 7 / 25) := by
  have hd : 0 < v - 7 / 25 := by linarith
  rw [le_div_iff₀ hd]
  have hv0 : 0 < v := by linarith
  nlinarith

/-! ### 定理 1.2 的数值（第 793 至 799 行） -/

/-- 「由正项级数展开 $E=2\pi\sum_{n\ge1}\left(4n-\frac{1}{2n+1}\right)z^{2n+1}$」。下标从 0 起，第 $n$ 项对应原稿的 $n+1$。 -/
theorem hasSum_coreE :
    HasSum (fun n : ℕ => 2 * π * (4 * ((n : ℝ) + 1) - 1 / (2 * ((n : ℝ) + 1) + 1)) * zN ^ (2 * (n + 1) + 1))
      coreE := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hshi : Real.sqrt 3 < 7 / 4 := by nlinarith
  have hslo : 3 / 2 < Real.sqrt 3 := by nlinarith
  have hzpos : 0 < zN := by rw [zN_eq]; linarith
  have hzlt : zN < 1 := by rw [zN_eq]; linarith
  have h1z : 0 < 1 - zN := by linarith
  have hp1 : 0 < 1 + zN := by linarith
  have hq : (1 + zN) ^ 2 / (1 - zN) ^ 2 = 4 / 3 := by
    rw [div_eq_iff (pow_pos h1z 2).ne', zN_eq]
    linear_combination (-(16 / 3) : ℝ) * hs
  have hlog : Real.log (1 + zN) - Real.log (1 - zN) = lenL := by
    have h1 : Real.log ((1 + zN) ^ 2 / (1 - zN) ^ 2) =
        2 * (Real.log (1 + zN) - Real.log (1 - zN)) := by
      rw [Real.log_div (pow_pos hp1 2).ne' (pow_pos h1z 2).ne', Real.log_pow, Real.log_pow]
      push_cast
      ring
    rw [hq] at h1
    have h2 : Real.log (4 / 3) = 2 * lenL := by
      unfold lenL
      ring
    linarith
  have hser := Real.hasSum_log_sub_log_of_abs_lt_one (x := zN) (by rw [abs_of_pos hzpos]; exact hzlt)
  rw [hlog] at hser
  have hserπ := hser.mul_left π
  have hw : ‖zN ^ 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (pow_pos hzpos 2)]
    nlinarith
  have hgeo := (hasSum_coe_mul_geometric_of_norm_lt_one hw).mul_left (8 * π * zN)
  have hG := (hasSum_nat_add_iff' 1).mpr hgeo
  have hH := (hasSum_nat_add_iff' 1).mpr hserπ
  have hD := hG.sub hH
  have hw1 : (0 : ℝ) < 1 - zN ^ 2 := by nlinarith
  have hkey : zN ^ 2 / (1 - zN ^ 2) ^ 2 = 1 / 192 := by
    rw [div_eq_iff (pow_pos hw1 2).ne', zN_eq]
    linear_combination (-(1 / 192) * (256 * Real.sqrt 3 ^ 2 - 1792 * Real.sqrt 3 + 2368) : ℝ) * hs
  convert hD using 1
  · funext n
    push_cast
    ring
  · rw [Finset.sum_range_one, Finset.sum_range_one, hkey]
    unfold coreE
    norm_num
    ring

/-- 「代入 $z>287/4000$、$\pi>157/50$」中的 $z>287/4000$。 -/
theorem zN_gt : (287 / 4000 : ℝ) < zN := by
  rw [zN_eq]
  have h : Real.sqrt 3 < 27713 / 16000 := by
    rw [Real.sqrt_lt' (show (0 : ℝ) < 27713 / 16000 by norm_num)]
    norm_num
  linarith

/-- 「取前两项……立得 $103/(2E)<6000$」。 -/
theorem coreE_bound : 0 < coreE ∧ 103 / (2 * coreE) < 6000 := by
  have hz : (287 / 4000 : ℝ) < zN := zN_gt
  have hzpos : (0 : ℝ) < zN := by linarith
  have hpi : (157 / 50 : ℝ) < π := pi_bounds_manuscript.1
  have hnn : ∀ i ∉ Finset.range 2,
      0 ≤ 2 * π * (4 * ((i : ℝ) + 1) - 1 / (2 * ((i : ℝ) + 1) + 1)) * zN ^ (2 * (i + 1) + 1) := by
    intro i _
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have h1 : 1 / (2 * ((i : ℝ) + 1) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have h2 : 0 ≤ 4 * ((i : ℝ) + 1) - 1 / (2 * ((i : ℝ) + 1) + 1) := by linarith
    exact mul_nonneg (mul_nonneg (by positivity) h2) (pow_nonneg hzpos.le _)
  have hpart : ∑ i ∈ Finset.range 2,
      2 * π * (4 * ((i : ℝ) + 1) - 1 / (2 * ((i : ℝ) + 1) + 1)) * zN ^ (2 * (i + 1) + 1) ≤ coreE :=
    sum_le_hasSum (Finset.range 2) hnn hasSum_coreE
  have hval : ∑ i ∈ Finset.range 2,
      2 * π * (4 * ((i : ℝ) + 1) - 1 / (2 * ((i : ℝ) + 1) + 1)) * zN ^ (2 * (i + 1) + 1)
        = 2 * π * (11 / 3 * zN ^ 3 + 39 / 5 * zN ^ 5) := by
    norm_num [Finset.sum_range_succ]
    ring
  rw [hval] at hpart
  have hz3 : (287 / 4000 : ℝ) ^ 3 ≤ zN ^ 3 := pow_le_pow_left₀ (by norm_num) hz.le 3
  have hz5 : (287 / 4000 : ℝ) ^ 5 ≤ zN ^ 5 := pow_le_pow_left₀ (by norm_num) hz.le 5
  have hlow : (287 / 4000 : ℝ) ^ 3 * (11 / 3) + (287 / 4000 : ℝ) ^ 5 * (39 / 5)
      ≤ 11 / 3 * zN ^ 3 + 39 / 5 * zN ^ 5 := by
    linarith
  have hprod : 2 * (157 / 50 : ℝ) * ((287 / 4000 : ℝ) ^ 3 * (11 / 3) + (287 / 4000 : ℝ) ^ 5 * (39 / 5))
      ≤ 2 * π * (11 / 3 * zN ^ 3 + 39 / 5 * zN ^ 5) :=
    mul_le_mul (by linarith) hlow (by norm_num) (by linarith [Real.pi_pos])
  have hnum : (103 / 12000 : ℝ) <
      2 * (157 / 50 : ℝ) * ((287 / 4000 : ℝ) ^ 3 * (11 / 3) + (287 / 4000 : ℝ) ^ 5 * (39 / 5)) := by
    norm_num
  have hE : 103 / 12000 < coreE := by linarith
  refine ⟨by linarith, ?_⟩
  rw [div_lt_iff₀ (show (0 : ℝ) < 2 * coreE by linarith)]
  linarith

/-- 见证：`lower_limit_gt` 的前提可满足（$\ell=0$、$z_0=1$）。 -/
theorem lower_limit_gt_witness :
    (0 : ℝ) ≤ lenL ∧ Real.sqrt (Real.sqrt 5 - 2) ≤ 1 ∧ (1 : ℝ) ≤ 1 ∧ hkB 1 = 2 * π * 0 := by
  refine ⟨?_, ?_, le_rfl, ?_⟩
  · unfold lenL
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4 / 3)
    linarith
  · have h5 : Real.sqrt 5 ≤ 3 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
    exact Real.sqrt_le_one.mpr (by linarith)
  · unfold hkB
    norm_num

/-- 见证：`delta_v_lt` 的前提可满足（$z_0=16/25$）。 -/
theorem delta_v_lt_witness : (16 / 25 : ℝ) ≤ 16 / 25 ∧ (16 / 25 : ℝ) ≤ 1 := by
  norm_num

end LinearVolumeBound
