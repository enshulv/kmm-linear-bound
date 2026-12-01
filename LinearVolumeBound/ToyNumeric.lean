module

public import LinearVolumeBound.Section8Numeric
public import LinearVolumeBound.Section9Drilling
public import LinearVolumeBound.Section9Packing
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# 玩具模型的数值引理

`ToyCusp.lean`（单尖点上半空间玩具模型）与 `PremisesToy.lean`（前提结构相容性的见证）共用的实数估计：
$s=\log(4/3)$、$\mathrm{latA}=2\sinh(s/2)$、$\mathrm{lenL}=s/2$ 的界，以及核心体积与深部积分的数值。
本文件不引用任何玩具数据，两个见证都导入它而不成环。玩具模型不是原稿内容，只用来说明字段之间没有矛盾。
-/

@[expose] public section

namespace LinearVolumeBound

open Real

theorem s4d_exp_sepS : Real.exp sepS = 4 / 3 := by
  unfold sepS
  exact Real.exp_log (by norm_num)

theorem s4d_sepS_pos : 0 < sepS := by
  unfold sepS
  exact Real.log_pos (by norm_num)

theorem s4d_sqrt3_bounds : 17 / 10 < Real.sqrt 3 ∧ Real.sqrt 3 < 7 / 4 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

theorem s4d_latA_bounds : 6 / 25 < latA ∧ latA < 3 / 10 := by
  rw [latA_eq]
  obtain ⟨h1, h2⟩ := s4d_sqrt3_bounds
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    linarith

theorem s4d_latA_pos : 0 < latA := by
  linarith [s4d_latA_bounds.1]

theorem s4d_latA_sq : latA ^ 2 = 1 / 12 := by
  rw [latA_eq, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem s4d_lenL_pos : 0 < lenL := by
  rw [lenL_eq_half_sepS]
  linarith [s4d_sepS_pos]

theorem s4d_core_le : ∫ x in (0 : ℝ)..lenL, 4 * π * Real.sinh x ^ 2 ≤ lenL * (π / 12) := by
  have hL : 0 ≤ lenL := s4d_lenL_pos.le
  have hsinh : Real.sinh lenL ^ 2 = 1 / 48 := by
    have h1 : Real.sinh lenL = latA / 2 := by
      rw [lenL_eq_half_sepS]
      unfold latA
      ring
    rw [h1, div_pow, s4d_latA_sq]
    norm_num
  have hmono : ∫ x in (0 : ℝ)..lenL, 4 * π * Real.sinh x ^ 2 ≤
      ∫ x in (0 : ℝ)..lenL, 4 * π * Real.sinh lenL ^ 2 := by
    apply intervalIntegral.integral_mono_on hL
    · exact (by fun_prop : Continuous fun x : ℝ => 4 * π * Real.sinh x ^ 2).intervalIntegrable _ _
    · exact intervalIntegrable_const
    · intro x hx
      have hsx : 0 ≤ Real.sinh x := Real.sinh_nonneg_iff.2 hx.1
      have hsl : Real.sinh x ≤ Real.sinh lenL := Real.sinh_le_sinh.2 hx.2
      have hsq : Real.sinh x ^ 2 ≤ Real.sinh lenL ^ 2 := pow_le_pow_left₀ hsx hsl 2
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
  rw [intervalIntegral.integral_const, smul_eq_mul, hsinh] at hmono
  linarith

theorem s4d_integral_Ioi_zPlus : (∫ z in Set.Ioi zPlus, z ^ (-3 : ℝ)) = 441 / 1250 := by
  have hz : zPlus = 25 / 21 := rfl
  have hpos : (0 : ℝ) < zPlus := by
    rw [hz]
    norm_num
  have hp : zPlus ^ ((-3 : ℝ) + 1) = (zPlus ^ 2)⁻¹ := by
    rw [show ((-3 : ℝ) + 1) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast]
  rw [integral_Ioi_rpow_of_lt (by norm_num) hpos, hp, hz]
  norm_num

/-- 玩具模型的 $\mathrm{lenL}\le3/20$：由 $\mathrm{lenL}=\mathrm{sepS}/2$ 与 $\mathrm{sepS}<0.292$ 推出。 -/
theorem s4d_lenL_le : lenL ≤ 3 / 20 := by
  rw [lenL_eq_half_sepS]
  linarith [sepS_lt_0292]

theorem s4d_toy1_disjoint : (6 : ℝ) * (∫ x in (0 : ℝ)..lenL, 4 * π * Real.sinh x ^ 2)
    + 3 * latA * (27 / 10 * latA) * (∫ z in Set.Ioi zPlus, z ^ (-3 : ℝ)) ≤ 10 := by
  have h1 := s4d_core_le
  have hl := s4d_lenL_le
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have hlπ : lenL * π ≤ 3 / 20 * 3.15 :=
    mul_le_mul hl hpi.le hpi0.le (by norm_num)
  have hA : 3 * latA * (27 / 10 * latA) = 27 / 40 := by
    linear_combination (81 / 10 : ℝ) * s4d_latA_sq
  rw [hA, s4d_integral_Ioi_zPlus]
  nlinarith

end LinearVolumeBound
