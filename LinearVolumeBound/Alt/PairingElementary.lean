module

public import LinearVolumeBound.Pairing
public import LinearVolumeBound.Alt.LobachevskyBoundsElementary

/-!
# 另解（交叉验证）：$g$ 的两条上界的旧证法

**不是原稿的论证。** 主线照原稿第 284 至 293 行（$\max g < 147/100$）与第 314 行（$g \le \frac{17}{15}w$）
写在 `LinearVolumeBound/Pairing.lean`。本文件保留阶段 2b 实现时的旧证法：$[0,\pi/2]$ 上用粗界
$g \le 2\Lambda(w/2) < 1.02$ 代替原稿的单峰论证，$[\pi/2,\pi]$ 上切线斜率取 $17/200$ 代替原稿的 $1/12$；
$g' \le 17/15$ 直接压到 $31/10$，跳过原稿的 $16/(3\sqrt3)$。只用来交叉验证，不参与主线、不进外部验证报告正文。
保留理由见 `.agents/notes/implemented/方法/偏离原稿的旧证法留作交叉验证.md`。
-/

@[expose] public section

namespace LinearVolumeBound.Alt

open Real

/-- 本模块内部：$g$ 连续。 -/
private theorem continuous_gFun : Continuous gFun := by
  unfold gFun
  exact ((continuous_lobachevsky.comp (continuous_id.div_const 2)).const_mul 2).sub
    (continuous_lobachevsky.const_mul 2)

/-- 本模块内部：$0<w<\pi$ 时 $g'(w)\le 17/15$（原稿第 4 节第 314 行）。 -/
private theorem log_gDeriv_le {w : ℝ} (h0 : 0 < w) (h1 : w < π) :
    Real.log (8 * Real.sin (w / 2) * Real.cos (w / 2) ^ 2) ≤ 17 / 15 := by
  have hs : 0 < Real.sin (w / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < Real.cos (w / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hpos : 0 < 8 * Real.sin (w / 2) * Real.cos (w / 2) ^ 2 :=
    mul_pos (mul_pos (by norm_num) hs) (pow_pos hc 2)
  rw [Real.log_le_iff_le_exp hpos]
  have hsq := Real.sin_sq_add_cos_sq (w / 2)
  have hs1 : Real.sin (w / 2) ≤ 1 := Real.sin_le_one _
  have hpoly : 8 * Real.sin (w / 2) * Real.cos (w / 2) ^ 2 ≤ 31 / 10 := by
    have hc2 : Real.cos (w / 2) ^ 2 = 1 - Real.sin (w / 2) ^ 2 := by linarith
    rw [hc2]
    nlinarith [mul_nonneg (sq_nonneg (Real.sin (w / 2) - 577 / 1000))
      (show (0 : ℝ) ≤ 8 * Real.sin (w / 2) + 16 * (577 / 1000) by linarith)]
  have hexp := Real.sum_le_exp_of_nonneg (x := 17 / 15) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
  linarith

/-- $g(w) \le \frac{17}{15} w$（原稿第 4 节第 314 行，由 $g' \le \log(16/(3\sqrt3)) < 17/15$）。 -/
theorem gFun_le_mul_alt {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ π) : gFun w ≤ 17 / 15 * w := by
  have hcont : Continuous (fun v => 17 / 15 * v - gFun v) :=
    (continuous_const.mul continuous_id).sub continuous_gFun
  have hmono : MonotoneOn (fun v => 17 / 15 * v - gFun v) (Set.Icc 0 π) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 π) hcont.continuousOn
      (f' := fun v => 17 / 15 * 1 - Real.log (8 * Real.sin (v / 2) * Real.cos (v / 2) ^ 2)) ?_ ?_
    · intro v hv
      rw [interior_Icc] at hv
      exact (((hasDerivAt_id v).const_mul (17 / 15)).sub
        (hasDerivAt_gFun hv.1 hv.2)).hasDerivWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      have := log_gDeriv_le hv.1 hv.2
      show 0 ≤ 17 / 15 * 1 - Real.log (8 * Real.sin (v / 2) * Real.cos (v / 2) ^ 2)
      linarith
  have hz : gFun 0 = 0 := gFun_zero
  have := hmono ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0, h1⟩ h0
  simp only [mul_zero, hz, sub_zero] at this
  linarith

/-- 本模块内部：$\pi < 3927/1250$（$\pi$ 的有理上界）。 -/
private theorem pi_lt_bound : π < 3927 / 1250 := by
  have h := Real.pi_lt_d4
  norm_num at h
  linarith

/-- 本模块内部：$\sqrt2$ 的有理界。 -/
private theorem sqrt_two_bounds : (14142 / 10000 : ℝ) < Real.sqrt 2 ∧
    Real.sqrt 2 < 14143 / 10000 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

/-- 本模块内部：$\cos^2 v = 1-\sin^2 v$。 -/
private theorem cos_sq_eq_one_sub_sin_sq (v : ℝ) : Real.cos v ^ 2 = 1 - Real.sin v ^ 2 := by
  linarith [Real.sin_sq_add_cos_sq v]

/-- 本模块内部：$\sin^2(3\pi/8) = (2+\sqrt2)/4$。 -/
private theorem sin_three_pi_div_eight_sq :
    Real.sin (3 * π / 8) ^ 2 = (2 + Real.sqrt 2) / 4 := by
  have hc3 : Real.sin (3 * π / 8) = Real.cos (π / 8) := by
    rw [show 3 * π / 8 = π / 2 - π / 8 by ring, Real.sin_pi_div_two_sub]
  have hc8 : Real.cos (π / 8) ^ 2 = (2 + Real.sqrt 2) / 4 := by
    rw [Real.cos_sq, show 2 * (π / 8) = π / 4 by ring, Real.cos_pi_div_four]
    ring
  rw [hc3]
  exact hc8

/-- 本模块内部：$\sin(3\pi/8)$ 的有理界：$0.9238 \le \sin(3\pi/8) \le 0.9239$。 -/
private theorem sin_three_pi_div_eight_bounds :
    (9238 / 10000 : ℝ) ≤ Real.sin (3 * π / 8) ∧ Real.sin (3 * π / 8) ≤ 9239 / 10000 := by
  have hsq := sin_three_pi_div_eight_sq
  obtain ⟨hr1, hr2⟩ := sqrt_two_bounds
  have hnn : 0 ≤ Real.sin (3 * π / 8) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  constructor <;> nlinarith

/-- 本模块内部：$P(c) = 8c(1-c^2)$ 在 $c = \sin(3\pi/8)$ 处的界：$1 \le P(c) \le 1.0825$。 -/
private theorem P_sin_three_pi_div_eight_bounds :
    1 ≤ 8 * Real.sin (3 * π / 8) * (1 - Real.sin (3 * π / 8) ^ 2) ∧
      8 * Real.sin (3 * π / 8) * (1 - Real.sin (3 * π / 8) ^ 2) ≤ 10825 / 10000 := by
  obtain ⟨hc1, hc2⟩ := sin_three_pi_div_eight_bounds
  obtain ⟨hr1, hr2⟩ := sqrt_two_bounds
  have hP : 8 * Real.sin (3 * π / 8) * (1 - Real.sin (3 * π / 8) ^ 2) =
      2 * Real.sin (3 * π / 8) * (2 - Real.sqrt 2) := by
    rw [sin_three_pi_div_eight_sq]
    ring
  rw [hP]
  constructor
  · have h := mul_le_mul hc1 (show (5857 / 10000 : ℝ) ≤ 2 - Real.sqrt 2 by linarith)
      (by norm_num) (by linarith)
    nlinarith
  · have h := mul_le_mul hc2 (show 2 - Real.sqrt 2 ≤ (5858 / 10000 : ℝ) by linarith)
      (by linarith) (by norm_num)
    nlinarith

/-- 本模块内部：$\log P(\sin(3\pi/8))$ 落在 $[0, 17/200]$。 -/
private theorem s0_bounds_aux :
    0 ≤ Real.log (8 * Real.sin (3 * π / 8) * (1 - Real.sin (3 * π / 8) ^ 2)) ∧
      Real.log (8 * Real.sin (3 * π / 8) * (1 - Real.sin (3 * π / 8) ^ 2)) ≤ 17 / 200 := by
  obtain ⟨hP1, hP2⟩ := P_sin_three_pi_div_eight_bounds
  refine ⟨Real.log_nonneg hP1, ?_⟩
  rw [Real.log_le_iff_le_exp (by linarith)]
  have hexp := Real.sum_le_exp_of_nonneg (x := 17 / 200) (by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
  linarith

/-- 本模块内部：多项式比较，$c\ge 0.9238$、$0.7\le s\le c$ 时 $8c(1-c^2)\le 8s(1-s^2)$。 -/
private theorem poly_P_mono_dec {c s : ℝ} (hc : (9238 / 10000 : ℝ) ≤ c) (hs7 : (7 / 10 : ℝ) ≤ s)
    (hsc : s ≤ c) : 8 * c * (1 - c ^ 2) ≤ 8 * s * (1 - s ^ 2) := by
  have hQ : 0 ≤ s ^ 2 + s * c + c ^ 2 - 1 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hs7) (sub_nonneg.2 hc),
      mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 hc),
      mul_nonneg (sub_nonneg.2 hs7) (sub_nonneg.2 hs7)]
  nlinarith [mul_nonneg (sub_nonneg.2 hsc) hQ]

/-- 本模块内部：多项式比较，$c\ge 0.9238$、$c\le s$ 时 $8s(1-s^2)\le 8c(1-c^2)$。 -/
private theorem poly_P_mono_inc {c s : ℝ} (hc : (9238 / 10000 : ℝ) ≤ c) (hcs : c ≤ s) :
    8 * s * (1 - s ^ 2) ≤ 8 * c * (1 - c ^ 2) := by
  have hQ : 0 ≤ s ^ 2 + s * c + c ^ 2 - 1 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 hc),
      mul_nonneg (sub_nonneg.2 hcs) (sub_nonneg.2 hc),
      mul_nonneg (sub_nonneg.2 hcs) (sub_nonneg.2 hcs)]
  nlinarith [mul_nonneg (sub_nonneg.2 hcs) hQ]

/-- 本模块内部：$0.94\le s\le 1$ 时 $8s(1-s^2)\le 1$。 -/
private theorem poly_high_le_one {s : ℝ} (h0 : (94 / 100 : ℝ) ≤ s) :
    8 * s * (1 - s ^ 2) ≤ 1 := by
  nlinarith [mul_nonneg (sub_nonneg.2 h0)
    (show (0 : ℝ) ≤ s ^ 2 + 94 / 100 * s - 1164 / 10000 by nlinarith)]

/-- 本模块内部：$\pi/2<v<3\pi/4$ 时 $\log P(\sin(3\pi/8))\le\log(8\sin(v/2)\cos^2(v/2))$。 -/
private theorem logP_mid_ge :
    ∀ v : ℝ, π / 2 < v → v < 3 * π / 4 →
      Real.log (8 * Real.sin (3 * π / 8) * (1 - Real.sin (3 * π / 8) ^ 2)) ≤
        Real.log (8 * Real.sin (v / 2) * Real.cos (v / 2) ^ 2) := by
  intro v h0 h1
  obtain ⟨hc1, _⟩ := sin_three_pi_div_eight_bounds
  obtain ⟨hP1, _⟩ := P_sin_three_pi_div_eight_bounds
  obtain ⟨hr1, _⟩ := sqrt_two_bounds
  have hpi := Real.pi_pos
  have hsc : Real.sin (v / 2) ≤ Real.sin (3 * π / 8) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hs7 : (7 / 10 : ℝ) ≤ Real.sin (v / 2) := by
    have h := Real.sin_le_sin_of_le_of_le_pi_div_two (x := π / 4) (y := v / 2)
      (by linarith) (by linarith) (by linarith)
    rw [Real.sin_pi_div_four] at h
    linarith
  rw [cos_sq_eq_one_sub_sin_sq]
  exact Real.log_le_log (by linarith) (poly_P_mono_dec hc1 hs7 hsc)

/-- 本模块内部：$3\pi/4<v<\pi$ 时 $\log(8\sin(v/2)\cos^2(v/2))\le\log P(\sin(3\pi/8))$。 -/
private theorem logP_high_le_s0 :
    ∀ v : ℝ, 3 * π / 4 < v → v < π →
      Real.log (8 * Real.sin (v / 2) * Real.cos (v / 2) ^ 2) ≤
        Real.log (8 * Real.sin (3 * π / 8) * (1 - Real.sin (3 * π / 8) ^ 2)) := by
  intro v h0 h1
  obtain ⟨hc1, _⟩ := sin_three_pi_div_eight_bounds
  obtain ⟨hP1, _⟩ := P_sin_three_pi_div_eight_bounds
  have hpi := Real.pi_pos
  have hcs : Real.sin (3 * π / 8) ≤ Real.sin (v / 2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hcos : 0 < Real.cos (v / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos2 : 0 < 1 - Real.sin (v / 2) ^ 2 := by
    have := pow_pos hcos 2
    linarith [cos_sq_eq_one_sub_sin_sq (v / 2)]
  have hs0 : 0 < Real.sin (v / 2) := by
    have := Real.sin_pos_of_pos_of_lt_pi (by linarith : (0 : ℝ) < v / 2) (by linarith)
    exact this
  rw [cos_sq_eq_one_sub_sin_sq]
  exact Real.log_le_log (mul_pos (mul_pos (by norm_num) hs0) hcos2)
    (poly_P_mono_inc hc1 hcs)

/-- 本模块内部：$5\pi/6<v<\pi$ 时 $\log(8\sin(v/2)\cos^2(v/2))\le 0$。 -/
private theorem logP_top_le_zero :
    ∀ v : ℝ, 5 * π / 6 < v → v < π →
      Real.log (8 * Real.sin (v / 2) * Real.cos (v / 2) ^ 2) ≤ 0 := by
  intro v h0 h1
  have hpi := Real.pi_pos
  have hπ := pi_lt_bound
  have hθ : Real.sin (v / 2) = Real.cos (π / 2 - v / 2) := (Real.cos_pi_div_two_sub _).symm
  have hcb : 1 - (π / 2 - v / 2) ^ 2 / 2 ≤ Real.cos (π / 2 - v / 2) :=
    Real.one_sub_sq_div_two_le_cos
  have hθ0 : 0 ≤ π / 2 - v / 2 := by linarith
  have hθ1 : π / 2 - v / 2 ≤ 3927 / 15000 := by linarith
  have hsq : (π / 2 - v / 2) ^ 2 ≤ (3927 / 15000) ^ 2 := by nlinarith
  have hs94 : (94 / 100 : ℝ) ≤ Real.sin (v / 2) := by
    rw [hθ]
    norm_num at hsq ⊢
    linarith
  have hcos : 0 < Real.cos (v / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos2 : 0 < 1 - Real.sin (v / 2) ^ 2 := by
    have := pow_pos hcos 2
    linarith [cos_sq_eq_one_sub_sin_sq (v / 2)]
  have hP0 : 0 ≤ 8 * Real.sin (v / 2) * (1 - Real.sin (v / 2) ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hcos2.le
  rw [cos_sq_eq_one_sub_sin_sq]
  exact Real.log_nonpos hP0 (poly_high_le_one hs94)

/-- 本模块内部：$\pi/2\le w\le\pi$ 时 $g(w)\le g(3\pi/4)+s_0\pi/12$，其中 $s_0$ 为 $g$ 在 $3\pi/4$ 处的斜率的上界。
要求 $s_0\ge0$，且 $[\pi/2,3\pi/4]$ 上 $\log(8\sin\cos^2)\ge s_0$、$[3\pi/4,\pi]$ 上 $\le s_0$。 -/
private theorem gFun_le_of_slope (s0 : ℝ) (hs0 : 0 ≤ s0)
    (hl : ∀ v : ℝ, π / 2 < v → v < 3 * π / 4 →
      s0 ≤ Real.log (8 * Real.sin (v / 2) * Real.cos (v / 2) ^ 2))
    (hh : ∀ v : ℝ, 3 * π / 4 < v → v < π →
      Real.log (8 * Real.sin (v / 2) * Real.cos (v / 2) ^ 2) ≤ s0)
    {w : ℝ} (hw1 : π / 2 ≤ w) (hw2 : w ≤ π) :
    gFun w ≤ gFun (3 * π / 4) + s0 * (π / 12) := by
  have hpi := Real.pi_pos
  have hM1 : MonotoneOn (fun v => gFun v - s0 * v) (Set.Icc (π / 2) (3 * π / 4)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (continuous_gFun.sub (continuous_const.mul continuous_id)).continuousOn
      (f' := fun v => Real.log (8 * Real.sin (v / 2) * Real.cos (v / 2) ^ 2) - s0 * 1) ?_ ?_
    · intro v hv
      rw [interior_Icc] at hv
      exact ((hasDerivAt_gFun (by linarith [hv.1]) (by linarith [hv.2])).sub
        ((hasDerivAt_id v).const_mul s0)).hasDerivWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      have := hl v hv.1 hv.2
      show 0 ≤ Real.log (8 * Real.sin (v / 2) * Real.cos (v / 2) ^ 2) - s0 * 1
      linarith
  have hM2 : AntitoneOn (fun v => gFun v - s0 * v) (Set.Icc (3 * π / 4) (5 * π / 6)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (continuous_gFun.sub (continuous_const.mul continuous_id)).continuousOn
      (f' := fun v => Real.log (8 * Real.sin (v / 2) * Real.cos (v / 2) ^ 2) - s0 * 1) ?_ ?_
    · intro v hv
      rw [interior_Icc] at hv
      exact ((hasDerivAt_gFun (by linarith [hv.1]) (by linarith [hv.2])).sub
        ((hasDerivAt_id v).const_mul s0)).hasDerivWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      have := hh v hv.1 (by linarith [hv.2])
      show Real.log (8 * Real.sin (v / 2) * Real.cos (v / 2) ^ 2) - s0 * 1 ≤ 0
      linarith
  have hM3 : AntitoneOn gFun (Set.Icc (5 * π / 6) π) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) continuous_gFun.continuousOn
      (f' := fun v => Real.log (8 * Real.sin (v / 2) * Real.cos (v / 2) ^ 2)) ?_ ?_
    · intro v hv
      rw [interior_Icc] at hv
      exact (hasDerivAt_gFun (by linarith [hv.1]) hv.2).hasDerivWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      exact logP_top_le_zero v hv.1 hv.2
  have key : ∀ v : ℝ, π / 2 ≤ v → v ≤ 5 * π / 6 →
      gFun v ≤ gFun (3 * π / 4) + s0 * (π / 12) := by
    intro v hv1 hv2
    have hk : gFun v - s0 * v ≤ gFun (3 * π / 4) - s0 * (3 * π / 4) := by
      rcases le_total v (3 * π / 4) with h | h
      · exact hM1 ⟨hv1, h⟩ ⟨by linarith, le_rfl⟩ h
      · exact hM2 ⟨le_rfl, by linarith⟩ ⟨h, hv2⟩ h
    have h5 := mul_le_mul_of_nonneg_left hv2 hs0
    linarith
  rcases le_total w (5 * π / 6) with h | h
  · exact key w hw1 h
  · have h1 := hM3 ⟨le_rfl, by linarith⟩ ⟨h, hw2⟩ h
    have h2 := key (5 * π / 6) (by linarith) le_rfl
    linarith

/-- $g(3\pi/4) = 2\Lambda(3\pi/8) + 2\Lambda(\pi/4)$（由 $\Lambda(3\pi/4) = -\Lambda(\pi/4)$）。 -/
private theorem gFun_three_pi_div_four :
    gFun (3 * π / 4) = 2 * lobachevsky (3 * π / 8) + 2 * lobachevsky (π / 4) := by
  have h34 : lobachevsky (3 * π / 4) = -lobachevsky (π / 4) := by
    rw [show 3 * π / 4 = -(π / 4) + π by ring, lobachevsky_add_pi, lobachevsky_neg]
  unfold gFun
  rw [show 3 * π / 4 / 2 = 3 * π / 8 by ring, h34]
  ring

/-- $\max_{[0,\pi]} g < 147/100$（原稿第 4 节第 284 至 292 行）。 -/
theorem gFun_lt_alt {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ π) : gFun w < 147 / 100 := by
  rcases le_total w (π / 2) with hw | hw
  · have hA := abs_lobachevsky_le (w / 2)
    have hB := lobachevsky_pi_div_six_lt_alt
    have hC := lobachevsky_nonneg h0 hw
    have hD : lobachevsky (w / 2) ≤ 51 / 100 := ((le_abs_self _).trans hA).trans hB.le
    unfold gFun
    linarith
  · obtain ⟨hs0a, hs0b⟩ := s0_bounds_aux
    have hB := gFun_le_of_slope _ hs0a logP_mid_ge logP_high_le_s0 hw h1
    rw [gFun_three_pi_div_four] at hB
    have hl := lobachevsky_three_pi_div_eight_lt_alt
    have hq := lobachevsky_pi_div_four_lt_alt
    have hπ := pi_lt_bound
    have hprod := mul_le_mul hs0b hπ.le Real.pi_pos.le (by norm_num)
    linarith

end LinearVolumeBound.Alt
