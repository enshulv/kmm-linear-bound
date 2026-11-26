module

public import LinearVolumeBound.Section5Interior
public import LinearVolumeBound.Section5NumericCore

/-!
# 第 5 节命题 5.1(2) 新边的数值引理（原稿第 402 至 409 行）

原稿第 404 至 409 行的表只给结论，没有给求值过程。这里给出 `Section5Strip.lean` 要用的数值界，
陈述里只出现 `Real.sin`、`Real.cos`、`lobachevsky`、`aConst`、`GFn`、`tauConst` 与有理数，不提 `edgeRatio`。

求值方法：$\sin w$、$\cos w$ 用 $e^{iw}$ 的 Taylor 多项式加 Mathlib 的余项界 `Complex.exp_bound'`；
$\cos\tau$、$\sin\tau$ 用 $\cos^2\tau=\tfrac12+\tfrac{\sqrt3}4$；$\Lambda$ 用 `LobachevskyEval.lean` 的展开式，
自变量大于 $\pi/2$ 时用 $\Lambda(\pi-z)=-\Lambda(z)$ 折回，含 $\pi$ 的自变量用 $\Lambda$ 的分段单调性夹在有理点之间。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Set Finset

/-! ### $\sin$、$\cos$ 的 Taylor 界 -/

/-- $e^{ix}$ 的 Taylor 多项式的前 $2N$ 项拆成实部 $\sum(-1)^kx^{2k}/(2k)!$ 与虚部 $\sum(-1)^kx^{2k+1}/(2k+1)!$。 -/
theorem s5n3_sum_exp_mul_I (x : ℝ) (N : ℕ) :
    ∑ m ∈ range (2 * N), ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) =
      ((∑ k ∈ range N, (-1) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ) : ℝ) : ℂ) +
        ((∑ k ∈ range N, (-1) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) : ℝ) : ℂ) *
          Complex.I := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, sum_range_succ]
    have h1 : ((x : ℂ) * Complex.I) ^ (2 * n) = ((-1) ^ n * x ^ (2 * n) : ℝ) := by
      rw [mul_pow, pow_mul Complex.I 2 n, Complex.I_sq]
      push_cast
      ring
    have h2 : ((x : ℂ) * Complex.I) ^ (2 * n + 1) =
        ((-1) ^ n * x ^ (2 * n + 1) : ℝ) * Complex.I := by
      rw [pow_succ, h1]
      push_cast
      ring
    rw [h1, h2]
    push_cast
    ring

/-- $\lvert x\rvert/(2N+1)\le1/2$ 时，$\cos x$、$\sin x$ 与各自前 $N$ 项 Taylor 和之差都不超过 $2\lvert x\rvert^{2N}/(2N)!$。 -/
theorem s5n3_cos_sin_taylor (x : ℝ) (N : ℕ) (hx : |x| / ((2 * N).succ : ℝ) ≤ 1 / 2) :
    |Real.cos x - ∑ k ∈ range N, (-1) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)| ≤
        |x| ^ (2 * N) / ((2 * N).factorial : ℝ) * 2 ∧
      |Real.sin x - ∑ k ∈ range N, (-1) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)| ≤
        |x| ^ (2 * N) / ((2 * N).factorial : ℝ) * 2 := by
  have hn : ‖(x : ℂ) * Complex.I‖ = |x| := by simp
  have h := Complex.exp_bound' (x := (x : ℂ) * Complex.I) (n := 2 * N) (by rw [hn]; exact hx)
  rw [s5n3_sum_exp_mul_I, hn, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
  set C := ∑ k ∈ range N, (-1) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)
  set S := ∑ k ∈ range N, (-1) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)
  have he : (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I - ((C : ℂ) + (S : ℂ) * Complex.I) =
      ((Real.cos x - C : ℝ) : ℂ) + ((Real.sin x - S : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he] at h
  have hab : ∀ a b : ℝ, |a| ≤ ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ∧
      |b| ≤ ‖(a : ℂ) + (b : ℂ) * Complex.I‖ := by
    intro a b
    have h1 := Complex.abs_re_le_norm ((a : ℂ) + (b : ℂ) * Complex.I)
    have h2 := Complex.abs_im_le_norm ((a : ℂ) + (b : ℂ) * Complex.I)
    have e1 : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by simp
    have e2 : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by simp
    rw [e1] at h1
    rw [e2] at h2
    exact ⟨h1, h2⟩
  exact ⟨(hab _ _).1.trans h, (hab _ _).2.trans h⟩

/-- 正有理点 $x\le5/2$ 处 $\cos x$、$\sin x$ 的界：取 $N=8$，误差不超过 $2x^{16}/16!<10^{-7}$。
陈述里的两个和由 `norm_num` 展开。 -/
theorem s5n3_cos_sin_eight {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 5 / 2) :
    |Real.cos x - ∑ k ∈ range 8, (-1) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)| ≤
        x ^ 16 / 20922789888000 * 2 ∧
      |Real.sin x - ∑ k ∈ range 8, (-1) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)| ≤
        x ^ 16 / 20922789888000 * 2 := by
  have h := s5n3_cos_sin_taylor x 8 (by rw [abs_of_pos h0]; norm_num; linarith)
  rw [abs_of_pos h0] at h
  have hf : ((2 * 8).factorial : ℝ) = 20922789888000 := by norm_num [Nat.factorial]
  rw [hf] at h
  exact h

/-! ### $\sin w$、$\cos w$ 在表中四个端点的值 -/

/-- $w=2.289$：$\sin w\approx0.7529890$，$\cos w\approx-0.6580331$。 -/
theorem s5n3_sin_cos_2289 :
    (752988 / 1000000 : ℝ) < Real.sin (2289 / 1000) ∧ Real.sin (2289 / 1000) < 752990 / 1000000 ∧
      -(658034 / 1000000 : ℝ) < Real.cos (2289 / 1000) ∧
        Real.cos (2289 / 1000) < -(658032 / 1000000) := by
  obtain ⟨hc, hs⟩ := s5n3_cos_sin_eight (x := 2289 / 1000) (by norm_num) (by norm_num)
  rw [abs_le] at hc hs
  norm_num [Finset.sum_range_succ, Nat.factorial] at hc hs
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hc.1, hc.2, hs.1, hs.2]

/-- $w=2.290$：$\sin w\approx0.7523306$，$\cos w\approx-0.6587858$。 -/
theorem s5n3_sin_cos_2290 :
    (752329 / 1000000 : ℝ) < Real.sin (2290 / 1000) ∧ Real.sin (2290 / 1000) < 752332 / 1000000 ∧
      -(658787 / 1000000 : ℝ) < Real.cos (2290 / 1000) ∧
        Real.cos (2290 / 1000) < -(658784 / 1000000) := by
  obtain ⟨hc, hs⟩ := s5n3_cos_sin_eight (x := 2290 / 1000) (by norm_num) (by norm_num)
  rw [abs_le] at hc hs
  norm_num [Finset.sum_range_succ, Nat.factorial] at hc hs
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hc.1, hc.2, hs.1, hs.2]

/-- $w=2.365$：$\sin w\approx0.7008530$，$\cos w\approx-0.7133057$。 -/
theorem s5n3_sin_cos_2365 :
    (700852 / 1000000 : ℝ) < Real.sin (2365 / 1000) ∧ Real.sin (2365 / 1000) < 700854 / 1000000 ∧
      -(713307 / 1000000 : ℝ) < Real.cos (2365 / 1000) ∧
        Real.cos (2365 / 1000) < -(713304 / 1000000) := by
  obtain ⟨hc, hs⟩ := s5n3_cos_sin_eight (x := 2365 / 1000) (by norm_num) (by norm_num)
  rw [abs_le] at hc hs
  norm_num [Finset.sum_range_succ, Nat.factorial] at hc hs
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hc.1, hc.2, hs.1, hs.2]

/-- $w=2.367$：$\sin w\approx0.6994250$，$\cos w\approx-0.7147060$。 -/
theorem s5n3_sin_cos_2367 :
    (699424 / 1000000 : ℝ) < Real.sin (2367 / 1000) ∧ Real.sin (2367 / 1000) < 699426 / 1000000 ∧
      -(714707 / 1000000 : ℝ) < Real.cos (2367 / 1000) ∧
        Real.cos (2367 / 1000) < -(714705 / 1000000) := by
  obtain ⟨hc, hs⟩ := s5n3_cos_sin_eight (x := 2367 / 1000) (by norm_num) (by norm_num)
  rw [abs_le] at hc hs
  norm_num [Finset.sum_range_succ, Nat.factorial] at hc hs
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hc.1, hc.2, hs.1, hs.2]

/-! ### $\tau=\pi/12$ 的三角函数值 -/

/-- $1.7320508<\sqrt3<1.7320509$。 -/
theorem s5n3_sqrt_three_bounds :
    (17320508 / 10000000 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 17320509 / 10000000 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- $\cos^2\tau=\tfrac12+\tfrac{\sqrt3}4$（半角公式，$2\tau=\pi/6$）。 -/
theorem s5n3_cos_tau_sq : Real.cos tauConst ^ 2 = 1 / 2 + Real.sqrt 3 / 4 := by
  rw [Real.cos_sq, show 2 * tauConst = π / 6 by unfold tauConst; ring, Real.cos_pi_div_six]
  ring

/-- $0.9659258<\cos\tau<0.9659259$，$0.2588190<\sin\tau<0.2588191$（真值 $0.96592583$、$0.25881905$）。 -/
theorem s5n3_cos_sin_tau_bounds :
    (9659258 / 10000000 : ℝ) < Real.cos tauConst ∧ Real.cos tauConst < 9659259 / 10000000 ∧
      (2588190 / 10000000 : ℝ) < Real.sin tauConst ∧ Real.sin tauConst < 2588191 / 10000000 := by
  have h3 := s5n3_sqrt_three_bounds
  have hc2 := s5n3_cos_tau_sq
  have hs2 : Real.sin tauConst ^ 2 = 1 / 2 - Real.sqrt 3 / 4 := by
    rw [Real.sin_sq, hc2]
    ring
  have hc0 : 0 < Real.cos tauConst := by
    apply Real.cos_pos_of_mem_Ioo
    unfold tauConst
    constructor <;> linarith [Real.pi_pos]
  have hs0 : 0 < Real.sin tauConst := by
    apply Real.sin_pos_of_pos_of_lt_pi <;> unfold tauConst <;> linarith [Real.pi_pos]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact lt_of_pow_lt_pow_left₀ 2 hc0.le (by rw [hc2]; norm_num; linarith)
  · exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [hc2]; norm_num; linarith)
  · exact lt_of_pow_lt_pow_left₀ 2 hs0.le (by rw [hs2]; norm_num; linarith)
  · exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [hs2]; norm_num; linarith)

/-- $3.7320490<\cot\tau<3.7320520$（真值 $2+\sqrt3\approx3.7320508$）。 -/
theorem s5n3_cot_tau_bounds :
    (37320490 / 10000000 : ℝ) < Real.cot tauConst ∧ Real.cot tauConst < 37320520 / 10000000 := by
  obtain ⟨hc1, hc2, hs1, hs2⟩ := s5n3_cos_sin_tau_bounds
  have hs0 : 0 < Real.sin tauConst := by linarith
  rw [Real.cot_eq_cos_div_sin]
  constructor
  · rw [lt_div_iff₀ hs0]
    nlinarith
  · rw [div_lt_iff₀ hs0]
    nlinarith

/-- $\sin(w+\tau)=\sin w\cos\tau+\cos w\sin\tau$ 的区间：$\sin w\in(p_s,q_s)$、$\cos w\in(p_c,q_c)$，$p_s>0>q_c$。 -/
theorem s5n3_sin_add_tau_bounds {w ps qs pc qc : ℝ} (hps : 0 < ps) (hs1 : ps < Real.sin w)
    (hs2 : Real.sin w < qs) (hc1 : pc < Real.cos w) (hc2 : Real.cos w < qc) (hqc : qc < 0) :
    ps * (9659258 / 10000000) + pc * (2588191 / 10000000) < Real.sin (w + tauConst) ∧
      Real.sin (w + tauConst) < qs * (9659259 / 10000000) + qc * (2588190 / 10000000) := by
  obtain ⟨ht1, ht2, ht3, ht4⟩ := s5n3_cos_sin_tau_bounds
  rw [Real.sin_add]
  constructor
  · nlinarith [mul_pos (sub_pos.mpr hs1) (show (0 : ℝ) < Real.cos tauConst by linarith),
      mul_pos hps (sub_pos.mpr ht1),
      mul_pos (sub_pos.mpr hc1) (show (0 : ℝ) < Real.sin tauConst by linarith),
      mul_pos (show (0 : ℝ) < -pc by linarith) (sub_pos.mpr ht4)]
  · nlinarith [mul_pos (sub_pos.mpr hs2) (show (0 : ℝ) < Real.cos tauConst by linarith),
      mul_pos (show (0 : ℝ) < qs by linarith) (sub_pos.mpr ht2),
      mul_pos (sub_pos.mpr hc2) (show (0 : ℝ) < Real.sin tauConst by linarith),
      mul_pos (show (0 : ℝ) < -qc by linarith) (sub_pos.mpr ht3)]

/-! ### 新边驻点方程在表中端点的符号（第 404 至 409 行） -/

/-- $1.21409628<a<1.21409629$。 -/
theorem s5n3_aConst_bounds :
    (121409628 / 100000000 : ℝ) < aConst ∧ aConst < 121409629 / 100000000 := by
  unfold aConst uConst
  exact s5c_exp_u_bounds

/-- $t=\tau$ 的新边，$v=2.289$：$2a\sin^2(v+\tau)/\sin v\approx1.000544>1$。 -/
theorem s5n3_edge_t_left :
    1 < 2 * aConst * Real.sin (2289 / 1000 + tauConst) ^ 2 / Real.sin (2289 / 1000) := by
  obtain ⟨hs1, hs2, hc1, hc2⟩ := s5n3_sin_cos_2289
  obtain ⟨hS1, -⟩ := s5n3_sin_add_tau_bounds (by norm_num) hs1 hs2 hc1 hc2 (by norm_num)
  obtain ⟨ha1, -⟩ := s5n3_aConst_bounds
  have hw0 : 0 < Real.sin (2289 / 1000) := by linarith
  rw [one_lt_div hw0]
  norm_num at hS1
  have hS2 : (5570187 / 10000000 : ℝ) ^ 2 < Real.sin (2289 / 1000 + tauConst) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
  nlinarith

/-- $t=\tau$ 的新边，$v=2.290$：$2a\sin^2(v+\tau)/\sin v\approx0.998434<1$。 -/
theorem s5n3_edge_t_right :
    2 * aConst * Real.sin (2290 / 1000 + tauConst) ^ 2 / Real.sin (2290 / 1000) < 1 := by
  obtain ⟨hs1, hs2, hc1, hc2⟩ := s5n3_sin_cos_2290
  obtain ⟨hS0, hS1⟩ := s5n3_sin_add_tau_bounds (by norm_num) hs1 hs2 hc1 hc2 (by norm_num)
  obtain ⟨-, ha2⟩ := s5n3_aConst_bounds
  have hw0 : 0 < Real.sin (2290 / 1000) := by linarith
  rw [div_lt_one hw0]
  norm_num at hS0 hS1
  have hS2 : Real.sin (2290 / 1000 + tauConst) ^ 2 < (5561912 / 10000000 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
  nlinarith

/-- $s=\tau$ 的新边，$v=2.365$：$4a^2\lvert\sin(\tau+v)\rvert^3/\sin v\approx1.004093>1$。 -/
theorem s5n3_edge_s_left :
    1 < 4 * aConst ^ 2 * |Real.sin (tauConst + 2365 / 1000)| ^ 3 / Real.sin (2365 / 1000) := by
  obtain ⟨hs1, hs2, hc1, hc2⟩ := s5n3_sin_cos_2365
  obtain ⟨hS1, -⟩ := s5n3_sin_add_tau_bounds (by norm_num) hs1 hs2 hc1 hc2 (by norm_num)
  obtain ⟨ha1, -⟩ := s5n3_aConst_bounds
  have hw0 : 0 < Real.sin (2365 / 1000) := by linarith
  rw [one_lt_div hw0, add_comm tauConst]
  norm_num at hS1
  rw [abs_of_pos (by linarith)]
  have hS3 : (4923535 / 10000000 : ℝ) ^ 3 < Real.sin (2365 / 1000 + tauConst) ^ 3 :=
    pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
  have ha2 : (121409628 / 100000000 : ℝ) ^ 2 < aConst ^ 2 :=
    pow_lt_pow_left₀ ha1 (by norm_num) (by norm_num)
  nlinarith

/-- $s=\tau$ 的新边，$v=2.367$：$4a^2\lvert\sin(\tau+v)\rvert^3/\sin v\approx0.995503<1$。 -/
theorem s5n3_edge_s_right :
    4 * aConst ^ 2 * |Real.sin (tauConst + 2367 / 1000)| ^ 3 / Real.sin (2367 / 1000) < 1 := by
  obtain ⟨hs1, hs2, hc1, hc2⟩ := s5n3_sin_cos_2367
  obtain ⟨hS0, hS1⟩ := s5n3_sin_add_tau_bounds (by norm_num) hs1 hs2 hc1 hc2 (by norm_num)
  obtain ⟨ha0, ha1⟩ := s5n3_aConst_bounds
  have hw0 : 0 < Real.sin (2367 / 1000) := by linarith
  rw [div_lt_one hw0, add_comm tauConst]
  norm_num at hS0 hS1
  rw [abs_of_pos (by linarith)]
  have hS3 : Real.sin (2367 / 1000 + tauConst) ^ 3 < (4906145 / 10000000 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
  have ha2 : aConst ^ 2 < (121409629 / 100000000 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ ha1 (by linarith) (by norm_num)
  have hS0' : 0 < Real.sin (2367 / 1000 + tauConst) ^ 3 := pow_pos (by linarith) 3
  nlinarith


/-! ### $\Lambda$ 在新边求值用到的有理点 -/

/-- $0.43253<\Lambda(0.8526)<0.43254$（真值约 $0.4325323$）。 -/
theorem s5n3_lobachevsky_08526 :
    (43253 / 100000 : ℝ) < lobachevsky (8526 / 10000) ∧ lobachevsky (8526 / 10000) < 43254 / 100000 := by
  have ha := s5a_pi_gt
  have hθ0 : (0 : ℝ) < 8526 / 10000 := by norm_num
  have hlow := lobPartial_le_lobachevsky 9 hθ0 (by linarith)
  have hup := lobachevsky_le_lobPartial_add 9 hθ0 (by linarith)
  have hR := s5c_rem_le 9 hθ0.le
  have hsplit : Real.log (2 * (8526 / 10000)) = Real.log 2 + Real.log (8526 / 10000) :=
    Real.log_mul (by norm_num) (by norm_num)
  rw [s5c_lobPartial_nine, hsplit] at hlow hup
  have h1 := s5a_series_le_log (y := (8526 / 10000 : ℝ)) 10 (by norm_num [abs_lt])
  have h2 := s5a_log_le_series (y := (8526 / 10000 : ℝ)) 10 (by norm_num [abs_lt])
  rw [abs_of_pos (by norm_num)] at h1 h2
  norm_num [Finset.sum_range_succ] at h1 h2
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  norm_num at hR hlow hup ⊢
  constructor <;> linarith

/-- $0.43218<\Lambda(0.2618)<0.43220$（真值约 $0.4321900$）。 -/
theorem s5n3_lobachevsky_02618 :
    (43218 / 100000 : ℝ) < lobachevsky (2618 / 10000) ∧ lobachevsky (2618 / 10000) < 43220 / 100000 := by
  have ha := s5a_pi_gt
  have hθ0 : (0 : ℝ) < 2618 / 10000 := by norm_num
  have hlow := lobPartial_le_lobachevsky 9 hθ0 (by linarith)
  have hup := lobachevsky_le_lobPartial_add 9 hθ0 (by linarith)
  have hR := s5c_rem_le 9 hθ0.le
  have hsplit : Real.log (2 * (2618 / 10000)) = Real.log (10472 / 10000) - Real.log 2 := by
    rw [show (2 : ℝ) * (2618 / 10000) = 10472 / 10000 / 2 by norm_num, Real.log_div (by norm_num) (by norm_num)]
  rw [s5c_lobPartial_nine, hsplit] at hlow hup
  have h1 := s5a_series_le_log (y := (10472 / 10000 : ℝ)) 6 (by norm_num [abs_lt])
  have h2 := s5a_log_le_series (y := (10472 / 10000 : ℝ)) 6 (by norm_num [abs_lt])
  rw [abs_of_neg (by norm_num)] at h1 h2
  norm_num [Finset.sum_range_succ] at h1 h2
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  norm_num at hR hlow hup ⊢
  constructor <;> linarith

/-- $0.50386<\Lambda(0.5897)<0.50388$（真值约 $0.5038691$）。 -/
theorem s5n3_lobachevsky_05897 :
    (50386 / 100000 : ℝ) < lobachevsky (5897 / 10000) ∧ lobachevsky (5897 / 10000) < 50388 / 100000 := by
  have ha := s5a_pi_gt
  have hθ0 : (0 : ℝ) < 5897 / 10000 := by norm_num
  have hlow := lobPartial_le_lobachevsky 9 hθ0 (by linarith)
  have hup := lobachevsky_le_lobPartial_add 9 hθ0 (by linarith)
  have hR := s5c_rem_le 9 hθ0.le
  rw [s5c_lobPartial_nine] at hlow hup
  have h1 := s5a_series_le_log (y := (2 * (5897 / 10000) : ℝ)) 12 (by norm_num [abs_lt])
  have h2 := s5a_log_le_series (y := (2 * (5897 / 10000) : ℝ)) 12 (by norm_num [abs_lt])
  rw [abs_of_neg (by norm_num)] at h1 h2
  norm_num [Finset.sum_range_succ] at h1 h2
  norm_num at hR hlow hup ⊢
  constructor <;> linarith

/-- $0.46099<\Lambda(0.7766)<0.46100$（真值约 $0.4609931$）。 -/
theorem s5n3_lobachevsky_07766 :
    (46099 / 100000 : ℝ) < lobachevsky (7766 / 10000) ∧ lobachevsky (7766 / 10000) < 46100 / 100000 := by
  have ha := s5a_pi_gt
  have hθ0 : (0 : ℝ) < 7766 / 10000 := by norm_num
  have hlow := lobPartial_le_lobachevsky 9 hθ0 (by linarith)
  have hup := lobachevsky_le_lobPartial_add 9 hθ0 (by linarith)
  have hR := s5c_rem_le 9 hθ0.le
  have hsplit : Real.log (2 * (7766 / 10000)) = Real.log 2 + Real.log (7766 / 10000) :=
    Real.log_mul (by norm_num) (by norm_num)
  rw [s5c_lobPartial_nine, hsplit] at hlow hup
  have h1 := s5a_series_le_log (y := (7766 / 10000 : ℝ)) 12 (by norm_num [abs_lt])
  have h2 := s5a_log_le_series (y := (7766 / 10000 : ℝ)) 12 (by norm_num [abs_lt])
  rw [abs_of_pos (by norm_num)] at h1 h2
  norm_num [Finset.sum_range_succ] at h1 h2
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  norm_num at hR hlow hup ⊢
  constructor <;> linarith

/-- $0.50740<\Lambda(0.5149)<0.50741$（真值约 $0.5074048$）。 -/
theorem s5n3_lobachevsky_05149 :
    (50740 / 100000 : ℝ) < lobachevsky (5149 / 10000) ∧ lobachevsky (5149 / 10000) < 50741 / 100000 := by
  have ha := s5a_pi_gt
  have hθ0 : (0 : ℝ) < 5149 / 10000 := by norm_num
  have hlow := lobPartial_le_lobachevsky 9 hθ0 (by linarith)
  have hup := lobachevsky_le_lobPartial_add 9 hθ0 (by linarith)
  have hR := s5c_rem_le 9 hθ0.le
  rw [s5c_lobPartial_nine] at hlow hup
  have h1 := s5a_series_le_log (y := (2 * (5149 / 10000) : ℝ)) 8 (by norm_num [abs_lt])
  have h2 := s5a_log_le_series (y := (2 * (5149 / 10000) : ℝ)) 8 (by norm_num [abs_lt])
  rw [abs_of_neg (by norm_num)] at h1 h2
  norm_num [Finset.sum_range_succ] at h1 h2
  norm_num at hR hlow hup ⊢
  constructor <;> linarith

/-! ### 新边内部极大值（第 404 至 409 行表的第三列） -/

/-- $\Lambda(\pi/12)<0.43220$：$\pi/12<0.2618\le\pi/6$，$\Lambda$ 在 $[0,\pi/6]$ 上递增。 -/
theorem s5n3_lobachevsky_tau_lt : lobachevsky tauConst < 43220 / 100000 := by
  have ha := s5a_pi_gt
  have hb := s5a_pi_lt
  have hle := lobachevsky_monotoneOn (a := tauConst) (b := 2618 / 10000)
    ⟨by unfold tauConst; linarith, by unfold tauConst; linarith⟩ ⟨by norm_num, by linarith⟩
    (by unfold tauConst; linarith)
  linarith [s5n3_lobachevsky_02618.2]

/-- $v\in(2.289,2.290)$ 时 $G(v,\tau)<2.2977$（真值在 $v\approx2.289258$ 处约 $2.29623$）。
$\Lambda(v)=-\Lambda(\pi-v)$、$\Lambda(v+\tau)=-\Lambda(11\pi/12-v)$，两个折回点都在 $\Lambda$ 的递减区间 $[\pi/6,5\pi/6]$ 内。 -/
theorem s5n3_GFn_edge_t_lt {v : ℝ} (hv : v ∈ Ioo (2289 / 1000 : ℝ) (2290 / 1000)) :
    GFn v tauConst < 22977 / 10000 := by
  have ha := s5a_pi_gt
  have hb := s5a_pi_lt
  obtain ⟨hv1, hv2⟩ := hv
  have e1 : lobachevsky v = -lobachevsky (π - v) := by rw [lobachevsky_pi_sub_neg, neg_neg]
  have e2 : lobachevsky (v + tauConst) = -lobachevsky (11 * π / 12 - v) := by
    rw [show 11 * π / 12 - v = π - (v + tauConst) by unfold tauConst; ring,
      lobachevsky_pi_sub_neg, neg_neg]
  have hA := lobachevsky_antitoneOn (a := π - v) (b := 8526 / 10000)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hB := lobachevsky_antitoneOn (a := 5897 / 10000) (b := 11 * π / 12 - v)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hL1 := s5n3_lobachevsky_08526.1
  have hL2 := s5n3_lobachevsky_05897.2
  have hL3 := s5n3_lobachevsky_tau_lt
  unfold GFn
  rw [e1, e2]
  unfold uConst tauConst at *
  nlinarith

/-- $v\in(2.365,2.367)$ 时 $G(\tau,v)<3.5799$（真值在 $v\approx2.365952$ 处约 $3.57820$）。
$\Lambda(v)=-\Lambda(\pi-v)$，$\pi-v$ 在递减区间 $[\pi/6,5\pi/6]$ 内；$\Lambda(\tau+v)=-\Lambda(11\pi/12-v)$，
$11\pi/12-v$ 在递增区间 $[0,\pi/6]$ 内。 -/
theorem s5n3_GFn_edge_s_lt {v : ℝ} (hv : v ∈ Ioo (2365 / 1000 : ℝ) (2367 / 1000)) :
    GFn tauConst v < 35799 / 10000 := by
  have ha := s5a_pi_gt
  have hb := s5a_pi_lt
  obtain ⟨hv1, hv2⟩ := hv
  have e1 : lobachevsky v = -lobachevsky (π - v) := by rw [lobachevsky_pi_sub_neg, neg_neg]
  have e2 : lobachevsky (tauConst + v) = -lobachevsky (11 * π / 12 - v) := by
    rw [show 11 * π / 12 - v = π - (tauConst + v) by unfold tauConst; ring,
      lobachevsky_pi_sub_neg, neg_neg]
  have hA := lobachevsky_antitoneOn (a := π - v) (b := 7766 / 10000)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hB := lobachevsky_monotoneOn (a := 11 * π / 12 - v) (b := 5149 / 10000)
    ⟨by linarith, by linarith⟩ ⟨by norm_num, by linarith⟩ (by linarith)
  have hL1 := s5n3_lobachevsky_07766.1
  have hL2 := s5n3_lobachevsky_05149.2
  have hL3 := s5n3_lobachevsky_tau_lt
  unfold GFn
  rw [e1, e2]
  unfold uConst tauConst at *
  nlinarith

end LinearVolumeBound
