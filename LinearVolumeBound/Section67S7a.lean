module

public import LinearVolumeBound.Section5NumericCore

/-!
# 第 7 节（一）用到的通用求值引理

`Section7Poly.lean` 的三个 $F_{3/4}$ 锚点要用 $\Lambda_{3/4}$ 的数值。$\Lambda_\rho$ 按定义是级数
$\frac12\sum_{n\ge1}\rho^n\sin(2nx)/n^2$（`lobachevskyRho`），这里取前 $N$ 项加余项界求值：

1. `s7a_abs_lobachevskyRho_sub_partial_le`：余项界 $\rho^{N+1}/(2(N+1)^2(1-\rho))$。
2. $x=\pi/6$、$\pi/4$ 时每项的 $\sin$ 是精确值（`s7a_sin_nat_mul_pi_div_three`、`s7a_sin_nat_mul_pi_div_two`）。
3. $x$ 为有理数时，$\sin(2nx)$ 先减去 $\pi/2$ 的整数倍，再用九次 Taylor 多项式求值（`s7a_sin_approx`），
   $\pi$ 用 `s5a_pi_gt`、`s5a_pi_lt` 的八位小数夹住。

这些引理只涉及 `lobachevskyRho`、`Real.sin`、`Real.cos` 与有理数，不依赖第 7 节的定义。
-/

@[expose] public section

namespace LinearVolumeBound

open Real

/-- $\Lambda_\rho$ 与前 $N$ 项部分和之差不超过 $\rho^{N+1}/(2(N+1)^2(1-\rho))$（余项逐项被 $\rho^{n}/(N+1)^2$ 控制，再求几何级数）。 -/
theorem s7a_abs_lobachevskyRho_sub_partial_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (N : ℕ) (x : ℝ) :
    |lobachevskyRho ρ x - 1 / 2 * ∑ n ∈ Finset.range N,
        ρ ^ (n + 1) * Real.sin (2 * ((n : ℝ) + 1) * x) / ((n : ℝ) + 1) ^ 2| ≤
      ρ ^ (N + 1) / (2 * (((N : ℝ) + 1) ^ 2 * (1 - ρ))) := by
  set f : ℕ → ℝ := fun n => ρ ^ (n + 1) * Real.sin (2 * ((n : ℝ) + 1) * x) / ((n : ℝ) + 1) ^ 2 with hf
  have hN : (0 : ℝ) < ((N : ℝ) + 1) ^ 2 := by positivity
  have h1ρ : 0 < 1 - ρ := by linarith
  -- 余项第 $i$ 项：$\lvert f(i+N)\rvert\le\rho^{i+N+1}/(N+1)^2$
  have hb : ∀ i : ℕ, ‖f (i + N)‖ ≤ ρ ^ (N + 1) / ((N : ℝ) + 1) ^ 2 * ρ ^ i := by
    intro i
    have hp : 0 ≤ ρ ^ (i + N + 1) := pow_nonneg h0 _
    have hs : |Real.sin (2 * (((i + N : ℕ) : ℝ) + 1) * x)| ≤ 1 := Real.abs_sin_le_one _
    have hle : ((N : ℝ) + 1) ^ 2 ≤ (((i + N : ℕ) : ℝ) + 1) ^ 2 := by
      have : (N : ℝ) ≤ ((i + N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N i
      gcongr
    simp only [hf, Real.norm_eq_abs]
    rw [abs_div, abs_mul, abs_of_nonneg hp,
      abs_of_pos (by positivity : (0 : ℝ) < (((i + N : ℕ) : ℝ) + 1) ^ 2)]
    calc ρ ^ (i + N + 1) * |Real.sin (2 * (((i + N : ℕ) : ℝ) + 1) * x)| / (((i + N : ℕ) : ℝ) + 1) ^ 2
        ≤ ρ ^ (i + N + 1) / ((N : ℝ) + 1) ^ 2 := by
          gcongr
          · nlinarith
      _ = ρ ^ (N + 1) / ((N : ℝ) + 1) ^ 2 * ρ ^ i := by
          rw [show i + N + 1 = (N + 1) + i by ring, pow_add]
          ring
  have hgeo : Summable (fun i : ℕ => ρ ^ (N + 1) / ((N : ℝ) + 1) ^ 2 * ρ ^ i) :=
    (summable_geometric_of_lt_one h0 h1).mul_left _
  have hnorm : Summable (fun i : ℕ => ‖f (i + N)‖) :=
    Summable.of_nonneg_of_le (fun i => norm_nonneg _) hb hgeo
  have hsum : Summable f := (summable_nat_add_iff N).1 hnorm.of_norm
  have hsplit := hsum.sum_add_tsum_nat_add N
  have htail : ‖∑' i, f (i + N)‖ ≤ ρ ^ (N + 1) / (((N : ℝ) + 1) ^ 2 * (1 - ρ)) := by
    refine (norm_tsum_le_tsum_norm hnorm).trans ((Summable.tsum_le_tsum hb hnorm hgeo).trans (le_of_eq ?_))
    rw [tsum_mul_left, tsum_geometric_of_lt_one h0 h1]
    field_simp
  have hval : lobachevskyRho ρ x = 1 / 2 * ∑' n, f n := rfl
  rw [hval, ← hsplit, mul_add, add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    ← Real.norm_eq_abs]
  calc 1 / 2 * ‖∑' i, f (i + N)‖ ≤ 1 / 2 * (ρ ^ (N + 1) / (((N : ℝ) + 1) ^ 2 * (1 - ρ))) := by gcongr
    _ = ρ ^ (N + 1) / (2 * (((N : ℝ) + 1) ^ 2 * (1 - ρ))) := by
      field_simp

/-- $\sin(k\pi/3)$ 按 $k\bmod6$ 取 $0,\frac{\sqrt3}2,\frac{\sqrt3}2,0,-\frac{\sqrt3}2,-\frac{\sqrt3}2$。 -/
theorem s7a_sin_nat_mul_pi_div_three (k : ℕ) :
    Real.sin (k * (π / 3)) =
      [0, √3 / 2, √3 / 2, 0, -(√3 / 2), -(√3 / 2)].getD (k % 6) 0 := by
  have hk : (k : ℝ) = 6 * ((k / 6 : ℕ) : ℝ) + ((k % 6 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod k 6).symm
  have harg : (k : ℝ) * (π / 3) = ((k % 6 : ℕ) : ℝ) * (π / 3) + ((k / 6 : ℕ) : ℝ) * (2 * π) := by
    rw [hk]
    ring
  rw [harg, Real.sin_add_nat_mul_two_pi]
  have hr : k % 6 < 6 := Nat.mod_lt _ (by norm_num)
  generalize k % 6 = r at hr ⊢
  have h2 : Real.sin (2 * (π / 3)) = √3 / 2 := by
    rw [show 2 * (π / 3) = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  interval_cases r
  · simp
  · simp [Real.sin_pi_div_three]
  · simpa using h2
  · simp [show (3 : ℝ) * (π / 3) = π by ring]
  · rw [show ((4 : ℕ) : ℝ) * (π / 3) = π / 3 + π by push_cast; ring, Real.sin_add_pi,
      Real.sin_pi_div_three]
    simp
  · rw [show ((5 : ℕ) : ℝ) * (π / 3) = 2 * (π / 3) + π by push_cast; ring, Real.sin_add_pi, h2]
    simp

/-- $\sin(k\pi/2)$ 按 $k\bmod4$ 取 $0,1,0,-1$。 -/
theorem s7a_sin_nat_mul_pi_div_two (k : ℕ) :
    Real.sin (k * (π / 2)) = [0, 1, 0, -1].getD (k % 4) 0 := by
  have hk : (k : ℝ) = 4 * ((k / 4 : ℕ) : ℝ) + ((k % 4 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod k 4).symm
  have harg : (k : ℝ) * (π / 2) = ((k % 4 : ℕ) : ℝ) * (π / 2) + ((k / 4 : ℕ) : ℝ) * (2 * π) := by
    rw [hk]
    ring
  rw [harg, Real.sin_add_nat_mul_two_pi]
  have hr : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize k % 4 = r at hr ⊢
  interval_cases r
  · simp
  · simp
  · simp [show (2 : ℝ) * (π / 2) = π by ring]
  · rw [show ((3 : ℕ) : ℝ) * (π / 2) = π / 2 + π by push_cast; ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
    simp

/-- $\lvert q\rvert\le1$ 时 $\sin q$、$\cos q$ 与九次、八次 Taylor 多项式之差不超过 $\lvert q\rvert^{10}\cdot11/(10!\cdot10)$
（Mathlib `Complex.exp_bound` 取 $x=qi$ 的虚部与实部）。 -/
theorem s7a_sin_cos_taylor {q : ℝ} (hq : |q| ≤ 1) :
    |Real.sin q - (q - q ^ 3 / 6 + q ^ 5 / 120 - q ^ 7 / 5040 + q ^ 9 / 362880)| ≤
        |q| ^ 10 * (11 / 36288000) ∧
      |Real.cos q - (1 - q ^ 2 / 2 + q ^ 4 / 24 - q ^ 6 / 720 + q ^ 8 / 40320)| ≤
        |q| ^ 10 * (11 / 36288000) := by
  have hx : ‖(q : ℂ) * Complex.I‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hq
  have h := Complex.exp_bound hx (n := 10) (by norm_num)
  have hS : ∑ m ∈ Finset.range 10, ((q : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) =
      ((1 - q ^ 2 / 2 + q ^ 4 / 24 - q ^ 6 / 720 + q ^ 8 / 40320 : ℝ) : ℂ) +
        ((q - q ^ 3 / 6 + q ^ 5 / 120 - q ^ 7 / 5040 + q ^ 9 / 362880 : ℝ) : ℂ) * Complex.I := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    linear_combination (Complex.I ^ 7 * (q : ℂ) ^ 9 / 362880 + Complex.I ^ 6 * (q : ℂ) ^ 8 / 40320 +
      Complex.I ^ 5 * (-(q : ℂ) ^ 9 / 362880 + (q : ℂ) ^ 7 / 5040) +
      Complex.I ^ 4 * (-(q : ℂ) ^ 8 / 40320 + (q : ℂ) ^ 6 / 720) +
      Complex.I ^ 3 * ((q : ℂ) ^ 9 / 362880 - (q : ℂ) ^ 7 / 5040 + (q : ℂ) ^ 5 / 120) +
      Complex.I ^ 2 * ((q : ℂ) ^ 8 / 40320 - (q : ℂ) ^ 6 / 720 + (q : ℂ) ^ 4 / 24) +
      Complex.I * (-(q : ℂ) ^ 9 / 362880 + (q : ℂ) ^ 7 / 5040 - (q : ℂ) ^ 5 / 120 + (q : ℂ) ^ 3 / 6) -
      (q : ℂ) ^ 8 / 40320 + (q : ℂ) ^ 6 / 720 - (q : ℂ) ^ 4 / 24 + (q : ℂ) ^ 2 / 2) * Complex.I_sq
  have hn : ‖(q : ℂ) * Complex.I‖ = |q| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hS, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hn] at h
  have hc : (11 : ℝ) / 36288000 = ((Nat.succ 10 : ℕ) : ℝ) * (((Nat.factorial 10 : ℕ) : ℝ) * ((10 : ℕ) : ℝ))⁻¹ := by
    norm_num [Nat.factorial]
  rw [← hc] at h
  set z : ℂ := ((Real.cos q : ℝ) : ℂ) + ((Real.sin q : ℝ) : ℂ) * Complex.I -
    (((1 - q ^ 2 / 2 + q ^ 4 / 24 - q ^ 6 / 720 + q ^ 8 / 40320 : ℝ) : ℂ) +
      ((q - q ^ 3 / 6 + q ^ 5 / 120 - q ^ 7 / 5040 + q ^ 9 / 362880 : ℝ) : ℂ) * Complex.I) with hz
  have hre : z.re = Real.cos q - (1 - q ^ 2 / 2 + q ^ 4 / 24 - q ^ 6 / 720 + q ^ 8 / 40320) := by
    rw [hz]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have him : z.im = Real.sin q - (q - q ^ 3 / 6 + q ^ 5 / 120 - q ^ 7 / 5040 + q ^ 9 / 362880) := by
    rw [hz]
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  refine ⟨?_, ?_⟩
  · rw [← him]
    exact (Complex.abs_im_le_norm z).trans h
  · rw [← hre]
    exact (Complex.abs_re_le_norm z).trans h

/-- $\cos(k\pi/2)$ 按 $k\bmod4$ 取 $1,0,-1,0$。 -/
theorem s7a_cos_nat_mul_pi_div_two (k : ℕ) :
    Real.cos (k * (π / 2)) = [1, 0, -1, 0].getD (k % 4) 0 := by
  have hk : (k : ℝ) = 4 * ((k / 4 : ℕ) : ℝ) + ((k % 4 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod k 4).symm
  have harg : (k : ℝ) * (π / 2) = ((k % 4 : ℕ) : ℝ) * (π / 2) + ((k / 4 : ℕ) : ℝ) * (2 * π) := by
    rw [hk]
    ring
  rw [harg, Real.cos_add_nat_mul_two_pi]
  have hr : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize k % 4 = r at hr ⊢
  interval_cases r
  · simp
  · simp
  · simp [show (2 : ℝ) * (π / 2) = π by ring]
  · rw [show ((3 : ℕ) : ℝ) * (π / 2) = π / 2 + π by push_cast; ring, Real.cos_add_pi,
      Real.cos_pi_div_two]
    simp

/-- 有理点上的 $\sin$ 求值：$a=u+J\pi/2$，$u$ 离有理数 $u_0$ 不超过 $d$、$\lvert u_0\rvert\le1$ 时，$\sin a$ 与
$\pm\sin u_0$ 或 $\pm\cos u_0$ 的 Taylor 多项式之差不超过 $d$ 加 Taylor 余项（$\sin$、$\cos$ 都是 $1$-Lipschitz）。 -/
theorem s7a_sin_approx {a u0 d : ℝ} (J : ℕ) (hu0 : |u0| ≤ 1) (hd : |a - J * (π / 2) - u0| ≤ d) :
    |Real.sin a - ([1, 0, -1, 0].getD (J % 4) 0 *
        (u0 - u0 ^ 3 / 6 + u0 ^ 5 / 120 - u0 ^ 7 / 5040 + u0 ^ 9 / 362880) +
      [0, 1, 0, -1].getD (J % 4) 0 *
        (1 - u0 ^ 2 / 2 + u0 ^ 4 / 24 - u0 ^ 6 / 720 + u0 ^ 8 / 40320))| ≤
      d + |u0| ^ 10 * (11 / 36288000) := by
  obtain ⟨hs, hc⟩ := s7a_sin_cos_taylor hu0
  have hsl := Real.abs_sin_sub_sin_le (a - J * (π / 2)) u0
  have hcl := Real.abs_cos_sub_cos_le (a - J * (π / 2)) u0
  have hsplit : Real.sin a = Real.sin (a - J * (π / 2)) * Real.cos (J * (π / 2)) +
      Real.cos (a - J * (π / 2)) * Real.sin (J * (π / 2)) := by
    rw [← Real.sin_add, sub_add_cancel]
  rw [hsplit, s7a_cos_nat_mul_pi_div_two, s7a_sin_nat_mul_pi_div_two]
  have hr : J % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize J % 4 = r at hr ⊢
  rw [abs_le] at hs hc hsl hcl ⊢
  interval_cases r <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> constructor <;>
    linarith [hs.1, hs.2, hc.1, hc.2, hsl.1, hsl.2, hcl.1, hcl.2]

/-- $0.3437<\Lambda_{3/4}(0.83)<0.3452$（真值约 $0.344404$；前十项加余项界）。 -/
theorem s7a_lobachevskyRho_083 :
    (3437 / 10000 : ℝ) < lobachevskyRho (3 / 4) (83 / 100) ∧ lobachevskyRho (3 / 4) (83 / 100) < 3452 / 10000 := by
  have ha := s5a_pi_gt
  have hb := s5a_pi_lt
  have hP := s7a_abs_lobachevskyRho_sub_partial_le (ρ := 3 / 4) (by norm_num) (by norm_num) 10 (83 / 100)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hP
  have h0 := s7a_sin_approx (a := 2 * (((0 : ℕ) : ℝ) + 1) * (83 / 100)) (u0 := (35681469 / 400000000 : ℝ))
      (d := (1 / 400000000 : ℝ)) 1 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h1 := s7a_sin_approx (a := 2 * (((1 : ℕ) : ℝ) + 1) * (83 / 100)) (u0 := (35681469 / 200000000 : ℝ))
      (d := (1 / 200000000 : ℝ)) 2 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h2 := s7a_sin_approx (a := 2 * (((2 : ℕ) : ℝ) + 1) * (83 / 100)) (u0 := (107044407 / 400000000 : ℝ))
      (d := (3 / 400000000 : ℝ)) 3 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h3 := s7a_sin_approx (a := 2 * (((3 : ℕ) : ℝ) + 1) * (83 / 100)) (u0 := (35681469 / 100000000 : ℝ))
      (d := (1 / 100000000 : ℝ)) 4 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h4 := s7a_sin_approx (a := 2 * (((4 : ℕ) : ℝ) + 1) * (83 / 100)) (u0 := (35681469 / 80000000 : ℝ))
      (d := (1 / 80000000 : ℝ)) 5 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h5 := s7a_sin_approx (a := 2 * (((5 : ℕ) : ℝ) + 1) * (83 / 100)) (u0 := (107044407 / 200000000 : ℝ))
      (d := (3 / 200000000 : ℝ)) 6 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h6 := s7a_sin_approx (a := 2 * (((6 : ℕ) : ℝ) + 1) * (83 / 100)) (u0 := (249770283 / 400000000 : ℝ))
      (d := (7 / 400000000 : ℝ)) 7 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h7 := s7a_sin_approx (a := 2 * (((7 : ℕ) : ℝ) + 1) * (83 / 100)) (u0 := (35681469 / 50000000 : ℝ))
      (d := (1 / 50000000 : ℝ)) 8 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h8 := s7a_sin_approx (a := 2 * (((8 : ℕ) : ℝ) + 1) * (83 / 100)) (u0 := (-30718531 / 40000000 : ℝ))
      (d := (1 / 40000000 : ℝ)) 10 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h9 := s7a_sin_approx (a := 2 * (((9 : ℕ) : ℝ) + 1) * (83 / 100)) (u0 := (-271503841 / 400000000 : ℝ))
      (d := (11 / 400000000 : ℝ)) 11 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  norm_num at hP h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [abs_le] at hP h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  constructor <;> linarith

/-- $-0.0881<\Lambda_{3/4}(1.728)<-0.0866$（真值约 $-0.087338$；前十项加余项界）。 -/
theorem s7a_lobachevskyRho_1728 :
    (-881 / 10000 : ℝ) < lobachevskyRho (3 / 4) (1728 / 1000) ∧ lobachevskyRho (3 / 4) (1728 / 1000) < -866 / 10000 := by
  have ha := s5a_pi_gt
  have hb := s5a_pi_lt
  have hP := s7a_abs_lobachevskyRho_sub_partial_le (ρ := 3 / 4) (by norm_num) (by norm_num) 10 (1728 / 1000)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hP
  have h0 := s7a_sin_approx (a := 2 * (((0 : ℕ) : ℝ) + 1) * (1728 / 1000)) (u0 := (62881469 / 200000000 : ℝ))
      (d := (1 / 200000000 : ℝ)) 2 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h1 := s7a_sin_approx (a := 2 * (((1 : ℕ) : ℝ) + 1) * (1728 / 1000)) (u0 := (62881469 / 100000000 : ℝ))
      (d := (1 / 100000000 : ℝ)) 4 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h2 := s7a_sin_approx (a := 2 * (((2 : ℕ) : ℝ) + 1) * (1728 / 1000)) (u0 := (-251029717 / 400000000 : ℝ))
      (d := (7 / 400000000 : ℝ)) 7 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h3 := s7a_sin_approx (a := 2 * (((3 : ℕ) : ℝ) + 1) * (1728 / 1000)) (u0 := (-125266779 / 400000000 : ℝ))
      (d := (9 / 400000000 : ℝ)) 9 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h4 := s7a_sin_approx (a := 2 * (((4 : ℕ) : ℝ) + 1) * (1728 / 1000)) (u0 := (496159 / 400000000 : ℝ))
      (d := (11 / 400000000 : ℝ)) 11 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h5 := s7a_sin_approx (a := 2 * (((5 : ℕ) : ℝ) + 1) * (1728 / 1000)) (u0 := (126259097 / 400000000 : ℝ))
      (d := (13 / 400000000 : ℝ)) 13 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h6 := s7a_sin_approx (a := 2 * (((6 : ℕ) : ℝ) + 1) * (1728 / 1000)) (u0 := (50404407 / 80000000 : ℝ))
      (d := (3 / 80000000 : ℝ)) 15 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h7 := s7a_sin_approx (a := 2 * (((7 : ℕ) : ℝ) + 1) * (1728 / 1000)) (u0 := (-125266779 / 200000000 : ℝ))
      (d := (9 / 200000000 : ℝ)) 18 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h8 := s7a_sin_approx (a := 2 * (((8 : ℕ) : ℝ) + 1) * (1728 / 1000)) (u0 := (-6238531 / 20000000 : ℝ))
      (d := (1 / 20000000 : ℝ)) 20 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h9 := s7a_sin_approx (a := 2 * (((9 : ℕ) : ℝ) + 1) * (1728 / 1000)) (u0 := (496159 / 200000000 : ℝ))
      (d := (11 / 200000000 : ℝ)) 22 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  norm_num at hP h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [abs_le] at hP h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  constructor <;> linarith

end LinearVolumeBound
