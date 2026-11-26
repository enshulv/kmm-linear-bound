module

public import LinearVolumeBound.Section7Lemma

/-!
# 第 6 节（一）：$\Lambda_\rho\le\Lambda_+$ 与 $\pi$-端角（原稿第 443 至 458 行）

第 6 节在 $0\le\rho\le1$ 上控制 $S=3\pi$ 且至少一角取到端点 $0$ 或 $\pi$ 时的 $E_\rho$。本文件写前半：

1. 第 447 行：$\Lambda_+=\max\{\Lambda,0\}$；径向导数的符号由 $\sin2t$ 决定，于是 $\Lambda_\rho\le\Lambda_+$。
2. 第 449 至 452 行：第四行角为 $\pi$ 时，$E_\rho$ 写成十二项平均，每项不超过 $Q(s,t)$。
3. 第 455 至 458 行：$Q<41/10$ 的三种情形。

$0$-端角（引理 6.1）在 `Section6Lemma.lean`。本文件的证明已全部填完，不含 `sorry`。

角的范围：第 6 节的配置是「角精确取到端点」，所以八个角放在闭区间 $[0,\pi]$（`AnglesIcc`），不用第 4 节的
`Reduced`（$[0,\pi)$）。

记号：第 449 行的 $\lambda=\log\sqrt3$ 叫 `lamSix`；第 482 行另有 $\lambda=-u+D/2$，叫 `highTilt`（`Section6Lemma.lean`）。
第 458 行的余项 $h_1(w)$ 叫 `piEndH`，与第 5 节第 437 行的 $h_1=\pi-z$ 无关。

## Lean 的约定值

- `tsum` 对不可和级数取 $0$。`lobachevskyRho` 与 `lobRhoRadial` 的多数陈述在 $0\le\rho\le1$ 上（径向导数在 $0<\rho<1$），
  前者由 $\sum1/n^2$ 控制，后者由几何级数控制，都绝对收敛。$\rho=1$ 时 $\sum\sin(2nt)/n$ 不绝对收敛，`lobRhoRadial 1 t`
  按约定取 $0$，所以径向导数只在 $\rho<1$ 陈述。`lobachevskyRho_pi` 与 `eRho_pi_end_eq` 对一切 $\rho$ 陈述：前者的每项
  $\sin(2n\pi)$ 为 $0$；后者两边都是 $\Lambda_\rho$ 在各角上取值的线性组合，$\Lambda_\rho(\pi)=0$ 对一切 $\rho$ 成立，
  二者都不依赖级数可和。
- `Real.log 0 = 0`：`gDeriv`（`Pairing.lean`）在 $w=\pi$ 处 $\cos(w/2)=0$，`gFun_deriv_shape` 只在 $(0,\pi)$ 上陈述；`piEndH` 的导数带
  $\sin w\ne0$。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Set

/-! ### 定义（第 447、449、452、458 行） -/

/-- $\Lambda_+(t)=\max\{\Lambda(t),0\}$（第 447 行）。 -/
noncomputable def lobPlus (t : ℝ) : ℝ := max (lobachevsky t) 0

/-- 径向导数 $\partial_\rho\Lambda_\rho(t)=\frac12\sum_{n\ge1}\rho^{n-1}\sin(2nt)/n$（第 447 行「径向导数」）。求和下标从 $0$ 起，
第 $n$ 项对应原稿的 $n+1$。 -/
noncomputable def lobRhoRadial (ρ t : ℝ) : ℝ :=
  1 / 2 * ∑' n : ℕ, ρ ^ n * Real.sin (2 * ((n : ℝ) + 1) * t) / ((n : ℝ) + 1)

/-- 八个角都在闭区间 $[0,\pi]$ 内（第 445 行「角精确取到端点 $0$ 或 $\pi$」）。 -/
def AnglesIcc (x y : Fin 4 → ℝ) : Prop :=
  (∀ i, x i ∈ Icc 0 π) ∧ (∀ j, y j ∈ Icc 0 π)

/-- $\lambda=\log\sqrt3$（第 449 行）。 -/
noncomputable def lamSix : ℝ := Real.log (Real.sqrt 3)

/-- $Q(s,t)=3\Lambda_+(s)+2\lvert\Lambda(t)\rvert-\lambda t-6\Lambda(w)-3\lambda w+2\pi\lambda$，$w=s+t$（第 452 行）。 -/
noncomputable def piEndQ (s t : ℝ) : ℝ :=
  3 * lobPlus s + 2 * |lobachevsky t| - lamSix * t - 6 * lobachevsky (s + t) - 3 * lamSix * (s + t) +
    2 * π * lamSix

/-- 余项 $h_1(w)=-6\Lambda(w)-3\lambda w+2\pi\lambda$（第 458 行）。 -/
noncomputable def piEndH (w : ℝ) : ℝ := -6 * lobachevsky w - 3 * lamSix * w + 2 * π * lamSix

/-! ### 定义的锚点 -/

/-- 本模块内部：$\Lambda\ge0$ 时 $\Lambda_+=\Lambda$。 -/
private theorem s6a_lobPlus_of_nonneg {t : ℝ} (h : 0 ≤ lobachevsky t) : lobPlus t = lobachevsky t := by
  unfold lobPlus
  exact max_eq_left h

/-- 本模块内部：$\Lambda\le0$ 时 $\Lambda_+=0$。 -/
private theorem s6a_lobPlus_of_nonpos {t : ℝ} (h : lobachevsky t ≤ 0) : lobPlus t = 0 := by
  unfold lobPlus
  exact max_eq_right h

/-- 本模块内部：$\Lambda(5\pi/6)=-\Lambda(\pi/6)$。 -/
private theorem s6a_lob_five_pi_div_six : lobachevsky (5 * π / 6) = -lobachevsky (π / 6) := by
  rw [show 5 * π / 6 = -(π / 6) + π by ring, lobachevsky_add_pi, lobachevsky_neg]

/-- 本模块内部：$\Lambda(3\pi/4)=-\Lambda(\pi/4)$。 -/
private theorem s6a_lob_three_pi_div_four : lobachevsky (3 * π / 4) = -lobachevsky (π / 4) := by
  rw [show 3 * π / 4 = -(π / 4) + π by ring, lobachevsky_add_pi, lobachevsky_neg]

/-- 本模块内部：$\Lambda(\pi)=0$。 -/
private theorem s6a_lob_pi : lobachevsky π = 0 := by
  have h := lobachevsky_add_pi 0
  rw [zero_add] at h
  rw [h]
  unfold lobachevsky
  simp

/-- 锚点：$\Lambda_+(\pi/6)=A\in(1/2,51/100)$。 -/
theorem lobPlus_pi_div_six : 1 / 2 < lobPlus (π / 6) ∧ lobPlus (π / 6) < 51 / 100 := by
  rw [s6a_lobPlus_of_nonneg lobachevsky_pi_div_six_pos.le]
  exact ⟨one_half_lt_lobachevsky_pi_div_six, lobachevsky_pi_div_six_lt⟩

/-- 锚点：$\Lambda_+(5\pi/6)=\max\{-A,0\}=0$（钉住与 $0$ 取大）。 -/
theorem lobPlus_five_pi_div_six : lobPlus (5 * π / 6) = 0 := by
  refine s6a_lobPlus_of_nonpos ?_
  rw [s6a_lob_five_pi_div_six]
  linarith [lobachevsky_pi_div_six_pos]

/-- 见证：`AnglesIcc` 可满足，且与第 449 行的前提相容：$x=(\pi/2,\pi/2,0,\pi)$、$y=(\pi/2,\pi/2,0,0)$，第四行角为 $\pi$，
总角 $3\pi$。 -/
theorem anglesIcc_pi_end_witness :
    AnglesIcc ![π / 2, π / 2, 0, π] ![π / 2, π / 2, 0, 0] ∧ (![π / 2, π / 2, 0, π] : Fin 4 → ℝ) 3 = π ∧
      totalAngle ![π / 2, π / 2, 0, π] ![π / 2, π / 2, 0, 0] = 3 * π := by
  refine ⟨?_, by simp, ?_⟩
  · unfold AnglesIcc
    refine ⟨fun i => ?_, fun j => ?_⟩
    · fin_cases i <;> simp [Set.mem_Icc] <;> (try constructor) <;> linarith [Real.pi_pos]
    · fin_cases j <;> simp [Set.mem_Icc] <;> (try constructor) <;> linarith [Real.pi_pos]
  · unfold totalAngle
    simp [Fin.sum_univ_four]
    ring

/-- 本模块内部：$\log3$ 的界。$\log(2/3)$ 由级数（截到十项）夹住，$\log2$ 用 Mathlib 的九位界。 -/
private theorem s6a_log_three_bounds : 10985 / 10000 < Real.log 3 ∧ Real.log 3 < 10987 / 10000 := by
  have hy : |1 - (2 / 3 : ℝ)| < 1 := by norm_num [abs_lt]
  have hU := s5a_log_le_series (y := (2 / 3 : ℝ)) 10 hy
  have hL := s5a_series_le_log (y := (2 / 3 : ℝ)) 10 hy
  norm_num [Finset.sum_range_succ, abs_of_pos] at hU hL
  have hdiv : Real.log (2 / 3) = Real.log 2 - Real.log 3 := Real.log_div (by norm_num) (by norm_num)
  have h2a := Real.log_two_gt_d9
  have h2b := Real.log_two_lt_d9
  constructor <;> linarith

/-- 本模块内部：$\lambda=\log\sqrt3=\log3/2$。 -/
private theorem s6a_lamSix_eq_half_log_three : lamSix = Real.log 3 / 2 := by
  rw [lamSix, Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- 锚点：$1/2<\lambda<3/5$（第 456 行「利用 $1/2<\lambda<3/5$」；$\lambda\approx0.549306$）。 -/
theorem lamSix_bounds : 1 / 2 < lamSix ∧ lamSix < 3 / 5 := by
  have h := s6a_log_three_bounds
  rw [s6a_lamSix_eq_half_log_three]
  constructor <;> linarith [h.1, h.2]

/-- 本模块内部：$\pi\lambda\in(1.7255,1.726)$，由 $\pi$ 的九位界与 `s6a_log_three_bounds` 夹。 -/
private theorem s6a_pi_lam_bounds : 17255 / 10000 < π * lamSix ∧ π * lamSix < 17260 / 10000 := by
  have h := s6a_log_three_bounds
  have hp1 := s5a_pi_gt
  have hp2 := s5a_pi_lt
  rw [s6a_lamSix_eq_half_log_three]
  constructor <;> nlinarith [h.1, h.2, hp1, hp2]

/-- 锚点：$Q(\pi/4,\pi/4)=3C+2C-\pi\lambda/4-6\cdot0-3\pi\lambda/2+2\pi\lambda\approx2.721338$。 -/
theorem piEndQ_pi_div_four : 272 / 100 < piEndQ (π / 4) (π / 4) ∧ piEndQ (π / 4) (π / 4) < 273 / 100 := by
  have hC := lobachevsky_pi_div_four_sharp
  have hCpos : 0 ≤ lobachevsky (π / 4) := by linarith [hC.1]
  have hp := s6a_pi_lam_bounds
  have e : piEndQ (π / 4) (π / 4) = 5 * lobachevsky (π / 4) + π * lamSix / 4 := by
    unfold piEndQ
    rw [s6a_lobPlus_of_nonneg hCpos, abs_of_nonneg hCpos, show π / 4 + π / 4 = π / 2 by ring,
      lobachevsky_pi_div_two]
    ring
  rw [e]
  constructor <;> linarith [hC.1, hC.2, hp.1, hp.2]

/-- 锚点：$Q(\pi/6,\pi/6)\approx1.945551$；$s+t=\pi/3$，$\Lambda(w)$ 的系数由此钉住。 -/
theorem piEndQ_pi_div_six : 194 / 100 < piEndQ (π / 6) (π / 6) ∧ piEndQ (π / 6) (π / 6) < 195 / 100 := by
  have hA := lobachevsky_pi_div_six_sharp
  have hApos : 0 ≤ lobachevsky (π / 6) := by linarith [hA.1]
  have hp := s6a_pi_lam_bounds
  have e : piEndQ (π / 6) (π / 6) = lobachevsky (π / 6) + 5 * (π * lamSix) / 6 := by
    unfold piEndQ
    rw [s6a_lobPlus_of_nonneg hApos, abs_of_nonneg hApos, show π / 6 + π / 6 = π / 3 by ring,
      lobachevsky_pi_div_three]
    ring
  rw [e]
  constructor <;> linarith [hA.1, hA.2, hp.1, hp.2]

/-- 锚点：$Q(\pi/6,5\pi/6)\approx-0.626422$（$w=s+t=\pi$）。$\Lambda(5\pi/6)<0$，排除 $\lvert\Lambda(t)\rvert$ 写成 $\Lambda(t)$。
$\Lambda(\pi/6)>0$，这一点排除不了 $\Lambda_+(s)$ 写成 $\Lambda(s)$，由下一个锚点排除。 -/
theorem piEndQ_pi_div_six_five_pi_div_six :
    -7 / 10 < piEndQ (π / 6) (5 * π / 6) ∧ piEndQ (π / 6) (5 * π / 6) < -55 / 100 := by
  have hA := lobachevsky_pi_div_six_sharp
  have hApos : 0 ≤ lobachevsky (π / 6) := by linarith [hA.1]
  have hp := s6a_pi_lam_bounds
  have e : piEndQ (π / 6) (5 * π / 6) = 5 * lobachevsky (π / 6) - 11 * (π * lamSix) / 6 := by
    unfold piEndQ
    rw [s6a_lobPlus_of_nonneg hApos, s6a_lob_five_pi_div_six, abs_neg, abs_of_nonneg hApos,
      show π / 6 + 5 * π / 6 = π by ring, s6a_lob_pi]
    ring
  rw [e]
  constructor <;> linarith [hA.1, hA.2, hp.1, hp.2]

/-- 本模块内部：$\log(\pi/6)$ 的界。级数截到十二项，两端分别取 $\pi$ 的九位界内的有理点。 -/
private theorem s6a_log_pi_div_six :
    -(6475 / 10000) < Real.log (π / 6) ∧ Real.log (π / 6) < -(6465 / 10000) := by
  have hpi1 := s5a_pi_gt
  have hpi2 := s5a_pi_lt
  have hy1 : (52359 / 100000 : ℝ) ≤ π / 6 := by linarith
  have hy2 : π / 6 ≤ (5236 / 10000 : ℝ) := by linarith
  have hl1 : Real.log (52359 / 100000) ≤ Real.log (π / 6) := Real.log_le_log (by norm_num) hy1
  have hl2 : Real.log (π / 6) ≤ Real.log (5236 / 10000) := Real.log_le_log (by positivity) hy2
  have hA := s5a_series_le_log (y := (52359 / 100000 : ℝ)) 12 (by norm_num [abs_lt])
  have hB := s5a_log_le_series (y := (5236 / 10000 : ℝ)) 12 (by norm_num [abs_lt])
  norm_num [Finset.sum_range_succ, abs_of_pos] at hA hB
  constructor <;> linarith

/-- 本模块内部：$\Lambda(\pi/12)\in(0.43,0.433)$。级数截到三项（`lobPartial 3`），余项由 `lobachevsky_le_lobPartial_add` 给出。 -/
private theorem s6a_lob_pi_div_twelve :
    43 / 100 < lobachevsky (π / 12) ∧ lobachevsky (π / 12) < 433 / 1000 := by
  have hpi1 := s5a_pi_gt
  have hpi2 := s5a_pi_lt
  have hθ0 : 0 < π / 12 := by positivity
  have hlow := lobPartial_le_lobachevsky 3 hθ0 (by linarith [pi_pos])
  have hup := lobachevsky_le_lobPartial_add 3 hθ0 (by linarith [pi_pos])
  have hP : lobPartial 3 (π / 12) = π / 12 - π / 12 * Real.log (π / 6) + 1 / 18 * (π / 12) ^ 3 +
      1 / 900 * (π / 12) ^ 5 + 1 / 19845 * (π / 12) ^ 7 := by
    unfold lobPartial lobMain
    rw [s5a_sum_Icc_eq_sum_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
      lobCoeff_one, lobCoeff_two, s5a_lobCoeff_three]
    rw [show 2 * (π / 12) = π / 6 by ring]
    ring
  have hR : 3 * (π / 12) * ((π / 12) / π) ^ (2 * 3 + 2) /
      ((((3 : ℕ) : ℝ) + 1) * (2 * ((3 : ℕ) : ℝ) + 3)) = π / 12 * (1 / 5159780352) := by
    rw [show π / 12 / π = 1 / 12 by field_simp]
    norm_num
    ring
  rw [hP] at hlow
  rw [hP, hR] at hup
  have hl := s6a_log_pi_div_six
  have hlo : π / 12 * Real.log (π / 6) < π / 12 * (-(6465 / 10000)) :=
    mul_lt_mul_of_pos_left hl.2 hθ0
  have hhi : π / 12 * (-(6475 / 10000)) < π / 12 * Real.log (π / 6) :=
    mul_lt_mul_of_pos_left hl.1 hθ0
  have hx : π / 12 ≤ 2619 / 10000 := by linarith
  have h3 : (π / 12) ^ 3 ≤ (2619 / 10000) ^ 3 := pow_le_pow_left₀ hθ0.le hx 3
  have h5 : (π / 12) ^ 5 ≤ (2619 / 10000) ^ 5 := pow_le_pow_left₀ hθ0.le hx 5
  have h7 : (π / 12) ^ 7 ≤ (2619 / 10000) ^ 7 := pow_le_pow_left₀ hθ0.le hx 7
  have n3 : 0 ≤ (π / 12) ^ 3 := pow_nonneg hθ0.le 3
  have n5 : 0 ≤ (π / 12) ^ 5 := pow_nonneg hθ0.le 5
  have n7 : 0 ≤ (π / 12) ^ 7 := pow_nonneg hθ0.le 7
  constructor <;> linarith

/-- 本模块内部：$\Lambda(5\pi/12)=\Lambda(\pi/12)-\Lambda(\pi/6)/2$（由 `lobachevsky_two_mul` 在 $x=\pi/12$ 处与周期性得出）。 -/
private theorem s6a_lob_five_pi_div_twelve :
    lobachevsky (5 * π / 12) = lobachevsky (π / 12) - lobachevsky (π / 6) / 2 := by
  have h := lobachevsky_two_mul (π / 12)
  rw [show 2 * (π / 12) = π / 6 by ring, show π / 12 + π / 2 = -(5 * π / 12) + π by ring,
    lobachevsky_add_pi, lobachevsky_neg] at h
  linarith

/-- 锚点：$Q(2\pi/3,3\pi/4)\approx-5.331848$。$\Lambda(2\pi/3)<0$ 且 $\Lambda(3\pi/4)<0$，同时排除 $\Lambda_+(s)$ 写成 $\Lambda(s)$
与 $\lvert\Lambda(t)\rvert$ 写成 $\Lambda(t)$。 -/
theorem piEndQ_two_pi_div_three_three_pi_div_four :
    -54 / 10 < piEndQ (2 * π / 3) (3 * π / 4) ∧ piEndQ (2 * π / 3) (3 * π / 4) < -525 / 100 := by
  have hC := lobachevsky_pi_div_four_sharp
  have hA := lobachevsky_pi_div_six_sharp
  have hL12 := s6a_lob_pi_div_twelve
  have hL := s6a_lob_five_pi_div_twelve
  have hp := s6a_pi_lam_bounds
  have hpi3 := lobachevsky_pi_div_three
  have h23 : lobachevsky (2 * π / 3) = -lobachevsky (π / 3) := by
    rw [show 2 * π / 3 = -(π / 3) + π by ring, lobachevsky_add_pi, lobachevsky_neg]
  have h17 : lobachevsky (17 * π / 12) = lobachevsky (5 * π / 12) := by
    rw [show 17 * π / 12 = 5 * π / 12 + π by ring, lobachevsky_add_pi]
  have hneg : lobachevsky (2 * π / 3) ≤ 0 := by
    rw [h23, hpi3]
    linarith [lobachevsky_pi_div_six_pos]
  have hCpos : (0 : ℝ) < lobachevsky (π / 4) := by linarith [hC.1]
  have e : piEndQ (2 * π / 3) (3 * π / 4) =
      2 * lobachevsky (π / 4) - 3 * (π * lamSix) -
        6 * (lobachevsky (π / 12) - lobachevsky (π / 6) / 2) := by
    unfold piEndQ
    rw [s6a_lobPlus_of_nonpos hneg, s6a_lob_three_pi_div_four, abs_neg, abs_of_pos hCpos,
      show 2 * π / 3 + 3 * π / 4 = 17 * π / 12 by ring, h17, hL]
    ring
  rw [e]
  constructor <;> linarith [hC.1, hC.2, hL12.1, hL12.2, hA.1, hA.2, hp.1, hp.2]

/-- 锚点：$h_1(3\pi/4)=6C-\pi\lambda/4\approx2.316473$。 -/
theorem piEndH_three_pi_div_four_bounds :
    231 / 100 < piEndH (3 * π / 4) ∧ piEndH (3 * π / 4) < 232 / 100 := by
  have hC := lobachevsky_pi_div_four_sharp
  have hp := s6a_pi_lam_bounds
  have e : piEndH (3 * π / 4) = 6 * lobachevsky (π / 4) - π * lamSix / 4 := by
    unfold piEndH
    rw [s6a_lob_three_pi_div_four]
    ring
  rw [e]
  constructor <;> linarith [hC.1, hC.2, hp.1, hp.2]

/-! ### 第 447 行：$\Lambda_\rho\le\Lambda_+$

原文：「记 $\Lambda_+(t)=\max\{\Lambda(t),0\}$。对 $0\le\rho\le 1$，因径向导数符号由 $\sin(2t)$ 决定且两端点值为 $0$ 与 $\Lambda(t)$，
恒有 $\Lambda_\rho(t)\le\Lambda_+(t)$。」 -/

/-- 第 447 行「端点值为 $0$」：$\Lambda_0=0$。 -/
theorem lobachevskyRho_zero (t : ℝ) : lobachevskyRho 0 t = 0 := by
  unfold lobachevskyRho
  simp

/-- 第 447 行「径向导数」：$0<\rho<1$ 时 $\rho\mapsto\Lambda_\rho(t)$ 的导数是 `lobRhoRadial ρ t`（逐项求导）。 -/
theorem hasDerivAt_lobachevskyRho_radial {ρ t : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    HasDerivAt (fun r => lobachevskyRho r t) (lobRhoRadial ρ t) ρ := by
  set R : ℝ := (ρ + 1) / 2 with hRdef
  have hRpos : 0 < R := by rw [hRdef]; linarith
  have hR1 : R < 1 := by rw [hRdef]; linarith
  have hρU : ρ ∈ Set.Ioo (-R) R := ⟨by rw [hRdef]; linarith, by rw [hRdef]; linarith⟩
  have hzU : (0 : ℝ) ∈ Set.Ioo (-R) R := ⟨by linarith, hRpos⟩
  have hderiv : ∀ (n : ℕ) (y : ℝ),
      HasDerivAt (fun r : ℝ => r ^ (n + 1) * Real.sin (2 * ((n : ℝ) + 1) * t) / ((n : ℝ) + 1) ^ 2)
        (y ^ n * Real.sin (2 * ((n : ℝ) + 1) * t) / ((n : ℝ) + 1)) y := by
    intro n y
    have h := ((hasDerivAt_pow (n + 1) y).mul_const (Real.sin (2 * ((n : ℝ) + 1) * t))).div_const
      (((n : ℝ) + 1) ^ 2)
    convert h using 1
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
  have hbound : ∀ (n : ℕ) (y : ℝ), y ∈ Set.Ioo (-R) R →
      ‖y ^ n * Real.sin (2 * ((n : ℝ) + 1) * t) / ((n : ℝ) + 1)‖ ≤ R ^ n := by
    intro n y hy
    have hy' : |y| ≤ R := (abs_lt.mpr ⟨hy.1, hy.2⟩).le
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos hn]
    have hs : |Real.sin (2 * ((n : ℝ) + 1) * t)| ≤ 1 := Real.abs_sin_le_one _
    have h2 : |y| ^ n ≤ R ^ n := pow_le_pow_left₀ (abs_nonneg y) hy' n
    have h3 : |y| ^ n * |Real.sin (2 * ((n : ℝ) + 1) * t)| ≤ R ^ n := by
      calc |y| ^ n * |Real.sin (2 * ((n : ℝ) + 1) * t)| ≤ |y| ^ n * 1 :=
            mul_le_mul_of_nonneg_left hs (by positivity)
        _ = |y| ^ n := mul_one _
        _ ≤ R ^ n := h2
    have h4 : |y| ^ n * |Real.sin (2 * ((n : ℝ) + 1) * t)| / ((n : ℝ) + 1) ≤
        |y| ^ n * |Real.sin (2 * ((n : ℝ) + 1) * t)| :=
      div_le_self (by positivity) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    linarith
  have hs0 : Summable (fun n : ℕ => (fun (n : ℕ) (r : ℝ) =>
      r ^ (n + 1) * Real.sin (2 * ((n : ℝ) + 1) * t) / ((n : ℝ) + 1) ^ 2) n 0) :=
    summable_zero.congr fun n => by simp
  have hd := hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : ℕ) (r : ℝ) => r ^ (n + 1) * Real.sin (2 * ((n : ℝ) + 1) * t) / ((n : ℝ) + 1) ^ 2)
    (g' := fun (n : ℕ) (y : ℝ) => y ^ n * Real.sin (2 * ((n : ℝ) + 1) * t) / ((n : ℝ) + 1))
    (u := fun n : ℕ => R ^ n) (summable_geometric_of_lt_one hRpos.le hR1)
    isOpen_Ioo isPreconnected_Ioo (fun n y _ => hderiv n y) (fun n y hy => hbound n y hy)
    hzU hs0 hρU
  have hd2 := hd.const_mul (1 / 2 : ℝ)
  unfold lobachevskyRho lobRhoRadial
  exact hd2

/-- 本模块内部：$z=\rho e^{2it}$ 的模小于 $1$。 -/
private theorem s6a_norm_z {ρ t : ℝ} (hρ : |ρ| < 1) :
    ‖(ρ : ℂ) * Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I)‖ < 1 := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact hρ

/-- 本模块内部：$(z^{n+1}/(n+1)).\mathrm{im}=\rho^{n+1}\sin(2(n+1)t)/(n+1)$。 -/
private theorem s6a_im_term (ρ t : ℝ) (n : ℕ) :
    (((ρ : ℂ) * Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I)) ^ (n + 1) / ((n + 1 : ℕ) : ℂ)).im
      = ρ ^ (n + 1) * Real.sin (2 * ((n : ℝ) + 1) * t) / ((n : ℝ) + 1) := by
  have hz : ((ρ : ℂ) * Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I)) ^ (n + 1)
      = ((ρ ^ (n + 1) : ℝ) : ℂ) * Complex.exp (((2 * ((n : ℝ) + 1) * t : ℝ) : ℂ) * Complex.I) := by
    rw [mul_pow, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have hden : ((n + 1 : ℕ) : ℂ) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hz, hden, Complex.div_ofReal_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- 本模块内部：$\sum_{n\ge0}\rho^{n+1}\sin(2(n+1)t)/(n+1)=-\arg(1-\rho e^{2it})$。 -/
private theorem s6a_hasSum_im {ρ t : ℝ} (hρ : |ρ| < 1) :
    HasSum (fun n : ℕ => ρ ^ (n + 1) * Real.sin (2 * ((n : ℝ) + 1) * t) / ((n : ℝ) + 1))
      (-Complex.arg (1 - (ρ : ℂ) * Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I))) := by
  have hz := s6a_norm_z (t := t) hρ
  have hS := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_taylorSeries_neg_log hz)
  have hI := Complex.hasSum_im hS
  convert hI using 1
  · funext n
    exact (s6a_im_term ρ t n).symm
  · simp [Complex.log_im]

/-- 本模块内部：$\rho\,\partial_\rho\Lambda_\rho(t)=-\tfrac12\arg(1-\rho e^{2it})$。 -/
private theorem s6a_rho_mul_lobRhoRadial {ρ t : ℝ} (hρ : |ρ| < 1) :
    ρ * lobRhoRadial ρ t =
      -(1 / 2) * Complex.arg (1 - (ρ : ℂ) * Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I)) := by
  have hS := (s6a_hasSum_im (t := t) hρ).tsum_eq
  have key : ∑' n : ℕ, ρ * (ρ ^ n * Real.sin (2 * ((n : ℝ) + 1) * t) / ((n : ℝ) + 1)) =
      -Complex.arg (1 - (ρ : ℂ) * Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I)) := by
    rw [← hS]
    exact tsum_congr fun n => by ring
  rw [tsum_mul_left] at key
  unfold lobRhoRadial
  calc ρ * (1 / 2 * ∑' n : ℕ, ρ ^ n * Real.sin (2 * ((n : ℝ) + 1) * t) / ((n : ℝ) + 1))
      = 1 / 2 * (ρ * ∑' n : ℕ, ρ ^ n * Real.sin (2 * ((n : ℝ) + 1) * t) / ((n : ℝ) + 1)) := by ring
    _ = -(1 / 2) * Complex.arg (1 - (ρ : ℂ) * Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I)) := by
      rw [key]
      ring

/-- 本模块内部：$1-\rho e^{2it}$ 的实部为正。 -/
private theorem s6a_re_one_sub {ρ t : ℝ} (hρ : |ρ| < 1) :
    0 < (1 - (ρ : ℂ) * Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I)).re := by
  rw [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hb : |ρ * Real.cos (2 * t)| ≤ |ρ| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have := (abs_le.mp hb).2
  have := (abs_lt.mp hρ).2
  linarith

/-- 本模块内部：$1-\rho e^{2it}$ 的虚部为 $-\rho\sin2t$。 -/
private theorem s6a_im_one_sub (ρ t : ℝ) :
    (1 - (ρ : ℂ) * Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I)).im = -(ρ * Real.sin (2 * t)) := by
  rw [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

/-- 本模块内部：实部为正、虚部非正的复数，辐角非正。 -/
private theorem s6a_arg_nonpos {w : ℂ} (hre : 0 < w.re) (him : w.im ≤ 0) :
    Complex.arg w ≤ 0 := by
  have hne : Complex.arg w ≠ π := fun h => by
    have := (Complex.arg_eq_pi_iff.mp h).1
    linarith
  have hc := Complex.arg_conj w
  simp only [hne, ↓reduceIte] at hc
  have hnn : 0 ≤ Complex.arg (starRingEnd ℂ w) :=
    Complex.arg_nonneg_iff.mpr (by rw [Complex.conj_im]; linarith)
  linarith

/-- 本模块内部：$\arg(1-\rho e^{2it})=\arctan(\operatorname{Im}/\operatorname{Re})$，实部为正。 -/
private theorem s6a_arg_one_sub_eq_arctan {ρ t : ℝ} (hρ : |ρ| < 1) :
    Complex.arg (1 - (ρ : ℂ) * Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I)) =
      Real.arctan (-(ρ * Real.sin (2 * t)) / (1 - ρ * Real.cos (2 * t))) := by
  have hre := s6a_re_one_sub (t := t) hρ
  have hre' : (1 - (ρ : ℂ) * Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I)).re =
      1 - ρ * Real.cos (2 * t) := by
    rw [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  have hlt := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have htan := Complex.tan_arg (1 - (ρ : ℂ) * Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I))
  rw [s6a_im_one_sub ρ t, hre'] at htan
  rw [← htan, Real.arctan_tan (abs_lt.mp hlt).1 (abs_lt.mp hlt).2]

/-- 本模块内部：$0.46<\arctan(1/2)<0.47$。$\sin\arctan(1/2)=1/\sqrt5$，由 $\sin0.46$ 的上界与 $\sin0.47$ 的下界夹住。 -/
private theorem s6a_arctan_half_bounds :
    46 / 100 < Real.arctan (1 / 2) ∧ Real.arctan (1 / 2) < 47 / 100 := by
  have hpi := s5a_pi_gt
  have hy2 : Real.sin (Real.arctan (1 / 2)) ^ 2 = 1 / 5 := by
    rw [Real.sin_arctan, div_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have hy0 : 0 < Real.sin (Real.arctan (1 / 2)) := by
    rw [Real.sin_arctan]
    positivity
  have hy_lo : 447 / 1000 < Real.sin (Real.arctan (1 / 2)) := by nlinarith
  have hy_hi : Real.sin (Real.arctan (1 / 2)) < 448 / 1000 := by nlinarith
  have hs46 : Real.sin (46 / 100) < 444 / 1000 := by
    have h := Real.sin_bound (x := 46 / 100) (by norm_num [abs_of_pos])
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 46 / 100)] at h
    have h' := (abs_le.mp h).2
    norm_num at h' ⊢
    linarith
  have hs47 : 45 / 100 < Real.sin (47 / 100) := by
    have h := Real.sin_bound (x := 47 / 100) (by norm_num [abs_of_pos])
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 47 / 100)] at h
    have h' := (abs_le.mp h).1
    norm_num at h' ⊢
    linarith
  constructor
  · by_contra hcon
    rw [not_lt] at hcon
    have := Real.sin_le_sin_of_le_of_le_pi_div_two (Real.neg_pi_div_two_lt_arctan _).le
      (by linarith) hcon
    linarith
  · by_contra hcon
    rw [not_lt] at hcon
    have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith)
      (Real.arctan_lt_pi_div_two _).le hcon
    linarith

/-- 锚点：$\partial_\rho\Lambda_\rho(\pi/4)$ 在 $\rho=1/2$ 处为 $\frac12\sum_k(-1)^k\rho^{2k}/(2k+1)=\arctan(1/2)\approx0.463648$。 -/
theorem lobRhoRadial_half_pi_div_four :
    46 / 100 < lobRhoRadial (1 / 2) (π / 4) ∧ lobRhoRadial (1 / 2) (π / 4) < 47 / 100 := by
  have hρ : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hk := s6a_rho_mul_lobRhoRadial (ρ := 1 / 2) (t := π / 4) hρ
  rw [s6a_arg_one_sub_eq_arctan hρ] at hk
  have hv : -((1 / 2 : ℝ) * Real.sin (2 * (π / 4))) / (1 - (1 / 2 : ℝ) * Real.cos (2 * (π / 4))) =
      -(1 / 2) := by
    rw [show 2 * (π / 4) = π / 2 by ring, Real.sin_pi_div_two, Real.cos_pi_div_two]
    norm_num
  rw [hv, Real.arctan_neg] at hk
  have hb := s6a_arctan_half_bounds
  constructor <;> linarith [hb.1, hb.2]

/-- 锚点：$\partial_\rho\Lambda_\rho(3\pi/4)$ 在 $\rho=1/2$ 处为 $-\arctan(1/2)$（$\sin2t<0$，钉住符号）。 -/
theorem lobRhoRadial_half_three_pi_div_four :
    -47 / 100 < lobRhoRadial (1 / 2) (3 * π / 4) ∧ lobRhoRadial (1 / 2) (3 * π / 4) < -46 / 100 := by
  have hρ : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hk := s6a_rho_mul_lobRhoRadial (ρ := 1 / 2) (t := 3 * π / 4) hρ
  rw [s6a_arg_one_sub_eq_arctan hρ] at hk
  have hv : -((1 / 2 : ℝ) * Real.sin (2 * (3 * π / 4))) /
      (1 - (1 / 2 : ℝ) * Real.cos (2 * (3 * π / 4))) = 1 / 2 := by
    rw [show 2 * (3 * π / 4) = π / 2 + π by ring, Real.sin_add_pi, Real.cos_add_pi,
      Real.sin_pi_div_two, Real.cos_pi_div_two]
    norm_num
  rw [hv] at hk
  have hb := s6a_arctan_half_bounds
  constructor <;> linarith [hb.1, hb.2]

/-- 第 447 行「径向导数符号由 $\sin(2t)$ 决定」：$\sin2t\ge0$ 时径向导数非负。原稿没有给做法；
$2\rho\,\partial_\rho\Lambda_\rho=\arg(1-\rho e^{2it})^{-1}=\arctan\frac{\rho\sin2t}{1-\rho\cos2t}$，见第 494 行的恒等式。 -/
theorem lobRhoRadial_nonneg {ρ t : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hs : 0 ≤ Real.sin (2 * t)) :
    0 ≤ lobRhoRadial ρ t := by
  rcases h0.lt_or_eq with hpos | hzero
  · have hρ : |ρ| < 1 := by rw [abs_of_nonneg h0]; exact h1
    have hkey := s6a_rho_mul_lobRhoRadial (t := t) hρ
    have harg := s6a_arg_nonpos (s6a_re_one_sub (t := t) hρ)
      (by rw [s6a_im_one_sub]; nlinarith)
    have hprod : 0 ≤ ρ * lobRhoRadial ρ t := by
      rw [hkey]
      linarith
    by_contra hcon
    have := mul_neg_of_pos_of_neg hpos (not_le.mp hcon)
    linarith
  · subst hzero
    unfold lobRhoRadial
    rw [tsum_eq_single 0]
    · norm_num [hs]
    · intro b hb
      simp [hb]

/-- 同上，$\sin2t\le0$ 时径向导数非正。 -/
theorem lobRhoRadial_nonpos {ρ t : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hs : Real.sin (2 * t) ≤ 0) :
    lobRhoRadial ρ t ≤ 0 := by
  rcases h0.lt_or_eq with hpos | hzero
  · have hρ : |ρ| < 1 := by rw [abs_of_nonneg h0]; exact h1
    have hkey := s6a_rho_mul_lobRhoRadial (t := t) hρ
    have harg : 0 ≤ Complex.arg (1 - (ρ : ℂ) * Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I)) :=
      Complex.arg_nonneg_iff.mpr (by rw [s6a_im_one_sub]; nlinarith)
    have hprod : ρ * lobRhoRadial ρ t ≤ 0 := by
      rw [hkey]
      linarith
    by_contra hcon
    have := mul_pos hpos (not_le.mp hcon)
    linarith
  · subst hzero
    unfold lobRhoRadial
    rw [tsum_eq_single 0]
    · norm_num
      linarith
    · intro b hb
      simp [hb]

/-- 常规补全：$\rho\mapsto\Lambda_\rho(t)$ 在 $[0,1]$ 上连续（$M$ 判别法，$\lvert\rho^n\sin(2nt)/n^2\rvert\le1/n^2$），
端点 $\rho=1$ 处的值 $\Lambda(t)$ 才能接上径向导数的单调性。 -/
theorem continuousOn_lobachevskyRho_radial (t : ℝ) :
    ContinuousOn (fun r => lobachevskyRho r t) (Icc 0 1) := by
  have hsum : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have h := (summable_nat_add_iff 1).mpr
      (summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    simpa [Nat.cast_add, Nat.cast_one] using h
  unfold lobachevskyRho
  refine continuousOn_const.mul (continuousOn_tsum (u := fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2)
    (fun n => ?_) hsum (fun n r hr => ?_))
  · exact (by fun_prop : Continuous fun r : ℝ => r ^ (n + 1) * Real.sin (2 * ((n : ℝ) + 1) * t) /
      ((n : ℝ) + 1) ^ 2).continuousOn
  · rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_nonneg hr.1,
      abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 2)]
    have hr1 : r ^ (n + 1) ≤ 1 := pow_le_one₀ hr.1 hr.2
    have hs : |Real.sin (2 * ((n : ℝ) + 1) * t)| ≤ 1 := Real.abs_sin_le_one _
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc r ^ (n + 1) * |Real.sin (2 * ((n : ℝ) + 1) * t)| ≤ 1 * 1 :=
          mul_le_mul hr1 hs (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- 第 447 行：$0\le\rho\le1$ 时 $\Lambda_\rho(t)\le\Lambda_+(t)$。 -/
theorem lobachevskyRho_le_lobPlus {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (t : ℝ) :
    lobachevskyRho ρ t ≤ lobPlus t := by
  rcases le_total 0 (Real.sin (2 * t)) with hs | hs
  · have hmono : MonotoneOn (fun r => lobachevskyRho r t) (Icc 0 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun r => lobRhoRadial r t)
        (convex_Icc 0 1) (continuousOn_lobachevskyRho_radial t) ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx ⊢
        exact (hasDerivAt_lobachevskyRho_radial hx.1 hx.2).hasDerivWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact lobRhoRadial_nonneg hx.1.le hx.2 hs
    have h : lobachevskyRho ρ t ≤ lobachevskyRho 1 t := hmono ⟨h0, h1⟩ ⟨zero_le_one, le_rfl⟩ h1
    rw [lobachevskyRho_one] at h
    exact h.trans (le_max_left _ _)
  · have hanti : AntitoneOn (fun r => lobachevskyRho r t) (Icc 0 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun r => lobRhoRadial r t)
        (convex_Icc 0 1) (continuousOn_lobachevskyRho_radial t) ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx ⊢
        exact (hasDerivAt_lobachevskyRho_radial hx.1 hx.2).hasDerivWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact lobRhoRadial_nonpos hx.1.le hx.2 hs
    have h : lobachevskyRho ρ t ≤ lobachevskyRho 0 t :=
      hanti ⟨le_rfl, zero_le_one⟩ ⟨h0, h1⟩ h0
    rw [lobachevskyRho_zero] at h
    exact h.trans (le_max_right _ _)

/-! ### 第 449 至 452 行：第四行角为 $\pi$

原文：「先设第四行角为 $\pi$，余下七角之和为 $2\pi$。取 $\lambda=\log\sqrt3$，在 $E_\rho$ 的配对表达式中每对减去 $\lambda(x_i+y_j)$ 并加回
$3\pi\lambda$，固定列角 $t$ 对三个自由行取上界，再由 $\Lambda$ 的周期性与 $4\Lambda_+(t)-2\Lambda(t)=2|\Lambda(t)|$，得
$E_\rho\le\sup_{s,t}Q(s,t)$」。

第 449 行的配对表达式写得很省。这里写成十二项平均：第四行角为 $\pi$ 时 $\Lambda_\rho(\pi)=0$、$\Lambda(\pi+y_j)=\Lambda(y_j)$，
$E_\rho$ 等于 $\frac1{12}\sum_{i\le3,j\le4}[3\Lambda_\rho(x_i)+4\Lambda_\rho(y_j)-2\Lambda(y_j)-6\Lambda(x_i+y_j)]$；每项减去
$\lambda(3x_i+4y_j)$，十二项的平均是 $\lambda\cdot2\pi$，所以加回 $2\pi\lambda$（mpmath 在随机配置上核过这个恒等式）。
原稿的「加回 $3\pi\lambda$」按四个完美匹配取平均来读：每个匹配的四个配对角和之和是 $S=3\pi$；含第四行角 $\pi$ 的配对
$\Lambda_\rho(\pi)+\Lambda_\rho(y)-2\Lambda(\pi+y)-\lambda(\pi+y)$ 比不含 $\pi$ 的写法多扣 $\lambda\pi$，常数由 $3\pi\lambda$ 变成 $Q$ 里的
$2\pi\lambda$。这是本文件对第 449 行的重建，原稿没有写中间式。 -/

/-- $\Lambda_\rho(\pi)=0$。 -/
theorem lobachevskyRho_pi (ρ : ℝ) : lobachevskyRho ρ π = 0 := by
  have h : ∀ n : ℕ, Real.sin (2 * ((n : ℝ) + 1) * π) = 0 := fun n => by
    rw [show 2 * ((n : ℝ) + 1) * π = ((2 * (n + 1) : ℕ) : ℝ) * π by push_cast; ring]
    exact Real.sin_nat_mul_pi _
  unfold lobachevskyRho
  simp [h]

/-- 第 449 行：第四行角为 $\pi$、总角 $3\pi$ 时，$E_\rho$ 的十二项平均写法。 -/
theorem eRho_pi_end_eq (ρ : ℝ) {x y : Fin 4 → ℝ} (hx3 : x 3 = π) (hS : totalAngle x y = 3 * π) :
    eRho ρ x y = 1 / 12 * ∑ i : Fin 3, ∑ j : Fin 4,
      (3 * lobachevskyRho ρ (x i.castSucc) + 4 * lobachevskyRho ρ (y j) - 2 * lobachevsky (y j) -
        6 * lobachevsky (x i.castSucc + y j) - lamSix * (3 * x i.castSucc + 4 * y j)) + 2 * π * lamSix := by
  have hS' : x 0 + x 1 + x 2 + (y 0 + y 1 + y 2 + y 3) = 2 * π := by
    have h := hS
    unfold totalAngle at h
    simp only [Fin.sum_univ_four] at h
    rw [hx3] at h
    linarith
  have hπ : ∀ j : Fin 4, lobachevsky (π + y j) = lobachevsky (y j) := fun j => by
    rw [add_comm, lobachevsky_add_pi]
  have e0 : Fin.castSucc (0 : Fin 3) = (0 : Fin 4) := rfl
  have e1 : Fin.castSucc (1 : Fin 3) = (1 : Fin 4) := rfl
  have e2 : Fin.castSucc (2 : Fin 3) = (2 : Fin 4) := rfl
  unfold eRho
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, e0, e1, e2, hx3, lobachevskyRho_pi, hπ]
  linear_combination lamSix * hS'

/-- 第 449 行：$4\Lambda_+(t)-2\Lambda(t)=2\lvert\Lambda(t)\rvert$。 -/
theorem four_lobPlus_sub (t : ℝ) : 4 * lobPlus t - 2 * lobachevsky t = 2 * |lobachevsky t| := by
  unfold lobPlus
  rcases le_total 0 (lobachevsky t) with h | h
  · rw [max_eq_left h, abs_of_nonneg h]
    ring
  · rw [max_eq_right h, abs_of_nonpos h]
    ring

/-- 第 449 行：十二项中的每一项（加回 $2\pi\lambda$ 后）不超过 $Q(s,t)$，$0\le\rho\le1$。 -/
theorem pi_end_term_le_piEndQ {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (s t : ℝ) :
    3 * lobachevskyRho ρ s + 4 * lobachevskyRho ρ t - 2 * lobachevsky t - 6 * lobachevsky (s + t) -
        lamSix * (3 * s + 4 * t) + 2 * π * lamSix ≤ piEndQ s t := by
  have hA := lobachevskyRho_le_lobPlus h0 h1 s
  have hB := lobachevskyRho_le_lobPlus h0 h1 t
  have hC := four_lobPlus_sub t
  unfold piEndQ
  linarith

/-- 第 449 行「$E_\rho\le\sup_{s,t}Q(s,t)$」：十二项的平均不超过某一项，取到的 $(s,t)$ 是某个 $(x_i,y_j)$。 -/
theorem eRho_le_piEndQ {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {x y : Fin 4 → ℝ} (hx3 : x 3 = π)
    (hS : totalAngle x y = 3 * π) :
    ∃ i : Fin 3, ∃ j : Fin 4, eRho ρ x y ≤ piEndQ (x i.castSucc) (y j) := by
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3 × Fin 4))
    (fun p => piEndQ (x p.1.castSucc) (y p.2)) ⟨(0, 0), Finset.mem_univ _⟩
  refine ⟨p.1, p.2, ?_⟩
  rw [eRho_pi_end_eq ρ hx3 hS]
  have hgen : ∀ (g : Fin 3 → Fin 4 → ℝ) (c M : ℝ), (∀ i j, g i j + c ≤ M) →
      1 / 12 * ∑ i : Fin 3, ∑ j : Fin 4, g i j + c ≤ M := by
    intro g c M hg
    have hsum : ∑ i : Fin 3, ∑ j : Fin 4, (g i j + c) ≤ ∑ i : Fin 3, ∑ j : Fin 4, M :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hg i j
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    norm_num at hsum
    linarith
  refine hgen (fun i j => 3 * lobachevskyRho ρ (x i.castSucc) + 4 * lobachevskyRho ρ (y j) -
    2 * lobachevsky (y j) - 6 * lobachevsky (x i.castSucc + y j) -
    lamSix * (3 * x i.castSucc + 4 * y j)) (2 * π * lamSix)
    (piEndQ (x p.1.castSucc) (y p.2)) ?_
  intro i j
  exact (pi_end_term_le_piEndQ h0 h1 (x i.castSucc) (y j)).trans (hp (i, j) (Finset.mem_univ _))

/-! ### 第 456 行：情形 $0\le s,t\le\pi/2$

原文：「由 $\Lambda\ge 0$ 及 $\Lambda$ 在 $[0,\pi/2]$ 上凹，有 $3\Lambda(s)+2\Lambda(t)\le 3(\Lambda(s)+\Lambda(t))\le 6\Lambda(w/2)$，于是
$Q\le 2\pi\lambda+3(g(w)-\lambda w)$。由第 4 节 $g'$ 先增后减且 $g'(2\pi/3)=\lambda$ 位于减段，$g(w)-\lambda w$ 的最大值必取于 $0$
或 $2\pi/3$，对应上界 $2\pi\lambda$ 与 $3g(2\pi/3)=8A$ 均小于 $41/10$（利用 $1/2<\lambda<3/5$ 与 $A<51/100$）。」 -/

/-- 第 456 行：$\Lambda$ 在 $[0,\pi/2]$ 上凹（$\Lambda''=-\cot$）。 -/
theorem concaveOn_lobachevsky : ConcaveOn ℝ (Icc 0 (π / 2)) lobachevsky := by
  have hF : ∀ x ∈ Ioo (0 : ℝ) (π / 2),
      HasDerivAt (fun y => -Real.log (2 * Real.sin y)) (-(Real.cos x / Real.sin x)) x := by
    intro x hx
    have hs : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
    have h := (((Real.hasDerivAt_sin x).const_mul 2).log (by positivity)).neg
    convert h using 1
    field_simp
  have hL : ∀ x ∈ Ioo (0 : ℝ) (π / 2), HasDerivAt lobachevsky (-Real.log (2 * Real.sin x)) x := by
    intro x hx
    have hs : Real.sin x ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])).ne'
    have h := hasDerivAt_lobachevsky hs
    rwa [Real.log_abs] at h
  have hdeq : ∀ x ∈ Ioo (0 : ℝ) (π / 2), deriv lobachevsky x = -Real.log (2 * Real.sin x) :=
    fun x hx => (hL x hx).deriv
  have hev : ∀ x ∈ Ioo (0 : ℝ) (π / 2),
      deriv lobachevsky =ᶠ[nhds x] fun y => -Real.log (2 * Real.sin y) := fun x hx =>
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) (fun y hy => hdeq y hy)
  refine concaveOn_of_deriv2_nonpos (convex_Icc 0 (π / 2)) continuous_lobachevsky.continuousOn
    ?_ ?_ ?_
  · rw [interior_Icc]
    intro x hx
    exact (hL x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    exact ((hF x hx).differentiableAt.congr_of_eventuallyEq (hev x hx)).differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    show deriv (deriv lobachevsky) x ≤ 0
    rw [(hev x hx).deriv_eq, (hF x hx).deriv]
    have hs : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
    have hc : 0 ≤ Real.cos x :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], hx.2.le⟩
    exact neg_nonpos.mpr (div_nonneg hc hs.le)

/-- 第 456 行：$3\Lambda(s)+2\Lambda(t)\le3(\Lambda(s)+\Lambda(t))\le6\Lambda(w/2)$。 -/
theorem three_lob_add_two_lob_le {s t : ℝ} (hs : s ∈ Icc 0 (π / 2)) (ht : t ∈ Icc 0 (π / 2)) :
    3 * lobachevsky s + 2 * lobachevsky t ≤ 3 * (lobachevsky s + lobachevsky t) ∧
      3 * (lobachevsky s + lobachevsky t) ≤ 6 * lobachevsky ((s + t) / 2) := by
  have hT := lobachevsky_nonneg ht.1 ht.2
  have hc := concaveOn_lobachevsky.2 hs ht (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hc
  have e : (1 / 2 : ℝ) * s + 1 / 2 * t = (s + t) / 2 := by ring
  rw [e] at hc
  constructor
  · linarith
  · linarith

/-- 第 456 行：$Q\le2\pi\lambda+3(g(w)-\lambda w)$。 -/
theorem piEndQ_le_case_one {s t : ℝ} (hs : s ∈ Icc 0 (π / 2)) (ht : t ∈ Icc 0 (π / 2)) :
    piEndQ s t ≤ 2 * π * lamSix + 3 * (gFun (s + t) - lamSix * (s + t)) := by
  have h3 := three_lob_add_two_lob_le hs ht
  have hlam : 0 ≤ lamSix := by linarith [lamSix_bounds.1]
  have hsL : lobPlus s = lobachevsky s := max_eq_left (lobachevsky_nonneg hs.1 hs.2)
  have htL : |lobachevsky t| = lobachevsky t := abs_of_nonneg (lobachevsky_nonneg ht.1 ht.2)
  have hlt : 0 ≤ lamSix * t := mul_nonneg hlam ht.1
  unfold piEndQ gFun
  rw [hsL, htL]
  nlinarith [h3.1, h3.2, hlt]

/-- 第 456 行「由第 4 节 $g'$ 先增后减」（第 290 行：$g''$ 先正后负，变号点在 $\pi/2$ 左侧）。
这一单调性可由 `Pairing.lean` 的 `gDeriv_deriv_sign`（$g''$ 的符号）经导数的符号推出。 -/
theorem gFun_deriv_shape :
    ∃ w₀ ∈ Ioo 0 (π / 2), StrictMonoOn gDeriv (Ioc 0 w₀) ∧ StrictAntiOn gDeriv (Ico w₀ π) := by
  obtain ⟨w₀, h0, h1, hpos, hneg⟩ := gDeriv_deriv_sign
  refine ⟨w₀, ⟨h0, h1⟩, ?_, ?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Ioc 0 w₀)
    · intro x hx
      exact (hasDerivAt_gDeriv hx.1 (by linarith [hx.2, Real.pi_pos])).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      rw [(hasDerivAt_gDeriv hx.1 (by linarith [hx.2, Real.pi_pos])).deriv]
      exact hpos x hx.1 hx.2
  · apply strictAntiOn_of_deriv_neg (convex_Ico w₀ π)
    · intro x hx
      exact (hasDerivAt_gDeriv (by linarith [hx.1, h0]) hx.2).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      rw [(hasDerivAt_gDeriv (by linarith [hx.1, h0]) hx.2).deriv]
      exact hneg x hx.1 hx.2

/-- 第 456 行：$g'(2\pi/3)=\log(8\cdot\frac{\sqrt3}{2}\cdot\frac14)=\log\sqrt3=\lambda$。 -/
theorem gDeriv_two_pi_div_three : gDeriv (2 * π / 3) = lamSix := by
  unfold gDeriv lamSix
  rw [show 2 * π / 3 / 2 = π / 3 by ring, Real.sin_pi_div_three, Real.cos_pi_div_three]
  congr 1
  ring

/-- 第 456 行：$[0,\pi]$ 上 $g(w)-\lambda w$ 的最大值取于 $0$ 或 $2\pi/3$。原稿第 456 行「$g'(2\pi/3)=\lambda$ 位于减段」使
$g'-\lambda$ 在 $(2\pi/3,\pi)$ 上为负，$g(w)-\lambda w$ 在该段严格递减；右端点 $w=\pi$ 处的值 $-\pi\lambda<0$ 因此不会是最大值。 -/
theorem gFun_sub_le_max {w : ℝ} (hw : w ∈ Icc 0 π) :
    gFun w - lamSix * w ≤ max 0 (gFun (2 * π / 3) - lamSix * (2 * π / 3)) := by
  obtain ⟨w₀, hw₀, hmono, hanti⟩ := gFun_deriv_shape
  have hpi := Real.pi_pos
  have hcπ : 2 * π / 3 < π := by linarith
  have hw₀c : w₀ < 2 * π / 3 := by linarith [hw₀.2]
  have hu' : ∀ x ∈ Ioo (0 : ℝ) π,
      HasDerivAt (fun y => gFun y - lamSix * y) (gDeriv x - lamSix) x := by
    intro x hx
    have h := (hasDerivAt_gFun hx.1 hx.2).sub ((hasDerivAt_id' x).const_mul lamSix)
    convert h using 1
    simp [gDeriv]
  have hgcont : Continuous gFun := by
    unfold gFun
    exact ((continuous_lobachevsky.comp (continuous_id.div_const 2)).const_mul 2).sub
      (continuous_lobachevsky.const_mul 2)
  have hfcont : Continuous (fun y => gFun y - lamSix * y) :=
    hgcont.sub (continuous_const.mul continuous_id)
  have hc0 : (0 : ℝ) ≤ 2 * π / 3 := by positivity
  obtain ⟨m, hm, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π / 3)).exists_isMaxOn
    (nonempty_Icc.mpr hc0) hfcont.continuousOn
  have hmax' : ∀ x ∈ Icc (0 : ℝ) (2 * π / 3), gFun x - lamSix * x ≤ gFun m - lamSix * m :=
    fun x hx => isMaxOn_iff.mp hmax x hx
  -- 极大点只能在端点
  have hm_end : m = 0 ∨ m = 2 * π / 3 := by
    rcases eq_or_lt_of_le hm.1 with h0 | h0
    · exact Or.inl h0.symm
    rcases eq_or_lt_of_le hm.2 with h1 | h1
    · exact Or.inr h1
    exfalso
    have hmI : m ∈ Ioo (0 : ℝ) π := ⟨h0, by linarith⟩
    have hloc : IsLocalMax (fun y => gFun y - lamSix * y) m :=
      hmax.isLocalMax (Icc_mem_nhds h0 h1)
    have hd0 := hloc.hasDerivAt_eq_zero (hu' m hmI)
    have hpos : ∀ x ∈ Ioo m (2 * π / 3), 0 < gDeriv x - lamSix := by
      intro x hx
      by_cases hxw : x < w₀
      · have hmx : gDeriv m < gDeriv x :=
          hmono ⟨h0, by linarith [hx.1]⟩ ⟨by linarith [hx.1, hm.1], hxw.le⟩ hx.1
        linarith
      · rw [not_lt] at hxw
        have hgt : gDeriv (2 * π / 3) < gDeriv x :=
          hanti ⟨hxw, by linarith [hx.2]⟩ ⟨hw₀c.le, hcπ⟩ hx.2
        rw [gDeriv_two_pi_div_three] at hgt
        linarith
    have hmono_u : StrictMonoOn (fun y => gFun y - lamSix * y) (Icc m (2 * π / 3)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hfcont.continuousOn
      intro x hx
      rw [interior_Icc] at hx
      rw [(hu' x ⟨by linarith [hx.1, hm.1], by linarith [hx.2]⟩).deriv]
      exact hpos x hx
    have hlt := hmono_u ⟨le_rfl, h1.le⟩ ⟨h1.le, le_rfl⟩ h1
    have hle := hmax' (2 * π / 3) ⟨hc0, le_rfl⟩
    linarith
  -- 在 [0, 2π/3] 上：u(w) ≤ max(u 0, u(2π/3))，且 u 0 = 0
  have hu0 : gFun 0 - lamSix * 0 = 0 := by rw [gFun_zero]; ring
  have hleft : ∀ x ∈ Icc (0 : ℝ) (2 * π / 3),
      gFun x - lamSix * x ≤ max 0 (gFun (2 * π / 3) - lamSix * (2 * π / 3)) := by
    intro x hx
    have hxm := hmax' x hx
    rcases hm_end with h | h
    · rw [h] at hxm
      rw [hu0] at hxm
      exact hxm.trans (le_max_left _ _)
    · rw [h] at hxm
      exact hxm.trans (le_max_right _ _)
  -- 在 [2π/3, π] 上单调递减
  have hanti_u : StrictAntiOn (fun y => gFun y - lamSix * y) (Icc (2 * π / 3) π) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hfcont.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(hu' x ⟨by linarith [hx.1], hx.2⟩).deriv]
    have hgx : gDeriv x < gDeriv (2 * π / 3) :=
      hanti ⟨by linarith [hw₀c], hcπ⟩ ⟨by linarith [hx.1, hw₀c], hx.2⟩ hx.1
    rw [gDeriv_two_pi_div_three] at hgx
    linarith
  rcases le_total w (2 * π / 3) with hw1 | hw1
  · exact hleft w ⟨hw.1, hw1⟩
  · have := hanti_u.antitoneOn ⟨le_rfl, hcπ.le⟩ ⟨hw1, hw.2⟩ hw1
    exact this.trans (hleft _ ⟨hc0, le_rfl⟩)

/-- 第 456 行：$3g(2\pi/3)=12B=8A$。 -/
theorem three_gFun_two_pi_div_three : 3 * gFun (2 * π / 3) = 8 * lobachevsky (π / 6) := by
  have h1 : lobachevsky (2 * π / 3) = -lobachevsky (π / 3) := by
    have h := lobachevsky_add_pi (-(π / 3))
    rw [show -(π / 3) + π = 2 * π / 3 by ring, lobachevsky_neg] at h
    exact h
  have h2 := lobachevsky_pi_div_three
  unfold gFun
  rw [show 2 * π / 3 / 2 = π / 3 by ring]
  linarith

/-- 第 456 行：$2\pi\lambda<41/10$ 与 $8A<41/10$。 -/
theorem case_one_nums : 2 * π * lamSix < 41 / 10 ∧ 8 * lobachevsky (π / 6) < 41 / 10 := by
  have hl := lamSix_bounds.2
  have hl0 : 0 ≤ lamSix := by linarith [lamSix_bounds.1]
  have hp := pi_bounds_manuscript.2
  have hA := lobachevsky_pi_div_six_lt
  constructor
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 22 / 7 - π) hl0]
  · linarith

/-- 第 456 行的结论：$0\le s,t\le\pi/2$ 时 $Q<41/10$。 -/
theorem piEndQ_lt_case_one {s t : ℝ} (hs : s ∈ Icc 0 (π / 2)) (ht : t ∈ Icc 0 (π / 2)) :
    piEndQ s t < 41 / 10 := by
  have h1 := piEndQ_le_case_one hs ht
  have hw : s + t ∈ Icc 0 π := ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2, Real.pi_pos]⟩
  have h2 := gFun_sub_le_max hw
  have h3 := three_gFun_two_pi_div_three
  have hk := case_one_nums
  have hM : 3 * (gFun (s + t) - lamSix * (s + t)) ≤
      3 * max 0 (gFun (2 * π / 3) - lamSix * (2 * π / 3)) := by linarith [h2]
  rcases le_total 0 (gFun (2 * π / 3) - lamSix * (2 * π / 3)) with hX0 | hX0
  · rw [max_eq_right hX0] at hM
    nlinarith [hk.2, h3]
  · rw [max_eq_left hX0] at hM
    linarith [hk.1]

/-! ### 第 457 行：情形 $w\ge\pi$

原文：「若 $w\ge\pi$，前三项和至多 $5A$。当 $\pi\le w\le 3\pi/2$ 时 $-\Lambda(w)\le 0$，得 $Q\le 5A-\pi\lambda<41/10$；当
$3\pi/2\le w\le 2\pi$ 时 $-\Lambda(w)\le A$，得 $Q\le 11A-5\pi\lambda/2<41/10$。」 -/

/-- 第 457 行「前三项和至多 $5A$」：$3\Lambda_+(s)+2\lvert\Lambda(t)\rvert-\lambda t\le5A$（$t\ge0$）。 -/
theorem piEndQ_first_terms_le {s t : ℝ} (ht : 0 ≤ t) :
    3 * lobPlus s + 2 * |lobachevsky t| - lamSix * t ≤ 5 * lobachevsky (π / 6) := by
  have hA := lobachevsky_pi_div_six_pos
  have hlam : 0 ≤ lamSix := by linarith [lamSix_bounds.1]
  have h1 : lobPlus s ≤ lobachevsky (π / 6) := by
    unfold lobPlus
    exact max_le ((le_abs_self _).trans (abs_lobachevsky_le s)) hA.le
  have h2 := abs_lobachevsky_le t
  have h3 : 0 ≤ lamSix * t := mul_nonneg hlam ht
  linarith

/-- 第 457 行：$\pi\le w\le3\pi/2$ 时 $\Lambda(w)\ge0$（周期性与 $[0,\pi/2]$ 上 $\Lambda\ge0$）。 -/
theorem lobachevsky_nonneg_of_mem_pi {w : ℝ} (hw : w ∈ Icc π (3 * π / 2)) : 0 ≤ lobachevsky w := by
  have h := lobachevsky_add_pi (w - π)
  rw [sub_add_cancel] at h
  rw [h]
  exact lobachevsky_nonneg (by linarith [hw.1]) (by linarith [hw.2])

/-- 第 457 行：$\pi\le w\le3\pi/2$ 时 $Q\le5A-\pi\lambda$。 -/
theorem piEndQ_le_case_two_low {s t : ℝ} (ht : 0 ≤ t) (hw : s + t ∈ Icc π (3 * π / 2)) :
    piEndQ s t ≤ 5 * lobachevsky (π / 6) - π * lamSix := by
  have h1 := piEndQ_first_terms_le (s := s) ht
  have h2 := lobachevsky_nonneg_of_mem_pi hw
  have hlam : 0 ≤ lamSix := by linarith [lamSix_bounds.1]
  have h3 : lamSix * π ≤ lamSix * (s + t) := mul_le_mul_of_nonneg_left hw.1 hlam
  unfold piEndQ
  linarith

/-- 第 457 行：$3\pi/2\le w\le2\pi$ 时 $Q\le11A-5\pi\lambda/2$。 -/
theorem piEndQ_le_case_two_high {s t : ℝ} (ht : 0 ≤ t) (hw : s + t ∈ Icc (3 * π / 2) (2 * π)) :
    piEndQ s t ≤ 11 * lobachevsky (π / 6) - 5 * π * lamSix / 2 := by
  have h1 := piEndQ_first_terms_le (s := s) ht
  have h2 := (abs_le.mp (abs_lobachevsky_le (s + t))).1
  have hlam : 0 ≤ lamSix := by linarith [lamSix_bounds.1]
  have h3 : lamSix * (3 * π / 2) ≤ lamSix * (s + t) := mul_le_mul_of_nonneg_left hw.1 hlam
  unfold piEndQ
  linarith

/-- 第 457 行：$5A-\pi\lambda<41/10$、$11A-5\pi\lambda/2<41/10$。 -/
theorem case_two_nums :
    5 * lobachevsky (π / 6) - π * lamSix < 41 / 10 ∧ 11 * lobachevsky (π / 6) - 5 * π * lamSix / 2 < 41 / 10 := by
  have hA := lobachevsky_pi_div_six_lt
  have hl := lamSix_bounds.1
  have hp := pi_bounds_manuscript.1
  have hpl : 157 / 50 * (1 / 2) ≤ π * lamSix :=
    mul_le_mul hp.le hl.le (by norm_num) (by linarith [Real.pi_pos])
  constructor
  · linarith
  · linarith

/-! ### 第 458 行：情形 $w\le\pi$ 且 $s,t$ 至少其一大于 $\pi/2$

原文：「必有 $3\Lambda_+(s)+2|\Lambda(t)|-\lambda t\le 3A$（$s\ge\pi/2$ 时 $\Lambda_+(s)=0$；$t\ge 2\pi/3$ 时 $\lambda t\ge\pi/3>2A$；
$\pi/2\le t\le 2\pi/3$ 时 $2|\Lambda(t)|\le 2(t-\pi/2)\log 2\le(t/2)\log 2<\lambda t$）。余项 $h_1(w)=-6\Lambda(w)-3\lambda w+2\pi\lambda$ 在
$[\pi/2,\pi]$ 上凹，且 $h_1'(3\pi/4)=3(\log 2-\lambda)>0$、$h_1'(5\pi/6)=-3\lambda<0$。用 $3\pi/4$ 处切线控制得
$h_1(w)\le 6C-(\pi/4)\log(3/2)<6C-\pi/12$，故 $Q\le 3A+6C-\pi/12<41/10$。」

「用 $3\pi/4$ 处切线控制」：两点导数异号说明凹函数 $h_1$ 的最大点落在 $[3\pi/4,5\pi/6]$，切线在这一段的右端
$5\pi/6$ 处取值 $h_1(3\pi/4)+3(\log2-\lambda)\pi/12=6C-(\pi/4)\log(3/2)$。若在整个 $[\pi/2,\pi]$ 上用切线，右端 $w=\pi$ 处为
$6C-(\pi/4)\log(9/8)\approx2.655$，推不出 $41/10$。原稿没写「最大点落在 $[3\pi/4,5\pi/6]$」这一步，与第 4 节第 290 行同一做法，
这里补成 `piEndH_le_mid`。 -/

/-- 第 458 行：$s\ge\pi/2$（且 $s\le\pi$）时 $\Lambda_+(s)=0$。 -/
theorem lobPlus_eq_zero_of_mem {s : ℝ} (hs : s ∈ Icc (π / 2) π) : lobPlus s = 0 := by
  have h := lobachevsky_add_pi (-s)
  rw [show -s + π = π - s by ring, lobachevsky_neg] at h
  have hnn : 0 ≤ lobachevsky (π - s) :=
    lobachevsky_nonneg (by linarith [hs.2]) (by linarith [hs.1])
  have hle : lobachevsky s ≤ 0 := by linarith
  unfold lobPlus
  exact max_eq_right hle

/-- 第 458 行：$t\ge2\pi/3$ 时 $\lambda t\ge\pi/3>2A$。 -/
theorem lam_mul_ge_of_ge {t : ℝ} (ht : 2 * π / 3 ≤ t) :
    π / 3 ≤ lamSix * t ∧ 2 * lobachevsky (π / 6) < π / 3 := by
  have hl := lamSix_bounds.1
  have hA := lobachevsky_pi_div_six_lt
  have hp := pi_bounds_manuscript.1
  have ht0 : 0 ≤ t := by linarith [Real.pi_pos]
  constructor
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ lamSix - 1 / 2) ht0]
  · linarith

/-- 第 458 行：$\pi/2\le t\le2\pi/3$ 时 $2\lvert\Lambda(t)\rvert\le2(t-\pi/2)\log2\le(t/2)\log2<\lambda t$。 -/
theorem abs_lob_chain {t : ℝ} (ht : t ∈ Icc (π / 2) (2 * π / 3)) :
    2 * |lobachevsky t| ≤ 2 * (t - π / 2) * Real.log 2 ∧
      2 * (t - π / 2) * Real.log 2 ≤ t / 2 * Real.log 2 ∧ t / 2 * Real.log 2 < lamSix * t := by
  have hpi := Real.pi_pos
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hsub := lobachevsky_sub (π / 2) t
  rw [lobachevsky_pi_div_two] at hsub
  have hsin : ∀ u ∈ Icc (π / 2) t, 1 / 2 ≤ Real.sin u := by
    intro u hu
    have h := Real.sin_le_sin_of_le_of_le_pi_div_two (x := π / 3) (y := π - u)
      (by linarith) (by linarith [hu.1, hu.2, ht.2]) (by linarith [hu.1, hu.2, ht.2])
    rw [Real.sin_pi_sub, Real.sin_pi_div_three] at h
    have hs3 := sqrt_three_bounds.1
    linarith
  have hnonneg : ∫ w in (π / 2)..t, Real.log |2 * Real.sin w| ≥ 0 := by
    apply intervalIntegral.integral_nonneg ht.1
    intro u hu
    have hs := hsin u hu
    rw [abs_of_pos (by linarith : (0 : ℝ) < 2 * Real.sin u)]
    exact Real.log_nonneg (by linarith)
  have hupper : ∫ w in (π / 2)..t, Real.log |2 * Real.sin w| ≤ (t - π / 2) * Real.log 2 := by
    have h := intervalIntegral.integral_mono_on ht.1 (intervalIntegrable_log_abs_two_sin _ _)
      (intervalIntegrable_const (c := Real.log 2)) (fun u hu => by
        have hs1 : Real.sin u ≤ 1 := Real.sin_le_one u
        have hs := hsin u hu
        rw [abs_of_pos (by linarith : (0 : ℝ) < 2 * Real.sin u)]
        exact Real.log_le_log (by linarith) (by linarith))
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  have hlamt : lamSix * t = Real.log 3 / 2 * t := by
    unfold lamSix
    rw [Real.log_sqrt (by norm_num)]
  have ht0 : 0 < t := by linarith [ht.1]
  have hlog23 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have hz : |lobachevsky t| = ∫ w in (π / 2)..t, Real.log |2 * Real.sin w| := by
      rw [show lobachevsky t = -(∫ w in (π / 2)..t, Real.log |2 * Real.sin w|) by linarith,
        abs_neg, abs_of_nonneg hnonneg]
    rw [hz]
    linarith
  · nlinarith [ht.2, hlog2, mul_nonneg (by linarith [ht.2] : (0 : ℝ) ≤ π - 3 * t / 2) hlog2]
  · rw [hlamt]
    nlinarith [mul_pos ht0 (sub_pos.mpr hlog23)]

/-- 第 458 行：$w\le\pi$ 且 $s,t$ 至少其一大于 $\pi/2$ 时，$3\Lambda_+(s)+2\lvert\Lambda(t)\rvert-\lambda t\le3A$。 -/
theorem case_three_first_terms_le {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π) (hw : s + t ≤ π)
    (hbig : π / 2 < s ∨ π / 2 < t) :
    3 * lobPlus s + 2 * |lobachevsky t| - lamSix * t ≤ 3 * lobachevsky (π / 6) := by
  have hA := lobachevsky_pi_div_six_pos
  have hlam : 0 ≤ lamSix := by linarith [lamSix_bounds.1]
  have ht0 : 0 ≤ t := ht.1
  have h2 := abs_lobachevsky_le t
  rcases hbig with hbs | hbt
  · have h0 := lobPlus_eq_zero_of_mem ⟨hbs.le, by linarith [hs.2, ht.1]⟩
    rw [h0]
    have h3 : 0 ≤ lamSix * t := mul_nonneg hlam ht0
    linarith
  · have h1 : lobPlus s ≤ lobachevsky (π / 6) := by
      unfold lobPlus
      exact max_le ((le_abs_self _).trans (abs_lobachevsky_le s)) hA.le
    have hmain : 2 * |lobachevsky t| - lamSix * t ≤ 0 := by
      rcases le_total (2 * π / 3) t with ht2 | ht2
      · obtain ⟨h3, h4⟩ := lam_mul_ge_of_ge ht2
        linarith
      · obtain ⟨h5, h6, h7⟩ := abs_lob_chain ⟨le_of_lt hbt, ht2⟩
        linarith
    linarith

/-- 本模块内部：$h_1$ 连续。 -/
private theorem s6a_continuous_piEndH : Continuous piEndH := by
  unfold piEndH
  exact ((continuous_const.mul continuous_lobachevsky).sub (continuous_const.mul continuous_id)).add
    continuous_const

/-- 本模块内部：$\lambda=\tfrac12\log3$。 -/
private theorem s6a_lamSix_eq : lamSix = Real.log 3 / 2 := by
  unfold lamSix
  rw [Real.log_sqrt (by norm_num)]

/-- 本模块内部：$\lambda<\log2$（由 $\log3<\log4=2\log2$）。 -/
private theorem s6a_lamSix_lt_log_two : lamSix < Real.log 2 := by
  have h1 : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  have h2 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [s6a_lamSix_eq]
  linarith

/-- 本模块内部：$h_1'(w)=6\log\lvert2\sin w\rvert-3\lambda$（$\sin w\ne0$）。 -/
private theorem s6a_hasDerivAt_piEndH {w : ℝ} (hw : Real.sin w ≠ 0) :
    HasDerivAt piEndH (6 * Real.log |2 * Real.sin w| - 3 * lamSix) w := by
  have h := (((hasDerivAt_lobachevsky hw).const_mul (-6)).sub
    ((hasDerivAt_id' w).const_mul (3 * lamSix))).add_const (2 * π * lamSix)
  unfold piEndH
  convert h using 1
  ring

/-- 本模块内部：$h_1'(w)=6\log(2\sin w)-3\lambda$（$\sin w>0$）。 -/
private theorem s6a_hasDerivAt_piEndH_log {w : ℝ} (hw : 0 < Real.sin w) :
    HasDerivAt piEndH (6 * Real.log (2 * Real.sin w) - 3 * lamSix) w := by
  have h := s6a_hasDerivAt_piEndH hw.ne'
  rwa [Real.log_abs] at h

/-- 第 458 行：$h_1$ 在 $[\pi/2,\pi]$ 上凹（$\Lambda$ 在那里凸）。 -/
theorem concaveOn_piEndH : ConcaveOn ℝ (Icc (π / 2) π) piEndH := by
  have hF : ∀ x ∈ Ioo (π / 2) π,
      HasDerivAt (fun y => 6 * Real.log (2 * Real.sin y) - 3 * lamSix)
        (6 * (Real.cos x / Real.sin x)) x := by
    intro x hx
    have hs : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1, Real.pi_pos]) (by linarith [hx.2])
    have h := ((((Real.hasDerivAt_sin x).const_mul 2).log (by positivity)).const_mul 6).sub_const
      (3 * lamSix)
    convert h using 1
    field_simp
  have hL : ∀ x ∈ Ioo (π / 2) π,
      HasDerivAt piEndH (6 * Real.log (2 * Real.sin x) - 3 * lamSix) x := fun x hx =>
    s6a_hasDerivAt_piEndH_log (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1, Real.pi_pos])
      (by linarith [hx.2]))
  have hdeq : ∀ x ∈ Ioo (π / 2) π,
      deriv piEndH x = 6 * Real.log (2 * Real.sin x) - 3 * lamSix := fun x hx => (hL x hx).deriv
  have hev : ∀ x ∈ Ioo (π / 2) π, deriv piEndH =ᶠ[nhds x]
      fun y => 6 * Real.log (2 * Real.sin y) - 3 * lamSix := fun x hx =>
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) (fun y hy => hdeq y hy)
  refine concaveOn_of_deriv2_nonpos (convex_Icc _ _) s6a_continuous_piEndH.continuousOn ?_ ?_ ?_
  · rw [interior_Icc]
    intro x hx
    exact (hL x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    exact ((hF x hx).differentiableAt.congr_of_eventuallyEq (hev x hx)).differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    show deriv (deriv piEndH) x ≤ 0
    rw [(hev x hx).deriv_eq, (hF x hx).deriv]
    have hc : Real.cos x ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hx.1.le (by linarith [hx.2, Real.pi_pos])
    have hs : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1, Real.pi_pos]) (by linarith [hx.2])
    have hq : Real.cos x / Real.sin x ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc hs.le
    linarith

/-- $h_1$ 的导数 $6\log\lvert2\sin w\rvert-3\lambda$，前提 $\sin w\ne0$。 -/
theorem hasDerivAt_piEndH {w : ℝ} (hw : Real.sin w ≠ 0) :
    HasDerivAt piEndH (6 * Real.log |2 * Real.sin w| - 3 * lamSix) w := by
  exact s6a_hasDerivAt_piEndH hw

/-- 第 458 行：$h_1'(3\pi/4)=3(\log2-\lambda)>0$、$h_1'(5\pi/6)=-3\lambda<0$。 -/
theorem piEndH_deriv_values :
    6 * Real.log |2 * Real.sin (3 * π / 4)| - 3 * lamSix = 3 * (Real.log 2 - lamSix) ∧
      0 < 3 * (Real.log 2 - lamSix) ∧
      6 * Real.log |2 * Real.sin (5 * π / 6)| - 3 * lamSix = -3 * lamSix ∧ -3 * lamSix < 0 := by
  have hs34 : Real.sin (3 * π / 4) = Real.sqrt 2 / 2 := by
    rw [show 3 * π / 4 = π - π / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hs56 : Real.sin (5 * π / 6) = 1 / 2 := by
    rw [show 5 * π / 6 = π - π / 6 by ring, Real.sin_pi_sub, Real.sin_pi_div_six]
  have hlog34 : 6 * Real.log |2 * Real.sin (3 * π / 4)| = 3 * Real.log 2 := by
    rw [hs34, abs_of_pos (by positivity : (0 : ℝ) < 2 * (Real.sqrt 2 / 2)),
      show 2 * (Real.sqrt 2 / 2) = Real.sqrt 2 by ring, Real.log_sqrt (by norm_num)]
    ring
  have hlog56 : 6 * Real.log |2 * Real.sin (5 * π / 6)| = 0 := by
    rw [hs56, show 2 * (1 / 2 : ℝ) = 1 by norm_num, abs_one, Real.log_one]
    ring
  have hgap := s6a_lamSix_lt_log_two
  have hlam0 : 0 < lamSix := by linarith [lamSix_bounds.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hlog34]
    ring
  · linarith
  · rw [hlog56]
    ring
  · linarith

/-- 第 458 行（原稿省略的一步）：凹函数 $h_1$ 在 $[\pi/2,\pi]$ 上的值不超过它在 $[3\pi/4,5\pi/6]$ 上的某个值。 -/
theorem piEndH_le_mid {w : ℝ} (hw : w ∈ Icc (π / 2) π) :
    ∃ v ∈ Icc (3 * π / 4) (5 * π / 6), piEndH w ≤ piEndH v := by
  have hpi := Real.pi_pos
  have hl := lamSix_bounds.1
  have hcont := s6a_continuous_piEndH
  obtain ⟨m, hm, hmax⟩ := (isCompact_Icc (a := π / 2) (b := π)).exists_isMaxOn
    (nonempty_Icc.mpr (by linarith)) hcont.continuousOn
  have hmax' : ∀ x ∈ Icc (π / 2) π, piEndH x ≤ piEndH m := fun x hx => isMaxOn_iff.mp hmax x hx
  -- 3π/4 之前（π/2 < x ≤ 3π/4）导数为正
  have dpos : ∀ x, π / 2 < x → x ≤ 3 * π / 4 → 0 < 6 * Real.log (2 * Real.sin x) - 3 * lamSix := by
    intro x hx1 hx2
    have hsin : Real.sqrt 2 / 2 ≤ Real.sin x := by
      have h := Real.sin_le_sin_of_le_of_le_pi_div_two (x := π / 4) (y := π - x)
        (by linarith) (by linarith) (by linarith)
      rw [Real.sin_pi_sub, Real.sin_pi_div_four] at h
      exact h
    have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hlog : Real.log (Real.sqrt 2) ≤ Real.log (2 * Real.sin x) :=
      Real.log_le_log hsq (by linarith)
    rw [Real.log_sqrt (by norm_num)] at hlog
    have := s6a_lamSix_lt_log_two
    linarith
  -- 5π/6 之后（5π/6 ≤ x < π）导数为负
  have dneg : ∀ x, 5 * π / 6 ≤ x → x < π → 6 * Real.log (2 * Real.sin x) - 3 * lamSix < 0 := by
    intro x hx1 hx2
    have hsin : Real.sin x ≤ 1 / 2 := by
      have h := Real.sin_le_sin_of_le_of_le_pi_div_two (x := π - x) (y := π / 6)
        (by linarith) (by linarith) (by linarith)
      rw [Real.sin_pi_sub, Real.sin_pi_div_six] at h
      exact h
    have hpos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi (by linarith) hx2
    have hlog : Real.log (2 * Real.sin x) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    linarith
  have hmem : 3 * π / 4 ≤ m ∧ m ≤ 5 * π / 6 := by
    constructor
    · by_contra hlt
      rw [not_le] at hlt
      have hmono : StrictMonoOn piEndH (Icc m (3 * π / 4)) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn
        intro x hx
        rw [interior_Icc] at hx
        have hsx : 0 < Real.sin x :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1, hm.1]) (by linarith [hx.2])
        rw [(s6a_hasDerivAt_piEndH_log hsx).deriv]
        exact dpos x (by linarith [hx.1, hm.1]) hx.2.le
      have h1 := hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
      have h2 := hmax' (3 * π / 4) ⟨by linarith, by linarith⟩
      linarith
    · by_contra hlt
      rw [not_le] at hlt
      have hanti : StrictAntiOn piEndH (Icc (5 * π / 6) m) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn
        intro x hx
        rw [interior_Icc] at hx
        have hsx : 0 < Real.sin x :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, hm.2])
        rw [(s6a_hasDerivAt_piEndH_log hsx).deriv]
        exact dneg x hx.1.le (by linarith [hx.2, hm.2])
      have h1 := hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
      have h2 := hmax' (5 * π / 6) ⟨by linarith, by linarith⟩
      linarith
  exact ⟨m, ⟨hmem.1, hmem.2⟩, hmax' w hw⟩

/-- 第 458 行「用 $3\pi/4$ 处切线控制」：$[3\pi/4,5\pi/6]$ 上 $h_1(v)\le h_1(3\pi/4)+3(\log2-\lambda)(v-3\pi/4)$。 -/
theorem piEndH_le_tangent {v : ℝ} (hv : v ∈ Icc (3 * π / 4) (5 * π / 6)) :
    piEndH v ≤ piEndH (3 * π / 4) + 3 * (Real.log 2 - lamSix) * (v - 3 * π / 4) := by
  have hpi := Real.pi_pos
  have hcont := s6a_continuous_piEndH
  have hC : ∀ x ∈ Ioo (3 * π / 4) (5 * π / 6), deriv piEndH x ≤ 3 * (Real.log 2 - lamSix) := by
    intro x hx
    have hsx : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
    rw [(s6a_hasDerivAt_piEndH_log hsx).deriv]
    have hsle : Real.sin x ≤ Real.sqrt 2 / 2 := by
      have h := Real.sin_le_sin_of_le_of_le_pi_div_two (x := π - x) (y := π / 4)
        (by linarith [hx.2]) (by linarith) (by linarith [hx.1])
      rw [Real.sin_pi_sub, Real.sin_pi_div_four] at h
      exact h
    have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hlog : Real.log (2 * Real.sin x) ≤ Real.log (Real.sqrt 2) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_sqrt (by norm_num)] at hlog
    linarith
  have hdiff : DifferentiableOn ℝ piEndH (interior (Icc (3 * π / 4) (5 * π / 6))) := by
    rw [interior_Icc]
    intro x hx
    have hsx : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
    exact (s6a_hasDerivAt_piEndH_log hsx).differentiableAt.differentiableWithinAt
  have key := (convex_Icc (3 * π / 4) (5 * π / 6)).image_sub_le_mul_sub_of_deriv_le
    hcont.continuousOn hdiff (by rw [interior_Icc]; exact hC)
    (3 * π / 4) (show (3 * π / 4) ∈ Icc (3 * π / 4) (5 * π / 6) from ⟨le_rfl, by linarith [hpi]⟩)
    v hv hv.1
  linarith [key]

/-- $h_1(3\pi/4)=6C-\pi\lambda/4$。 -/
theorem piEndH_three_pi_div_four : piEndH (3 * π / 4) = 6 * lobachevsky (π / 4) - π * lamSix / 4 := by
  have h : lobachevsky (3 * π / 4) = -lobachevsky (π / 4) := by
    have h := lobachevsky_add_pi (-(π / 4))
    rw [show -(π / 4) + π = 3 * π / 4 by ring, lobachevsky_neg] at h
    exact h
  unfold piEndH
  rw [h]
  ring

/-- 切线在 $5\pi/6$ 处的值：$h_1(3\pi/4)+3(\log2-\lambda)\cdot\pi/12=6C-(\pi/4)\log(3/2)$（$\log2-2\lambda=\log(2/3)$）。 -/
theorem tangent_at_five_pi_div_six :
    piEndH (3 * π / 4) + 3 * (Real.log 2 - lamSix) * (π / 12) =
      6 * lobachevsky (π / 4) - π / 4 * Real.log (3 / 2) := by
  rw [piEndH_three_pi_div_four, s6a_lamSix_eq]
  have hl32 : Real.log (3 / 2) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  rw [hl32]
  ring

/-- 第 458 行：$[\pi/2,\pi]$ 上 $h_1(w)\le6C-(\pi/4)\log(3/2)<6C-\pi/12$（真最大值约 $2.331295$）。 -/
theorem piEndH_le {w : ℝ} (hw : w ∈ Icc (π / 2) π) :
    piEndH w ≤ 6 * lobachevsky (π / 4) - π / 4 * Real.log (3 / 2) ∧
      6 * lobachevsky (π / 4) - π / 4 * Real.log (3 / 2) < 6 * lobachevsky (π / 4) - π / 12 := by
  obtain ⟨v, hv, hle⟩ := piEndH_le_mid hw
  have hT := piEndH_le_tangent hv
  have hgap := piEndH_deriv_values.2.1
  have hvle : v - 3 * π / 4 ≤ π / 12 := by linarith [hv.2]
  have hmul : 3 * (Real.log 2 - lamSix) * (v - 3 * π / 4) ≤
      3 * (Real.log 2 - lamSix) * (π / 12) := mul_le_mul_of_nonneg_left hvle hgap.le
  have htan := tangent_at_five_pi_div_six
  -- log(3/2) > 1/3，即 exp(1/3) < 3/2（exp(1)<2.72<27/8）
  have hlog : 1 / 3 < Real.log (3 / 2) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have he : Real.exp (1 / 3) ^ 3 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have he1 := Real.exp_one_lt_d9
    by_contra hcon
    rw [not_lt] at hcon
    have h3 : (3 / 2 : ℝ) ^ 3 ≤ Real.exp (1 / 3) ^ 3 := pow_le_pow_left₀ (by norm_num) hcon 3
    rw [he] at h3
    norm_num at h3
    linarith
  have hpp := mul_pos Real.pi_pos (sub_pos.mpr hlog)
  constructor
  · linarith
  · linarith

/-- 第 458 行：$3A+6C-\pi/12<41/10$（约 $4.0085$）。 -/
theorem case_three_num : 3 * lobachevsky (π / 6) + 6 * lobachevsky (π / 4) - π / 12 < 41 / 10 := by
  have hA := lobachevsky_pi_div_six_lt
  have hC := lobachevsky_pi_div_four_lt
  have hp := pi_bounds_manuscript.1
  linarith

/-- 第 458 行的结论：$w\le\pi$ 且 $s,t$ 至少其一大于 $\pi/2$ 时 $Q<41/10$（这一区域的网格最大值约 $3.3204$）。 -/
theorem piEndQ_lt_case_three {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π) (hw : s + t ≤ π)
    (hbig : π / 2 < s ∨ π / 2 < t) : piEndQ s t < 41 / 10 := by
  have h1 := case_three_first_terms_le hs ht hw hbig
  have hwI : s + t ∈ Icc (π / 2) π := by
    refine ⟨?_, hw⟩
    rcases hbig with h | h
    · linarith [ht.1, hs.1]
    · linarith [hs.1, ht.1]
  have h2 := piEndH_le hwI
  have hnum := case_three_num
  have hQ : piEndQ s t = (3 * lobPlus s + 2 * |lobachevsky t| - lamSix * t) + piEndH (s + t) := by
    unfold piEndQ piEndH
    ring
  rw [hQ]
  linarith [h1, h2.1, h2.2, hnum]

/-! ### 第 455 行：$Q<41/10$ 与 $\pi$-端角的结论 -/

/-- 第 455 行「下证 $Q<41/10$（与 $\rho$ 无关）」：三种情形覆盖 $[0,\pi]^2$（网格最大值约 $3.4514$）。 -/
theorem piEndQ_lt {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π) : piEndQ s t < 41 / 10 := by
  by_cases hA : s ≤ π / 2 ∧ t ≤ π / 2
  · exact piEndQ_lt_case_one ⟨hs.1, hA.1⟩ ⟨ht.1, hA.2⟩
  · have hbig : π / 2 < s ∨ π / 2 < t := by
      rw [not_and_or, not_le, not_le] at hA
      exact hA
    by_cases hw : π ≤ s + t
    · by_cases hw2 : s + t ≤ 3 * π / 2
      · have h := piEndQ_le_case_two_low (s := s) ht.1 ⟨hw, hw2⟩
        exact lt_of_le_of_lt h case_two_nums.1
      · have h := piEndQ_le_case_two_high (s := s) ht.1
          ⟨le_of_lt (not_le.mp hw2), by linarith [hs.2, ht.2]⟩
        exact lt_of_le_of_lt h case_two_nums.2
    · have hw' : s + t ≤ π := le_of_lt (not_le.mp hw)
      exact piEndQ_lt_case_three hs ht hw' hbig

/-- 常规补全：$E_\rho$ 对两组角各自的置换不变。 -/
theorem eRho_perm (ρ : ℝ) (x y : Fin 4 → ℝ) (σ τ : Equiv.Perm (Fin 4)) :
    eRho ρ (x ∘ σ) (y ∘ τ) = eRho ρ x y := by
  have h1 : ∑ i, lobachevskyRho ρ (x (σ i)) = ∑ i, lobachevskyRho ρ (x i) :=
    Equiv.sum_comp σ (fun i => lobachevskyRho ρ (x i))
  have h2 : ∑ j, lobachevskyRho ρ (y (τ j)) = ∑ j, lobachevskyRho ρ (y j) :=
    Equiv.sum_comp τ (fun j => lobachevskyRho ρ (y j))
  have h3 : ∑ i, ∑ j, lobachevsky (x (σ i) + y (τ j)) = ∑ i, ∑ j, lobachevsky (x i + y j) :=
    (Equiv.sum_comp σ (fun i => ∑ j, lobachevsky (x i + y (τ j)))).trans
      (Finset.sum_congr rfl fun i _ => Equiv.sum_comp τ (fun j => lobachevsky (x i + y j)))
  unfold eRho
  simp only [Function.comp_apply]
  rw [h1, h2, h3]

/-- 常规补全：$E_\rho$ 对行、列互换不变。 -/
theorem eRho_swap (ρ : ℝ) (x y : Fin 4 → ℝ) : eRho ρ y x = eRho ρ x y := by
  unfold eRho
  have hD : ∑ i, ∑ j, lobachevsky (y i + x j) = ∑ i, ∑ j, lobachevsky (x i + y j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [add_comm]
  rw [hD]
  ring

/-- 第 449 至 458 行合起来：第四行角为 $\pi$ 时 $E_\rho<41/10$，$0\le\rho\le1$。 -/
theorem eRho_lt_of_row_pi {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {x y : Fin 4 → ℝ} (hxy : AnglesIcc x y)
    (hx3 : x 3 = π) (hS : totalAngle x y = 3 * π) : eRho ρ x y < 41 / 10 := by
  unfold AnglesIcc at hxy
  obtain ⟨hx', hy'⟩ := hxy
  obtain ⟨i, j, hij⟩ := eRho_le_piEndQ h0 h1 hx3 hS
  exact lt_of_le_of_lt hij (piEndQ_lt (hx' i.castSucc) (hy' j))

/-- 第 575 行引用的形式「精确的 $\pi$-端角配置满足 $E_\rho<41/10$」：任一角为 $\pi$ 时由置换与行列互换归到第四行。 -/
theorem eRho_lt_of_pi_end {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {x y : Fin 4 → ℝ} (hxy : AnglesIcc x y)
    (hpi : (∃ i, x i = π) ∨ (∃ j, y j = π)) (hS : totalAngle x y = 3 * π) : eRho ρ x y < 41 / 10 := by
  unfold AnglesIcc at hxy
  obtain ⟨hx0, hy0⟩ := hxy
  have row : ∀ (x' y' : Fin 4 → ℝ), ((∀ i, x' i ∈ Icc (0 : ℝ) π) ∧ (∀ j, y' j ∈ Icc (0 : ℝ) π)) →
      (∃ i, x' i = π) → totalAngle x' y' = 3 * π → eRho ρ x' y' < 41 / 10 := by
    intro x' y' hxy' hi hS'
    obtain ⟨hx', hy'⟩ := hxy'
    obtain ⟨i, hi⟩ := hi
    have hσ3 : (x' ∘ Equiv.swap i 3) 3 = π := by
      show x' (Equiv.swap i 3 3) = π
      rw [Equiv.swap_apply_right]
      exact hi
    have hsum : totalAngle (x' ∘ Equiv.swap i 3) y' = 3 * π := by
      have hx : ∑ k, (x' ∘ Equiv.swap i 3) k = ∑ k, x' k := Equiv.sum_comp (Equiv.swap i 3) x'
      unfold totalAngle at hS' ⊢
      rw [hx]
      exact hS'
    have hcomp : eRho ρ (x' ∘ Equiv.swap i 3) y' = eRho ρ x' y' := by
      have := eRho_perm ρ x' y' (Equiv.swap i 3) (Equiv.refl (Fin 4))
      simpa using this
    rw [← hcomp]
    refine eRho_lt_of_row_pi h0 h1 (by unfold AnglesIcc; exact ⟨fun k => hx' (Equiv.swap i 3 k), hy'⟩)
      hσ3 hsum
  rcases hpi with ⟨i, hi⟩ | ⟨j, hj⟩
  · exact row x y ⟨hx0, hy0⟩ ⟨i, hi⟩ hS
  · rw [← eRho_swap]
    refine row y x ⟨hy0, hx0⟩ ⟨j, hj⟩ ?_
    unfold totalAngle at hS ⊢
    linarith

end LinearVolumeBound
