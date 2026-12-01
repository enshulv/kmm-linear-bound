module

public import LinearVolumeBound.Section9Drilling
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# 第 9 节第二至五步的数值与初等部分（原稿第 702 至 789 行）

几何部分分两类：文献定理（Futer–Purcell–Schleimer、Hodgson–Kerckhoff、Adams、Jørgensen、DeBlois、Boyer–Rolfsen–Wiest、
Matveev、Gabai–Meyerhoff–Milley）与作者自己的几何、组合论证（例如尖点截面的嵌入、覆盖半径即外接圆半径、球缺立体角、
透镜面积、链长、四面体计数、体积结算）。两类尚未在本项目形式化，形式化时分开列清单。
本文件只证其中不涉及双曲几何的数值部分，具体是这些步骤里的断言：
- 第二步（第 702 至 714 行）：$a=1/(2\sqrt3)$、$We^{s/2}$ 的值、超晶格的选取、平面覆盖半径、高度带 $[z_-,z_+]$ 的覆盖。
- 第四步（第 720 至 758 行）：$s<0.292$、核心体积 $E$ 的积分、Poincaré 球模型里的欧氏向量估计、球冠不交、
  链长与例外边数、球冠面积的数值，结论 $k_v\le 107$。
- 第五步（第 760 至 789 行）：四面体计数的算术、余量 $B(L)-E>1/300$、深尖点体积 $Q$、体积结算。
-/

@[expose] public section

namespace LinearVolumeBound

open Real MeasureTheory intervalIntegral

/-! ### 第二步（第 702 至 714 行） -/

/-- 任一整数可写成 `n * q + i`，其中 `0 ≤ i < n`。 -/
private theorem int_decomp (j : ℤ) (n : ℕ) (hn : 0 < n) :
    ∃ i : ℕ, i < n ∧ ∃ q : ℤ, j = n * q + i := by
  have hne : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpos : (0 : ℤ) < n := by exact_mod_cast hn
  have h1 : 0 ≤ j % (n : ℤ) := Int.emod_nonneg j hne
  have h2 : j % (n : ℤ) < n := Int.emod_lt_of_pos j hpos
  have h4 : ((j % (n : ℤ)).toNat : ℤ) = j % n := Int.toNat_of_nonneg h1
  have h3 := Int.mul_ediv_add_emod j n
  refine ⟨(j % (n : ℤ)).toNat, ?_, j / n, ?_⟩
  · have : ((j % (n : ℤ)).toNat : ℤ) < n := by rw [h4]; exact h2
    exact_mod_cast this
  · rw [h4]
    linarith

/-- $a=2\sinh(s/2)$（原稿第 702 行）。 -/
noncomputable def latA : ℝ := 2 * Real.sinh (sepS / 2)

/-- $e^s=4/3$（由 $s=\log(4/3)$）。 -/
private theorem exp_sepS_eq : Real.exp sepS = 4 / 3 := by
  unfold sepS
  exact Real.exp_log (by norm_num)

/-- $e^{s/2}$ 的平方为 $4/3$。 -/
private theorem exp_half_sepS_sq : Real.exp (sepS / 2) ^ 2 = 4 / 3 := by
  rw [← exp_sepS_eq, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- 「$a=2\sinh(s/2)=1/(2\sqrt3)$」。 -/
theorem latA_eq : latA = 1 / (2 * Real.sqrt 3) := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3p : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  set t := Real.exp (sepS / 2) with ht
  have htpos : 0 < t := Real.exp_pos _
  have ht2 : t ^ 2 = 4 / 3 := exp_half_sepS_sq
  have htv : t * Real.sqrt 3 = 2 := by nlinarith [sq_nonneg (t * Real.sqrt 3 - 2)]
  have hinv : t⁻¹ = Real.sqrt 3 / 2 := by
    field_simp
    nlinarith
  unfold latA
  rw [Real.sinh_eq, Real.exp_neg, ← ht, hinv]
  field_simp
  nlinarith

/-- 「因 $We^{s/2}$ 在两种情形下分别为 $1$ 与 $16/15\le 2/\sqrt3$」（$W=3a$、$W=16a/5$）。 -/
theorem width_exp_values :
    3 * latA * Real.exp (sepS / 2) = 1 ∧ 16 * latA / 5 * Real.exp (sepS / 2) = 16 / 15 ∧
      (16 / 15 : ℝ) ≤ 2 / Real.sqrt 3 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3p : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hprod : latA * Real.exp (sepS / 2) = 1 / 3 := by
    unfold latA
    rw [Real.sinh_eq, Real.exp_neg]
    have h2 : Real.exp (sepS / 2) ^ 2 = 4 / 3 := exp_half_sepS_sq
    field_simp
    nlinarith
  have hle : (16 / 15 : ℝ) ≤ 2 / Real.sqrt 3 := by
    rw [le_div_iff₀ hs3p]
    nlinarith
  refine ⟨?_, ?_, hle⟩
  · linear_combination 3 * hprod
  · linear_combination 16 / 5 * hprod

/-- 「令 $n=\lfloor H/a\rfloor\ge 2$……行距 $h=H/n\in[a,3a/2)$」：$W\ge 3a$、$H\ge\sqrt3W/2$ 时。 -/
theorem row_count_and_spacing {a W H : ℝ} (ha : 0 < a) (hW : 3 * a ≤ W) (hH : Real.sqrt 3 * W / 2 ≤ H) :
    2 ≤ ⌊H / a⌋ ∧ a ≤ H / ⌊H / a⌋ ∧ H / ⌊H / a⌋ < 3 * a / 2 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have h43 : 4 / 3 ≤ Real.sqrt 3 := by nlinarith
  have hHa : 2 * a ≤ H := by
    nlinarith [mul_le_mul_of_nonneg_left hW hs0]
  have hx2 : (2 : ℝ) ≤ H / a := by
    rw [le_div_iff₀ ha]
    linarith
  have hn2 : (2 : ℤ) ≤ ⌊H / a⌋ := Int.le_floor.2 (by exact_mod_cast hx2)
  have hfl : ((⌊H / a⌋ : ℤ) : ℝ) ≤ H / a := Int.floor_le _
  have hfl2 : H / a < ((⌊H / a⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  have hn2' : (2 : ℝ) ≤ ((⌊H / a⌋ : ℤ) : ℝ) := by exact_mod_cast hn2
  have hnpos : (0 : ℝ) < ((⌊H / a⌋ : ℤ) : ℝ) := by linarith
  refine ⟨hn2, ?_, ?_⟩
  · rw [le_div_iff₀ hnpos]
    have h1 : ((⌊H / a⌋ : ℤ) : ℝ) * a ≤ H := (le_div_iff₀ ha).1 hfl
    linarith
  · rw [div_lt_iff₀ hnpos]
    have h2 : H < (((⌊H / a⌋ : ℤ) : ℝ) + 1) * a := (div_lt_iff₀ ha).1 hfl2
    nlinarith [mul_nonneg (sub_nonneg.2 hn2') ha.le]

/-- 「第二个基向量横坐标模 $p$ 有 $n$ 个等距候选，必可在长 $p/2$ 的闭弧内选得使其距 $p\mathbb Z$ 之距离
$u\in[p/4,p/2]$」：$n\ge 2$ 个候选 $x_0+ip/n$（$0\le i<n$）中必有一个到 $p\mathbb Z$ 的距离在 $[p/4,p/2]$。 -/
theorem exists_offset {p x₀ : ℝ} (hp : 0 < p) {n : ℕ} (hn : 2 ≤ n) :
    ∃ i : ℕ, i < n ∧ ∃ m : ℤ, p / 4 ≤ |x₀ + i * (p / n) - m * p| ∧ |x₀ + i * (p / n) - m * p| ≤ p / 2 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpn : 0 < p / n := div_pos hp hnpos
  have hpn2 : p / n ≤ p / 2 := div_le_div_of_nonneg_left hp.le (by norm_num) hn2
  have hj1 : (p / 4 - x₀) / (p / n) ≤ (⌈(p / 4 - x₀) / (p / n)⌉ : ℝ) := Int.le_ceil _
  have hj2 : (⌈(p / 4 - x₀) / (p / n)⌉ : ℝ) < (p / 4 - x₀) / (p / n) + 1 := Int.ceil_lt_add_one _
  have hrp : (p / 4 - x₀) / (p / n) * (p / n) = p / 4 - x₀ := div_mul_cancel₀ _ hpn.ne'
  have hy1 : p / 4 ≤ x₀ + (⌈(p / 4 - x₀) / (p / n)⌉ : ℝ) * (p / n) := by
    have := mul_le_mul_of_nonneg_right hj1 hpn.le
    linarith
  have hy2 : x₀ + (⌈(p / 4 - x₀) / (p / n)⌉ : ℝ) * (p / n) < p / 4 + p / n := by
    have := mul_lt_mul_of_pos_right hj2 hpn
    rw [add_mul, one_mul] at this
    linarith
  obtain ⟨i, hi, q, hq⟩ := int_decomp ⌈(p / 4 - x₀) / (p / n)⌉ n (by omega)
  have hqR : ((⌈(p / 4 - x₀) / (p / n)⌉ : ℤ) : ℝ) = (n : ℝ) * (q : ℝ) + (i : ℝ) := by
    exact_mod_cast hq
  have key : x₀ + ((⌈(p / 4 - x₀) / (p / n)⌉ : ℤ) : ℝ) * (p / n) = x₀ + (i : ℝ) * (p / n) + (q : ℝ) * p := by
    rw [hqR]
    field_simp
    ring
  generalize hY : x₀ + ((⌈(p / 4 - x₀) / (p / n)⌉ : ℤ) : ℝ) * (p / n) = Y at hy1 hy2 key
  by_cases hYp : Y ≤ p / 2
  · have hv : x₀ + (i : ℝ) * (p / n) - (((-q : ℤ)) : ℝ) * p = Y := by
      push_cast
      linarith [key]
    refine ⟨i, hi, -q, ?_, ?_⟩
    · rw [hv, abs_of_nonneg (by linarith)]
      linarith
    · rw [hv, abs_of_nonneg (by linarith)]
      exact hYp
  · have hv : x₀ + (i : ℝ) * (p / n) - (((-q + 1 : ℤ)) : ℝ) * p = Y - p := by
      push_cast
      linarith [key]
    refine ⟨i, hi, -q + 1, ?_, ?_⟩
    · rw [hv, abs_of_neg (by linarith)]
      linarith
    · rw [hv, abs_of_neg (by linarith)]
      linarith

/-- 记 $P=u(p-u)$，左端 $\frac{(h^2+u^2)(h^2+(p-u)^2)}{4h^2}$ 等于 $\frac{(h^2-P)^2}{4h^2}+\frac{p^2}{4}$。 -/
theorem cover_radius_eq {h p u : ℝ} (hh : h ≠ 0) :
    (h ^ 2 + u ^ 2) * (h ^ 2 + (p - u) ^ 2) / (4 * h ^ 2) =
      (h ^ 2 - u * (p - u)) ^ 2 / (4 * h ^ 2) + p ^ 2 / 4 := by
  field_simp
  ring

/-- 「得平面覆盖半径平方满足……$\le a^2\frac{(9/4+(4/15)^2)(9/4+(4/5)^2)}{9}<\frac34a^2$」：$a\le h\le 3a/2$、
$0<p\le 16a/15$、$p/4\le u\le p/2$ 时。 -/
theorem cover_radius_le {a h p u : ℝ} (ha : 0 < a) (hh0 : a ≤ h) (hh1 : h ≤ 3 * a / 2) (hp0 : 0 < p)
    (hp1 : p ≤ 16 * a / 15) (hu0 : p / 4 ≤ u) (hu1 : u ≤ p / 2) :
    (h ^ 2 + u ^ 2) * (h ^ 2 + (p - u) ^ 2) / (4 * h ^ 2) ≤
      a ^ 2 * ((9 / 4 + (4 / 15) ^ 2) * (9 / 4 + (4 / 5) ^ 2) / 9) := by
  have hh : 0 < h := lt_of_lt_of_le ha hh0
  have hH0 : 0 < h ^ 2 := by positivity
  have hHa : a ^ 2 ≤ h ^ 2 := by nlinarith
  have hHH : h ^ 2 ≤ 9 * a ^ 2 / 4 := by nlinarith
  have hP0 : 3 * p ^ 2 / 16 ≤ u * (p - u) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hu0) (show (0 : ℝ) ≤ 3 * p / 4 - u by linarith)]
  have hPle : u * (p - u) ≤ p ^ 2 / 4 := by nlinarith [sq_nonneg (u - p / 2)]
  have hp2a : p ^ 2 ≤ (16 * a / 15) ^ 2 := by nlinarith
  have hPa : p ^ 2 / 4 ≤ a ^ 2 := by nlinarith [sq_nonneg a]
  have hP0nn : 0 ≤ 3 * p ^ 2 / 16 := by positivity
  have hP0a : 3 * p ^ 2 / 16 ≤ a ^ 2 := by linarith
  have e1 : (h ^ 2 + u ^ 2) * (h ^ 2 + (p - u) ^ 2) / (4 * h ^ 2) =
      h ^ 2 / 4 + (p ^ 2 - 2 * (u * (p - u))) / 4 + (u * (p - u)) ^ 2 / (4 * h ^ 2) := by
    field_simp
    ring
  have s2 : (u * (p - u)) ^ 2 / (4 * h ^ 2) - (3 * p ^ 2 / 16) ^ 2 / (4 * h ^ 2) ≤
      (u * (p - u) - 3 * p ^ 2 / 16) / 2 := by
    rw [← sub_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hP0) (show (0 : ℝ) ≤ 2 * h ^ 2 - u * (p - u) - 3 * p ^ 2 / 16 by linarith)]
  have hH2 : (3 * p ^ 2 / 16) ^ 2 ≤ h ^ 2 * (9 * a ^ 2 / 4) := by
    have h9 : a ^ 2 ≤ 9 * a ^ 2 / 4 := by nlinarith [sq_nonneg a]
    have hm := mul_le_mul hHa h9 (by positivity) (by positivity)
    nlinarith [pow_le_pow_left₀ hP0nn hP0a 2]
  have key3 : (3 * p ^ 2 / 16) ^ 2 / (4 * h ^ 2) ≤
      (3 * p ^ 2 / 16) ^ 2 / (4 * (9 * a ^ 2 / 4)) + (9 * a ^ 2 / 4 - h ^ 2) / 4 := by
    have hsum : 0 ≤ (9 * a ^ 2 / 4 - h ^ 2) * (h ^ 2 * (9 * a ^ 2 / 4) - (3 * p ^ 2 / 16) ^ 2) :=
      mul_nonneg (by linarith) (by linarith)
    have hdiff : (3 * p ^ 2 / 16) ^ 2 / (4 * h ^ 2) - (3 * p ^ 2 / 16) ^ 2 / (4 * (9 * a ^ 2 / 4))
        - (9 * a ^ 2 / 4 - h ^ 2) / 4 =
        -((9 * a ^ 2 / 4 - h ^ 2) * (h ^ 2 * (9 * a ^ 2 / 4) - (3 * p ^ 2 / 16) ^ 2) /
          (4 * h ^ 2 * (9 * a ^ 2 / 4))) := by
      field_simp
      ring
    have hnn := div_nonneg hsum (show (0 : ℝ) ≤ 4 * h ^ 2 * (9 * a ^ 2 / 4) by positivity)
    linarith
  have s4a : (p ^ 2 - 2 * (3 * p ^ 2 / 16)) / 4 ≤
      ((16 * a / 15) ^ 2 - 2 * (3 * (16 * a / 15) ^ 2 / 16)) / 4 := by
    linarith
  have s4b : (3 * p ^ 2 / 16) ^ 2 / (4 * (9 * a ^ 2 / 4)) ≤
      (3 * (16 * a / 15) ^ 2 / 16) ^ 2 / (4 * (9 * a ^ 2 / 4)) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h1 : 3 * p ^ 2 / 16 ≤ 3 * (16 * a / 15) ^ 2 / 16 := by linarith
    exact pow_le_pow_left₀ hP0nn h1 2
  have hconst : (9 * a ^ 2 / 4) / 4 + ((16 * a / 15) ^ 2 - 2 * (3 * (16 * a / 15) ^ 2 / 16)) / 4 +
      (3 * (16 * a / 15) ^ 2 / 16) ^ 2 / (4 * (9 * a ^ 2 / 4)) =
      a ^ 2 * ((9 / 4 + (4 / 15) ^ 2) * (9 / 4 + (4 / 5) ^ 2) / 9) := by
    field_simp
    ring
  have step_a : h ^ 2 / 4 + (p ^ 2 - 2 * (u * (p - u))) / 4 + (u * (p - u)) ^ 2 / (4 * h ^ 2) ≤
      h ^ 2 / 4 + (p ^ 2 - 2 * (3 * p ^ 2 / 16)) / 4 + (3 * p ^ 2 / 16) ^ 2 / (4 * h ^ 2) := by
    linarith [s2]
  have step_b : h ^ 2 / 4 + (p ^ 2 - 2 * (3 * p ^ 2 / 16)) / 4 + (3 * p ^ 2 / 16) ^ 2 / (4 * h ^ 2) ≤
      (9 * a ^ 2 / 4) / 4 + (p ^ 2 - 2 * (3 * p ^ 2 / 16)) / 4 +
        (3 * p ^ 2 / 16) ^ 2 / (4 * (9 * a ^ 2 / 4)) := by
    linarith [key3]
  have step_c : (9 * a ^ 2 / 4) / 4 + (p ^ 2 - 2 * (3 * p ^ 2 / 16)) / 4 +
      (3 * p ^ 2 / 16) ^ 2 / (4 * (9 * a ^ 2 / 4)) ≤
      (9 * a ^ 2 / 4) / 4 + ((16 * a / 15) ^ 2 - 2 * (3 * (16 * a / 15) ^ 2 / 16)) / 4 +
        (3 * (16 * a / 15) ^ 2 / 16) ^ 2 / (4 * (9 * a ^ 2 / 4)) := by
    linarith [s4a, s4b]
  rw [e1]
  linarith [step_a, step_b, step_c, hconst]

/-- 「代入……及 $9/4+(4/15)^2<7/3$ 即得」$<\frac34$。 -/
theorem cover_radius_numeric :
    (9 / 4 + (4 / 15 : ℝ) ^ 2) < 7 / 3 ∧ (9 / 4 + (4 / 15 : ℝ) ^ 2) * (9 / 4 + (4 / 5) ^ 2) / 9 < 3 / 4 := by
  have h1 : (9 / 4 + (4 / 15 : ℝ) ^ 2) < 7 / 3 := by norm_num
  refine ⟨h1, ?_⟩
  have hpos : (0 : ℝ) ≤ 9 / 4 + (4 / 5) ^ 2 := by norm_num
  have h2 : (9 / 4 + (4 / 15 : ℝ) ^ 2) * (9 / 4 + (4 / 5) ^ 2) / 9 ≤
      7 / 3 * (9 / 4 + (4 / 5) ^ 2) / 9 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_right h1.le hpos
  have h3 : (7 / 3 : ℝ) * (9 / 4 + (4 / 5) ^ 2) / 9 < 3 / 4 := by norm_num
  exact lt_of_le_of_lt h2 h3

/-- $z_-=25/28$。 -/
noncomputable def zMinus : ℝ := 25 / 28

/-- $z_+=25/21$。 -/
noncomputable def zPlus : ℝ := 25 / 21

/-- 「$z_+=25/21=e^sz_-$」。 -/
theorem zPlus_eq : zPlus = Real.exp sepS * zMinus := by
  rw [exp_sepS_eq]
  unfold zPlus zMinus
  norm_num

/-- $\cosh s=25/24$。 -/
private theorem cosh_sepS_eq : Real.cosh sepS = 25 / 24 := by
  rw [Real.cosh_eq, Real.exp_neg, exp_sepS_eq]
  norm_num

/-- $a^2=1/12$。 -/
private theorem latA_sq_eq : latA ^ 2 = 1 / 12 := by
  rw [latA_eq, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- 「在 $z_-,z_+$ 处右端除以 $a^2$ 均为 $37/49>3/4$」，右端是 $2z'\cosh s-z'^2-1$。 -/
theorem band_values :
    (2 * zMinus * Real.cosh sepS - zMinus ^ 2 - 1) / latA ^ 2 = 37 / 49 ∧
    (2 * zPlus * Real.cosh sepS - zPlus ^ 2 - 1) / latA ^ 2 = 37 / 49 ∧ (37 / 49 : ℝ) > 3 / 4 := by
  rw [cosh_sepS_eq, latA_sq_eq]
  unfold zMinus zPlus
  norm_num

/-- 「由关于 $z'$ 的凹性知整个高度带 $[z_-,z_+]$ 被顶层开 $s$-球覆盖」：带内 $2z'\cosh s-z'^2-1>\frac34a^2$。 -/
theorem band_cover {z : ℝ} (h0 : zMinus ≤ z) (h1 : z ≤ zPlus) :
    3 / 4 * latA ^ 2 < 2 * z * Real.cosh sepS - z ^ 2 - 1 := by
  have hsq : ConcaveOn ℝ (Set.Icc zMinus zPlus) (fun w : ℝ => -(w ^ 2)) :=
    ((even_two.convexOn_pow (𝕜 := ℝ)).subset (Set.subset_univ _) (convex_Icc _ _)).neg
  have hlin : ConcaveOn ℝ (Set.Icc zMinus zPlus) (fun w : ℝ => 2 * Real.cosh sepS * w) := by
    have h := (concaveOn_id (convex_Icc zMinus zPlus)).smul
      (by positivity : (0 : ℝ) ≤ 2 * Real.cosh sepS)
    convert h using 1
    funext w
    simp [smul_eq_mul]
  have hf : ConcaveOn ℝ (Set.Icc zMinus zPlus)
      (fun w : ℝ => 2 * w * Real.cosh sepS - w ^ 2 - 1) := by
    have := (hlin.add hsq).add_const (-1)
    convert this using 1
    funext w
    simp only [Pi.add_apply]
    ring
  have hmin := hf.min_le_of_mem_Icc (x := zMinus) (y := zPlus) (z := z)
    ⟨le_refl _, by unfold zMinus zPlus; norm_num⟩ ⟨by unfold zMinus zPlus; norm_num, le_refl _⟩
    ⟨h0, h1⟩
  obtain ⟨hb0, hb1, -⟩ := band_values
  have hA : 0 < latA ^ 2 := by rw [latA_eq]; positivity
  have e0 := (div_eq_iff hA.ne').mp hb0
  have e1 := (div_eq_iff hA.ne').mp hb1
  have hgap : 3 / 4 * latA ^ 2 < 37 / 49 * latA ^ 2 := by linarith
  rw [e0, e1, min_self] at hmin
  linarith

/-! ### 第四步（第 720 至 758 行） -/

/-- 「因 $s<0.292$」。 -/
theorem sepS_lt_0292 : sepS < 292 / 1000 := by
  have hl : Real.log (1 - 1 / 4 : ℝ) = -sepS := by
    rw [show (1 - 1 / 4 : ℝ) = (4 / 3)⁻¹ by norm_num, Real.log_inv]
    rfl
  have h := Real.abs_log_sub_add_sum_range_le (x := (1 / 4 : ℝ)) (by norm_num) 5
  rw [hl, abs_le] at h
  obtain ⟨hlo, -⟩ := h
  norm_num [Finset.sum_range_succ] at hlo
  linarith

/-- 「$\pi[(1+\cosh(2L))\tanh(L/2)-L]=E$」（第 723 行与第 664 行的 $E=\pi(49z/24-L)$ 一致）。 -/
theorem coreE_eq_formula : π * ((1 + Real.cosh (2 * lenL)) * Real.tanh (lenL / 2) - lenL) = coreE := by
  have h2 : 2 * lenL = sepS := by
    unfold lenL sepS
    ring
  have hc : Real.cosh (2 * lenL) = 25 / 24 := by
    rw [h2, cosh_sepS_eq]
  unfold coreE zN
  rw [hc]
  ring

/-- 「对体积元 $\sinh^2x\,dx\,d\omega$ 积分得」：整球减两个球缺的下界积分等于
$\pi[(1+\cosh(2L))\tanh(L/2)-L]$。单球缺在半径 $x\ge L/2$ 处的立体角取原稿的上界 $2\pi(1-\tanh(L/2)/\tanh x)$。 -/
theorem core_volume_integral :
    (∫ x in (0 : ℝ)..lenL, 4 * π * Real.sinh x ^ 2) -
        2 * ∫ x in lenL / 2..lenL, 2 * π * (1 - Real.tanh (lenL / 2) / Real.tanh x) * Real.sinh x ^ 2 =
      π * ((1 + Real.cosh (2 * lenL)) * Real.tanh (lenL / 2) - lenL) := by
  have hL : 0 < lenL := by
    unfold lenL
    have := Real.log_pos (show (1 : ℝ) < 4 / 3 by norm_num)
    linarith
  have hd1 : ∀ x : ℝ, HasDerivAt (fun y : ℝ => π * Real.sinh (2 * y) - 2 * π * y)
      (4 * π * Real.sinh x ^ 2) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => Real.sinh (2 * y)) (Real.cosh (2 * x) * (2 * 1)) x :=
      ((hasDerivAt_id' x).const_mul 2).sinh
    have h2 := (h1.const_mul π).sub ((hasDerivAt_id' x).const_mul (2 * π))
    convert h2 using 1
    rw [Real.cosh_two_mul, Real.sinh_sq]
    ring
  have hI1 : ∫ x in (0 : ℝ)..lenL, 4 * π * Real.sinh x ^ 2 = π * Real.sinh (2 * lenL) - 2 * π * lenL := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd1 x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
  have hd2 : ∀ x : ℝ, HasDerivAt
      (fun y : ℝ => π * Real.sinh (2 * y) / 2 - π * y - π * Real.tanh (lenL / 2) * Real.sinh y ^ 2)
      (2 * π * Real.sinh x ^ 2 - 2 * π * Real.tanh (lenL / 2) * Real.sinh x * Real.cosh x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => Real.sinh (2 * y)) (Real.cosh (2 * x) * (2 * 1)) x :=
      ((hasDerivAt_id' x).const_mul 2).sinh
    have h2 : HasDerivAt (fun y : ℝ => Real.sinh y ^ 2) (2 * Real.sinh x * Real.cosh x) x := by
      have := (Real.hasDerivAt_sinh x).pow 2
      convert this using 1
      norm_num
    have h3 := (((h1.const_mul π).div_const 2).sub ((hasDerivAt_id' x).const_mul π)).sub
      (h2.const_mul (π * Real.tanh (lenL / 2)))
    convert h3 using 1
    rw [Real.cosh_two_mul, Real.sinh_sq]
    ring
  have hcongr : ∫ x in lenL / 2..lenL, 2 * π * (1 - Real.tanh (lenL / 2) / Real.tanh x) * Real.sinh x ^ 2 =
      ∫ x in lenL / 2..lenL,
        (2 * π * Real.sinh x ^ 2 - 2 * π * Real.tanh (lenL / 2) * Real.sinh x * Real.cosh x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hxpos : 0 < x := by
      have : 0 < lenL / 2 := by linarith
      linarith [hx.1]
    have hsh : 0 < Real.sinh x := Real.sinh_pos_iff.2 hxpos
    have hch : 0 < Real.cosh x := Real.cosh_pos x
    beta_reduce
    rw [Real.tanh_eq_sinh_div_cosh x]
    field_simp
  rw [hI1, hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd2 x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have e1 : 2 * (lenL / 2) = lenL := by ring
  have hsL : Real.sinh lenL = 2 * Real.sinh (lenL / 2) * Real.cosh (lenL / 2) := by
    conv_lhs => rw [show lenL = 2 * (lenL / 2) by ring]
    exact Real.sinh_two_mul _
  have hcL : Real.cosh lenL = Real.cosh (lenL / 2) ^ 2 + Real.sinh (lenL / 2) ^ 2 := by
    conv_lhs => rw [show lenL = 2 * (lenL / 2) by ring]
    exact Real.cosh_two_mul _
  have hc2L : Real.cosh (2 * lenL) = 2 * Real.cosh lenL ^ 2 - 1 := by
    rw [Real.cosh_two_mul, Real.sinh_sq]
    ring
  have hS : Real.sinh (lenL / 2) ^ 2 + 1 = Real.cosh (lenL / 2) ^ 2 := (Real.cosh_sq _).symm
  have hC0 : Real.cosh (lenL / 2) ≠ 0 := (Real.cosh_pos _).ne'
  rw [e1, Real.sinh_two_mul, hc2L, Real.tanh_eq_sinh_div_cosh (lenL / 2), hsL, hcL]
  field_simp
  linear_combination (2 * Real.sinh (lenL / 2) * (Real.cosh (lenL / 2) ^ 2 - Real.sinh (lenL / 2) ^ 2)) * hS

/-- Poincaré 球模型里的欧氏向量估计（第 728 行）：$e,f$ 为单位向量、夹角 $\vartheta$，$|w|\le p_0$、$w\cdot f=c$、
$w\cdot e\le b$、$0<b\le c\le p_0$。「沿 $f$ 分解 $w$ 得 $b\ge c\cos\vartheta-\sqrt{p_0^2-c^2}\sin\vartheta$」。 -/
theorem b_ge_of_decomp {e f w : EuclideanSpace ℝ (Fin 3)} {b c p₀ ϑ : ℝ}
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ π) (hef : inner ℝ e f = Real.cos ϑ)
    (hw : ‖w‖ ≤ p₀) (hwf : inner ℝ w f = c) (hwe : inner ℝ w e ≤ b) (hcp : c ≤ p₀) :
    c * Real.cos ϑ - Real.sqrt (p₀ ^ 2 - c ^ 2) * Real.sin ϑ ≤ b := by
  have hfe : inner ℝ f e = Real.cos ϑ := by
    rw [real_inner_comm]
    exact hef
  have hcf : ‖c • f‖ ^ 2 = c ^ 2 := by
    rw [norm_smul, hf, mul_one, Real.norm_eq_abs, sq_abs]
  have hkf : ‖Real.cos ϑ • f‖ ^ 2 = Real.cos ϑ ^ 2 := by
    rw [norm_smul, hf, mul_one, Real.norm_eq_abs, sq_abs]
  set y : EuclideanSpace ℝ (Fin 3) := w - c • f with hy_def
  set u : EuclideanSpace ℝ (Fin 3) := e - Real.cos ϑ • f with hu_def
  have key1 : inner ℝ y u = inner ℝ w e - c * Real.cos ϑ := by
    rw [hy_def, hu_def]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hwf, hfe,
      real_inner_self_eq_norm_sq, hf]
    ring
  have key2 : ‖y‖ ^ 2 = ‖w‖ ^ 2 - c ^ 2 := by
    rw [hy_def, norm_sub_sq_real, real_inner_smul_right, hwf, hcf]
    ring
  have key3 : ‖u‖ ^ 2 = Real.sin ϑ ^ 2 := by
    rw [hu_def, norm_sub_sq_real, real_inner_smul_right, hef, he, hkf, Real.sin_sq]
    ring
  have hsin0 : 0 ≤ Real.sin ϑ := Real.sin_nonneg_of_nonneg_of_le_pi hϑ0 hϑ1
  have hu_eq : ‖u‖ = Real.sin ϑ := by
    rw [← Real.sqrt_sq (norm_nonneg u), key3, Real.sqrt_sq hsin0]
  have hw0 : 0 ≤ ‖w‖ := norm_nonneg w
  have hy_sq : ‖y‖ ^ 2 ≤ p₀ ^ 2 - c ^ 2 := by
    rw [key2]
    nlinarith
  have hy_le : ‖y‖ ≤ Real.sqrt (p₀ ^ 2 - c ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg y)]
    exact Real.sqrt_le_sqrt hy_sq
  have hprod : ‖y‖ * ‖u‖ ≤ Real.sqrt (p₀ ^ 2 - c ^ 2) * Real.sin ϑ :=
    mul_le_mul hy_le hu_eq.le (norm_nonneg _) (Real.sqrt_nonneg _)
  have hcs := abs_le.1 (le_trans (abs_real_inner_le_norm y u) hprod)
  linarith [hcs.1, key1, hwe]

/-- 「若 $b<c\cos\vartheta$，代入距离平方得 $|be-cf|\le p_0\sin\vartheta$；若 $b\ge c\cos\vartheta$，则由单调性代入 $b=c$
得 $|be-cf|\le 2p_0\sin(\vartheta/2)$。故后一界恒成立」。 -/
theorem norm_sub_le_of_decomp {e f : EuclideanSpace ℝ (Fin 3)} {b c p₀ ϑ : ℝ}
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ π) (hef : inner ℝ e f = Real.cos ϑ)
    (hb0 : 0 < b) (hbc : b ≤ c) (hcp : c ≤ p₀)
    (hb : c * Real.cos ϑ - Real.sqrt (p₀ ^ 2 - c ^ 2) * Real.sin ϑ ≤ b) :
    ‖b • e - c • f‖ ≤ 2 * p₀ * Real.sin (ϑ / 2) := by
  have hc0 : 0 < c := lt_of_lt_of_le hb0 hbc
  have hp0 : 0 ≤ p₀ := by linarith
  have hbe : ‖b • e‖ ^ 2 = b ^ 2 := by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  have hcf : ‖c • f‖ ^ 2 = c ^ 2 := by
    rw [norm_smul, hf, mul_one, Real.norm_eq_abs, sq_abs]
  have hD : ‖b • e - c • f‖ ^ 2 = b ^ 2 - 2 * b * c * Real.cos ϑ + c ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, hef, hbe, hcf]
    ring
  have hsc : Real.sin ϑ ^ 2 + Real.cos ϑ ^ 2 = 1 := Real.sin_sq_add_cos_sq ϑ
  have hDexp : ‖b • e - c • f‖ ^ 2 = (b - c * Real.cos ϑ) ^ 2 + c ^ 2 * Real.sin ϑ ^ 2 := by
    rw [hD]
    linear_combination (-c ^ 2) * hsc
  have hsin_eq : Real.sin ϑ = 2 * Real.sin (ϑ / 2) * Real.cos (ϑ / 2) := by
    have h : ϑ = 2 * (ϑ / 2) := by ring
    conv_lhs => rw [h]
    exact Real.sin_two_mul _
  have hcos_eq : Real.cos ϑ = 1 - 2 * Real.sin (ϑ / 2) ^ 2 := by
    have h : ϑ = 2 * (ϑ / 2) := by ring
    have hk := Real.sin_sq_add_cos_sq (ϑ / 2)
    conv_lhs => rw [h]
    rw [Real.cos_two_mul]
    linarith
  have hsk : Real.sin (ϑ / 2) ^ 2 + Real.cos (ϑ / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hs0 : 0 ≤ Real.sin (ϑ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hk1 : Real.cos (ϑ / 2) ≤ 1 := Real.cos_le_one _
  have hsinϑ0 : 0 ≤ Real.sin ϑ := Real.sin_nonneg_of_nonneg_of_le_pi hϑ0 hϑ1
  rcases le_or_gt 0 (b - c * Real.cos ϑ) with hm | hm
  · have hmM : b - c * Real.cos ϑ ≤ c * (1 - Real.cos ϑ) := by
      have e1 : c * (1 - Real.cos ϑ) = c - c * Real.cos ϑ := by ring
      rw [e1]
      linarith
    have hsq : (b - c * Real.cos ϑ) ^ 2 ≤ (c * (1 - Real.cos ϑ)) ^ 2 := by
      nlinarith [mul_self_le_mul_self hm hmM]
    have h2 : (c * (1 - Real.cos ϑ)) ^ 2 + c ^ 2 * Real.sin ϑ ^ 2 =
        (2 * c * Real.sin (ϑ / 2)) ^ 2 := by
      rw [hcos_eq, hsin_eq]
      linear_combination (4 * c ^ 2 * Real.sin (ϑ / 2) ^ 2) * hsk
    have hfinal : ‖b • e - c • f‖ ^ 2 ≤ (2 * c * Real.sin (ϑ / 2)) ^ 2 := by
      rw [hDexp, ← h2]
      linarith
    have h0 : 0 ≤ 2 * c * Real.sin (ϑ / 2) := mul_nonneg (by linarith) hs0
    have hnorm : ‖b • e - c • f‖ ≤ 2 * c * Real.sin (ϑ / 2) := by
      have := Real.sqrt_le_sqrt hfinal
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq h0] at this
    calc ‖b • e - c • f‖ ≤ 2 * c * Real.sin (ϑ / 2) := hnorm
      _ ≤ 2 * p₀ * Real.sin (ϑ / 2) := mul_le_mul_of_nonneg_right (by linarith) hs0
  · have hpsq : 0 ≤ p₀ ^ 2 - c ^ 2 := by nlinarith
    have hmlow : -(Real.sqrt (p₀ ^ 2 - c ^ 2) * Real.sin ϑ) ≤ b - c * Real.cos ϑ := by
      linarith [hb]
    have hmsq : (b - c * Real.cos ϑ) ^ 2 ≤ (Real.sqrt (p₀ ^ 2 - c ^ 2) * Real.sin ϑ) ^ 2 := by
      have := mul_self_le_mul_self (by linarith : 0 ≤ -(b - c * Real.cos ϑ))
        (by linarith : -(b - c * Real.cos ϑ) ≤ Real.sqrt (p₀ ^ 2 - c ^ 2) * Real.sin ϑ)
      nlinarith [this]
    have hsq_eq : (Real.sqrt (p₀ ^ 2 - c ^ 2) * Real.sin ϑ) ^ 2 = (p₀ ^ 2 - c ^ 2) * Real.sin ϑ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hpsq]
    have hfinal : ‖b • e - c • f‖ ^ 2 ≤ (p₀ * Real.sin ϑ) ^ 2 := by
      rw [hDexp]
      have e2 : (p₀ * Real.sin ϑ) ^ 2 = (p₀ ^ 2 - c ^ 2) * Real.sin ϑ ^ 2 + c ^ 2 * Real.sin ϑ ^ 2 := by
        ring
      rw [e2]
      linarith [hmsq, hsq_eq]
    have h0 : 0 ≤ p₀ * Real.sin ϑ := mul_nonneg hp0 hsinϑ0
    have hnorm : ‖b • e - c • f‖ ≤ p₀ * Real.sin ϑ := by
      have := Real.sqrt_le_sqrt hfinal
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq h0] at this
    have hk2 : Real.sin (ϑ / 2) * Real.cos (ϑ / 2) ≤ Real.sin (ϑ / 2) := by
      have := mul_le_mul_of_nonneg_left hk1 hs0
      simpa using this
    calc ‖b • e - c • f‖ ≤ p₀ * Real.sin ϑ := hnorm
      _ = p₀ * (2 * Real.sin (ϑ / 2) * Real.cos (ϑ / 2)) := by rw [hsin_eq]
      _ ≤ p₀ * (2 * Real.sin (ϑ / 2)) := mul_le_mul_of_nonneg_left (by linarith) hp0
      _ = 2 * p₀ * Real.sin (ϑ / 2) := by ring

/-- 「结合 Poincaré 距离公式有 $\sin\frac\vartheta2\ge\frac{\sinh(d/2)}{\sinh(2s)}$」的数值部分：Poincaré 公式给
$\sinh(d/2)=\delta/\sqrt{(1-|x|^2)(1-|y|^2)}$（公式本身属于双曲几何，阶段 4 接入）；$|x|,|y|\le p_0=\tanh s$、
$0\le\delta\le 2p_0\sin(\vartheta/2)$ 时右端不超过 $\sinh(2s)\sin(\vartheta/2)$。 -/
theorem poincare_bound {s δ nx ny ϑ : ℝ} (hs : 0 < s) (hnx0 : 0 ≤ nx) (hnx : nx ≤ Real.tanh s)
    (hny0 : 0 ≤ ny) (hny : ny ≤ Real.tanh s) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 2 * Real.tanh s * Real.sin (ϑ / 2)) :
    δ / Real.sqrt ((1 - nx ^ 2) * (1 - ny ^ 2)) ≤ Real.sinh (2 * s) * Real.sin (ϑ / 2) := by
  have hT1 : Real.tanh s < 1 := Real.tanh_lt_one s
  have hA : 0 < 1 - Real.tanh s ^ 2 := by
    have := mul_pos (sub_pos.2 hT1) (show (0 : ℝ) < 1 + Real.tanh s by linarith)
    nlinarith
  have hb1 : 0 ≤ 1 - nx ^ 2 := by nlinarith
  have hb2 : 0 ≤ 1 - ny ^ 2 := by nlinarith
  have h1 : 1 - Real.tanh s ^ 2 ≤ 1 - nx ^ 2 := by nlinarith
  have h2 : 1 - Real.tanh s ^ 2 ≤ 1 - ny ^ 2 := by nlinarith
  have hX : (1 - Real.tanh s ^ 2) * (1 - Real.tanh s ^ 2) ≤ (1 - nx ^ 2) * (1 - ny ^ 2) :=
    mul_le_mul h1 h2 hA.le hb1
  have hsq : 1 - Real.tanh s ^ 2 ≤ Real.sqrt ((1 - nx ^ 2) * (1 - ny ^ 2)) :=
    (Real.le_sqrt' hA).2 (by rw [sq]; exact hX)
  have hid : 2 * Real.tanh s / (1 - Real.tanh s ^ 2) = Real.sinh (2 * s) := by
    have hcs := Real.cosh_sq s
    have hC := Real.cosh_pos s
    have hden : 1 - (Real.sinh s / Real.cosh s) ^ 2 = 1 / Real.cosh s ^ 2 := by
      field_simp
      linarith
    rw [Real.tanh_eq_sinh_div_cosh, hden, Real.sinh_two_mul]
    field_simp
  have step1 := div_le_div_of_nonneg_left hδ0 hA hsq
  have step2 := div_le_div_of_nonneg_right hδ hA.le
  have step3 : 2 * Real.tanh s * Real.sin (ϑ / 2) / (1 - Real.tanh s ^ 2) =
      2 * Real.tanh s / (1 - Real.tanh s ^ 2) * Real.sin (ϑ / 2) := by
    ring
  rw [step3, hid] at step2
  exact le_trans step1 step2

/-- $U=\sin\alpha=\sinh(s/2)/\sinh(2s)$（第 734 行）。 -/
noncomputable def capU : ℝ := Real.sinh (sepS / 2) / Real.sinh (2 * sepS)

/-- $\sin\beta=\sinh(L/2)/\sinh(2s)$（第 734 行）。 -/
noncomputable def capSinBeta : ℝ := Real.sinh (lenL / 2) / Real.sinh (2 * sepS)

/-- 「间距不小于 $s$ 的两邻点对应球冠内部不交」：$d\ge s$、$\vartheta\in[0,\pi]$、$\sin(\vartheta/2)\ge\sinh(d/2)/\sinh(2s)$
时 $\vartheta\ge 2\alpha$。 -/
theorem caps_disjoint {d ϑ : ℝ} (hd : sepS ≤ d) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ π)
    (h : Real.sinh (d / 2) / Real.sinh (2 * sepS) ≤ Real.sin (ϑ / 2)) :
    2 * Real.arcsin capU ≤ ϑ := by
  have hlog : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hsep : 0 < sepS := by
    unfold sepS
    exact hlog
  have hpos2 : 0 < Real.sinh (2 * sepS) := Real.sinh_pos_iff.2 (by linarith)
  have hpos1 : 0 < Real.sinh (sepS / 2) := Real.sinh_pos_iff.2 (by linarith)
  have hU0 : 0 ≤ capU := by
    unfold capU
    exact div_nonneg hpos1.le hpos2.le
  have hUle : capU ≤ Real.sinh (d / 2) / Real.sinh (2 * sepS) := by
    unfold capU
    refine div_le_div_of_nonneg_right ?_ hpos2.le
    exact Real.sinh_le_sinh.2 (by linarith)
  have hx : capU ≤ Real.sin (ϑ / 2) := le_trans hUle h
  have hsin1 : Real.sin (ϑ / 2) ≤ 1 := Real.sin_le_one _
  have harc : Real.arcsin capU ≤ ϑ / 2 :=
    (Real.arcsin_le_iff_le_sin ⟨by linarith, by linarith⟩ ⟨by linarith [Real.pi_pos], by linarith⟩).2 hx
  linarith

/-- 「对于间距小于 $s$ 的例外点对……其方向角距仍至少为 $2\beta$」：$d\ge L$ 时 $\vartheta\ge 2\beta$。 -/
theorem caps_exceptional {d ϑ : ℝ} (hd : lenL ≤ d) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ π)
    (h : Real.sinh (d / 2) / Real.sinh (2 * sepS) ≤ Real.sin (ϑ / 2)) :
    2 * Real.arcsin capSinBeta ≤ ϑ := by
  have hlog : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hsep : 0 < sepS := by
    unfold sepS
    exact hlog
  have hlen : 0 < lenL := by
    unfold lenL
    linarith
  have hpos2 : 0 < Real.sinh (2 * sepS) := Real.sinh_pos_iff.2 (by linarith)
  have hpos3 : 0 < Real.sinh (lenL / 2) := Real.sinh_pos_iff.2 (by linarith)
  have hB0 : 0 ≤ capSinBeta := by
    unfold capSinBeta
    exact div_nonneg hpos3.le hpos2.le
  have hBle : capSinBeta ≤ Real.sinh (d / 2) / Real.sinh (2 * sepS) := by
    unfold capSinBeta
    refine div_le_div_of_nonneg_right ?_ hpos2.le
    exact Real.sinh_le_sinh.2 (by linarith)
  have hx : capSinBeta ≤ Real.sin (ϑ / 2) := le_trans hBle h
  have hsin1 : Real.sin (ϑ / 2) ≤ 1 := Real.sin_le_one _
  have harc : Real.arcsin capSinBeta ≤ ϑ / 2 :=
    (Real.arcsin_le_iff_le_sin ⟨by linarith, by linarith⟩ ⟨by linarith [Real.pi_pos], by linarith⟩).2 hx
  linarith

/-- 「$8L\le\ldots\le 4s=8L$」中的 $4s=8L$。 -/
theorem four_sepS_eq : 4 * sepS = 8 * lenL := by
  unfold sepS lenL
  ring

/-- 「故每条链至多 $8$ 个点，例外边数不超过邻点数 $k_v$ 的 $7/8$」：各连通分量是至多 $8$ 点的链（$c_i$ 点、$c_i-1$ 条边）。$c_i\le 8$ 这一前提（链的结构、每链至多 8 点，原稿第 736 至 742 行）
是作者自己的组合论证，本定理只证由它推出的边数算术。 -/
theorem chain_edges_le {m : ℕ} (c : Fin m → ℕ) (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 8) :
    (∑ i, ((c i : ℝ) - 1)) ≤ 7 / 8 * ∑ i, (c i : ℝ) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h8 : (c i : ℝ) ≤ 8 := by exact_mod_cast (hc i).2
  linarith

/-- $c=\cos\alpha$（第 744 行）。 -/
noncomputable def capC : ℝ := Real.cos (Real.arcsin capU)

/-- $v_0=\sin\beta/\sin\alpha$（第 744 行）。 -/
noncomputable def capV0 : ℝ := capSinBeta / capU

/-- $t=\tan\beta/\tan\alpha$（第 744 行）。 -/
noncomputable def capT : ℝ := Real.tan (Real.arcsin capSinBeta) / Real.tan (Real.arcsin capU)

/-- 单球冠面积 $A=2\pi(1-c)$（第 744 行）。 -/
noncomputable def capArea : ℝ := 2 * π * (1 - capC)

/-- 球面透镜面积 $O=2\pi-4\arcsin v_0-4c\arccos t$（第 744 行，由 Gauss–Bonnet；公式本身属于球面几何，本文件当作定义）。 -/
noncomputable def lensArea : ℝ := 2 * π - 4 * Real.arcsin capV0 - 4 * capC * Real.arccos capT

/-- $\sinh s=7/24$。 -/
private theorem sinh_sepS_eq : Real.sinh sepS = 7 / 24 := by
  rw [Real.sinh_eq, Real.exp_neg, exp_sepS_eq]
  norm_num

/-- $\sinh 2s=175/288$。 -/
private theorem sinh_two_sepS_eq : Real.sinh (2 * sepS) = 175 / 288 := by
  rw [Real.sinh_two_mul, sinh_sepS_eq, cosh_sepS_eq]
  norm_num

/-- $\sinh(s/2)=1/(4\sqrt3)$。 -/
private theorem sinh_half_sepS_eq : Real.sinh (sepS / 2) = 1 / (4 * Real.sqrt 3) := by
  have h := latA_eq
  unfold latA at h
  have h' : Real.sinh (sepS / 2) = 1 / (2 * Real.sqrt 3) / 2 := by linarith
  rw [h']
  ring

/-- $(1/(4\sqrt3))^2=1/48$。 -/
private theorem inv_four_sqrt_three_sq : (1 / (4 * Real.sqrt 3)) ^ 2 = 1 / 48 := by
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- $U^2=1728/30625$（$U=\sinh(s/2)/\sinh(2s)$）。 -/
private theorem capU_sq_eq : capU ^ 2 = 1728 / 30625 := by
  unfold capU
  rw [sinh_half_sepS_eq, sinh_two_sepS_eq, div_pow, inv_four_sqrt_three_sq]
  norm_num

/-- $\cosh(s/2)=7\sqrt3/12$。 -/
private theorem cosh_half_sepS_eq : Real.cosh (sepS / 2) = 7 * Real.sqrt 3 / 12 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hc2 : Real.cosh (sepS / 2) ^ 2 = 49 / 48 := by
    rw [Real.cosh_sq, sinh_half_sepS_eq, inv_four_sqrt_three_sq]
    norm_num
  have hd2 : (7 * Real.sqrt 3 / 12) ^ 2 = 49 / 48 := by
    rw [div_pow, mul_pow, hs3]
    norm_num
  have hcpos : 0 < Real.cosh (sepS / 2) := Real.cosh_pos _
  have hdpos : 0 < 7 * Real.sqrt 3 / 12 := by
    have : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    positivity
  nlinarith [hc2, hd2, hcpos, hdpos]

/-- $\sinh^2(L/2)=(7\sqrt3/12-1)/2$。 -/
private theorem sinh_sq_lenL_half : Real.sinh (lenL / 2) ^ 2 = (7 * Real.sqrt 3 / 12 - 1) / 2 := by
  have hL : sepS / 2 = 2 * (lenL / 2) := by
    unfold lenL sepS
    ring
  rw [← cosh_half_sepS_eq, hL, Real.cosh_two_mul, Real.cosh_sq]
  ring

/-- $v_0=\sinh(L/2)/\sinh(s/2)$（$\sinh 2s$ 约去）。 -/
private theorem capV0_eq : capV0 = Real.sinh (lenL / 2) / Real.sinh (sepS / 2) := by
  have hne : Real.sinh (2 * sepS) ≠ 0 := by
    rw [sinh_two_sepS_eq]
    norm_num
  unfold capV0 capSinBeta capU
  rw [div_div_div_cancel_right₀ hne]

/-- 「由精确代数关系 $U^2=1728/30625$、$v_0^2=2\sqrt3/(4\sqrt3+7)$、$t^2=v_0^2(1-U^2)/(1-U^2v_0^2)$」。 -/
theorem cap_exact :
    capU ^ 2 = 1728 / 30625 ∧ capV0 ^ 2 = 2 * Real.sqrt 3 / (4 * Real.sqrt 3 + 7) ∧
      capT ^ 2 = capV0 ^ 2 * (1 - capU ^ 2) / (1 - capU ^ 2 * capV0 ^ 2) := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hV2 : capV0 ^ 2 = 2 * Real.sqrt 3 / (4 * Real.sqrt 3 + 7) := by
    rw [capV0_eq, div_pow, sinh_sq_lenL_half, sinh_half_sepS_eq, inv_four_sqrt_three_sq]
    have e : (7 * Real.sqrt 3 / 12 - 1) / 2 / (1 / 48) = 14 * Real.sqrt 3 - 24 := by ring
    rw [e, eq_div_iff (by positivity)]
    linear_combination 56 * hs3
  have hU2 := capU_sq_eq
  have hU0 : capU ≠ 0 := by
    intro h
    rw [h] at hU2
    norm_num at hU2
  have hsB : capSinBeta = capV0 * capU := by
    unfold capV0
    rw [div_mul_cancel₀ _ hU0]
  have hV1 : capV0 ^ 2 < 1 := by
    rw [hV2, div_lt_one (by positivity)]
    linarith [Real.sqrt_nonneg 3]
  have hV0 : 0 ≤ capV0 ^ 2 := sq_nonneg _
  have hsB2 : capSinBeta ^ 2 = capV0 ^ 2 * capU ^ 2 := by
    rw [hsB, mul_pow]
  have hpos1 : 0 < 1 - capSinBeta ^ 2 := by
    rw [hsB2, hU2]
    nlinarith
  have hpos2 : 0 < 1 - capU ^ 2 := by
    rw [hU2]
    norm_num
  have hpos3 : 0 < 1 - capU ^ 2 * capV0 ^ 2 := by
    rw [hU2]
    nlinarith
  have hd1 : 1 - capV0 ^ 2 * capU ^ 2 ≠ 0 := by
    rw [mul_comm]
    exact hpos3.ne'
  have hd2 : 1 - capU ^ 2 * capV0 ^ 2 ≠ 0 := hpos3.ne'
  have hT : capT = (capSinBeta / Real.sqrt (1 - capSinBeta ^ 2)) / (capU / Real.sqrt (1 - capU ^ 2)) := by
    unfold capT
    rw [Real.tan_arcsin, Real.tan_arcsin]
  refine ⟨capU_sq_eq, hV2, ?_⟩
  rw [hT]
  simp only [div_pow, Real.sq_sqrt hpos1.le, Real.sq_sqrt hpos2.le]
  rw [hsB2]
  field_simp

/-- 「及 $265/153<\sqrt3<97/56$」。 -/
theorem sqrt_three_bounds_packing : 265 / 153 < Real.sqrt 3 ∧ Real.sqrt 3 < 97 / 56 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  constructor
  · nlinarith
  · nlinarith

/-- 非负数的平方比较：$b^2<x^2$ 推出 $b<x$（$b,x\ge0$）。 -/
private theorem lt_of_sq_lt_sq_left {b x : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) (h : b ^ 2 < x ^ 2) : b < x := by
  nlinarith

/-- 非负数的平方比较：$x^2<b^2$ 推出 $x<b$（$x,b\ge0$）。 -/
private theorem lt_of_sq_lt_sq_right {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (h : x ^ 2 < b ^ 2) : x < b := by
  nlinarith

/-- $\sin(\pi/6+d)=\frac12\cos d+\frac{\sqrt3}2\sin d$（两角和公式）。 -/
private lemma sin_pi_div_six_add (d : ℝ) :
    Real.sin (π / 6 + d) = Real.cos d / 2 + Real.sqrt 3 / 2 * Real.sin d := by
  rw [Real.sin_add, Real.sin_pi_div_six, Real.cos_pi_div_six]
  ring

/-- $1.732<\sqrt3<1.7321$。 -/
private lemma sqrt_three_bounds_tight :
    (1732 / 1000 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 17321 / 10000 := by
  constructor
  · rw [Real.lt_sqrt (show (0 : ℝ) ≤ 1732 / 1000 by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (show (0 : ℝ) < 17321 / 10000 by norm_num)]
    norm_num

/-- 当 $-1/50\le d\le0$ 时 $-10^{-6}\le\sin d-d\le2\cdot10^{-6}$。 -/
private lemma sin_sub_self_bounds {d : ℝ} (h1 : -(1 / 50 : ℝ) ≤ d) (h2 : d ≤ 0) :
    -(1 / 1000000 : ℝ) ≤ Real.sin d - d ∧ Real.sin d - d ≤ 2 / 1000000 := by
  have hb := Real.sin_bound (x := d) (by rw [abs_le]; constructor <;> linarith)
  rw [abs_of_nonpos h2, abs_le] at hb
  obtain ⟨hb1, hb2⟩ := hb
  have hneg : 0 ≤ -d := by linarith
  have h3u : (-d) ^ 3 ≤ 1 / 125000 :=
    (pow_le_pow_left₀ hneg (show -d ≤ (1 / 50 : ℝ) by linarith) 3).trans (by norm_num)
  have h3l : 0 ≤ (-d) ^ 3 := pow_nonneg hneg 3
  have h5u : (-d) ^ 5 ≤ 1 / 312500000 :=
    (pow_le_pow_left₀ hneg (show -d ≤ (1 / 50 : ℝ) by linarith) 5).trans (by norm_num)
  have h5l : 0 ≤ (-d) ^ 5 := pow_nonneg hneg 5
  have e3 : d ^ 3 = -((-d) ^ 3) := by ring
  constructor <;> linarith

/-- 当 $|d|\le1/50$ 时 $|\cos d-(1-d^2/2)|\le10^{-8}$。 -/
private lemma cos_sub_quadratic_bound {d : ℝ} (h1 : -(1 / 50 : ℝ) ≤ d) (h2 : d ≤ 1 / 50) :
    |Real.cos d - (1 - d ^ 2 / 2)| ≤ 1 / 100000000 := by
  have habs : |d| ≤ 1 / 50 := abs_le.2 ⟨h1, h2⟩
  have hb := Real.cos_bound (x := d) (by linarith)
  have h4 : |d| ^ 4 ≤ 1 / 6250000 :=
    (pow_le_pow_left₀ (abs_nonneg d) habs 4).trans (by norm_num)
  linarith

/-- 当 $-1/50\le d\le-1/1000$ 时，$\sin(\pi/6+d)$ 的上界。 -/
private lemma sin_pi_div_six_add_le {d : ℝ} (h1 : -(1 / 50 : ℝ) ≤ d) (h2 : d ≤ -(1 / 1000)) :
    Real.sin (π / 6 + d) ≤ (1 - d ^ 2 / 2 + 1 / 100000000) / 2 + 1732 / 2000 * (d + 2 / 1000000) := by
  rw [sin_pi_div_six_add]
  have hc := (abs_le.1 (cos_sub_quadratic_bound h1 (by linarith))).2
  have hs := (sin_sub_self_bounds h1 (by linarith)).2
  have hsn : Real.sin d ≤ 0 := by linarith
  have hprod := mul_nonneg (sub_nonneg.2 sqrt_three_bounds_tight.1.le) (neg_nonneg.2 hsn)
  nlinarith [hc, hprod, hs]

/-- 当 $-1/50\le d\le-1/1000$ 时，$\sin(\pi/6+d)$ 的下界。 -/
private lemma le_sin_pi_div_six_add {d : ℝ} (h1 : -(1 / 50 : ℝ) ≤ d) (h2 : d ≤ -(1 / 1000)) :
    (1 - d ^ 2 / 2 - 1 / 100000000) / 2 + 17321 / 20000 * (d - 1 / 1000000) ≤ Real.sin (π / 6 + d) := by
  rw [sin_pi_div_six_add]
  have hc := (abs_le.1 (cos_sub_quadratic_bound h1 (by linarith))).1
  have hs := (sin_sub_self_bounds h1 (by linarith)).1
  have hsn : Real.sin d ≤ 0 := by linarith [(sin_sub_self_bounds h1 (by linarith)).2]
  have hprod := mul_nonneg (sub_nonneg.2 sqrt_three_bounds_tight.2.le) (neg_nonneg.2 hsn)
  nlinarith [hc, hprod, hs]

/-- 若 $\sin\theta<v$ 且 $v\in[-1,1]$、$\theta\in[-\pi/2,\pi/2]$，则 $\theta<\arcsin v$。 -/
private lemma lt_arcsin_of_sin_lt {v θ : ℝ} (hv : v ∈ Set.Icc (-1 : ℝ) 1)
    (hθ : θ ∈ Set.Icc (-(π / 2)) (π / 2)) (h : Real.sin θ < v) : θ < Real.arcsin v :=
  (Real.strictMonoOn_sin.lt_iff_lt hθ (Real.arcsin_mem_Icc v)).1
    (by rw [Real.sin_arcsin hv.1 hv.2]; exact h)

/-- 若 $v<\sin\theta$ 且 $v\in[-1,1]$、$\theta\in[-\pi/2,\pi/2]$，则 $\arcsin v<\theta$。 -/
private lemma arcsin_lt_of_lt_sin {v θ : ℝ} (hv : v ∈ Set.Icc (-1 : ℝ) 1)
    (hθ : θ ∈ Set.Icc (-(π / 2)) (π / 2)) (h : v < Real.sin θ) : Real.arcsin v < θ :=
  (Real.strictMonoOn_sin.lt_iff_lt (Real.arcsin_mem_Icc v) hθ).1
    (by rw [Real.sin_arcsin hv.1 hv.2]; exact h)

/-- 锚点：$A$、$O$ 的数值（$A\approx0.17984$、$O\approx0.07165$），钉住两个定义。 -/
theorem capArea_lensArea_bounds :
    179 / 1000 < capArea ∧ capArea < 181 / 1000 ∧ 71 / 1000 < lensArea ∧ lensArea < 72 / 1000 := by
  obtain ⟨hs3lo, hs3hi⟩ := sqrt_three_bounds_tight
  have hsepS0 : 0 < sepS := by
    unfold sepS
    exact Real.log_pos (by norm_num)
  have hlenL0 : 0 < lenL := by
    rw [lenL_eq_half_sepS]
    linarith
  have hPi1 : (31415 / 10000 : ℝ) < π := lt_of_eq_of_lt (by norm_num) Real.pi_gt_d4
  have hPi2 : π < 31416 / 10000 := lt_of_lt_of_eq Real.pi_lt_d4 (by norm_num)
  -- U、sin β、v0、t 的正性与上界
  have hU2 := capU_sq_eq
  have hUpos : 0 < capU := by
    unfold capU
    exact div_pos (Real.sinh_pos_iff.2 (by linarith)) (Real.sinh_pos_iff.2 (by linarith))
  have hUlt : capU < 1 := by nlinarith
  have hSBpos : 0 < capSinBeta := by
    unfold capSinBeta
    exact div_pos (Real.sinh_pos_iff.2 (by linarith)) (Real.sinh_pos_iff.2 (by linarith))
  have hSBlt : capSinBeta < 1 := by
    unfold capSinBeta
    rw [div_lt_one (Real.sinh_pos_iff.2 (by linarith))]
    exact Real.sinh_lt_sinh.2 (by rw [lenL_eq_half_sepS]; linarith)
  have hV0pos : 0 < capV0 := by
    rw [capV0_eq]
    exact div_pos (Real.sinh_pos_iff.2 (by linarith)) (Real.sinh_pos_iff.2 (by linarith))
  have hTpos : 0 < capT := by
    unfold capT
    exact div_pos
      (Real.tan_pos_of_pos_of_lt_pi_div_two (Real.arcsin_pos.2 hSBpos)
        (Real.arcsin_lt_pi_div_two.2 hSBlt))
      (Real.tan_pos_of_pos_of_lt_pi_div_two (Real.arcsin_pos.2 hUpos)
        (Real.arcsin_lt_pi_div_two.2 hUlt))
  -- v0² = 2√3/(4√3+7) 与 t² 的精确式，代入 √3 的界
  have hyLo : (4987 / 10000 : ℝ) ^ 2 < capV0 ^ 2 := by
    rw [cap_exact.2.1, lt_div_iff₀ (by positivity)]
    nlinarith
  have hyHi : capV0 ^ 2 < (49872 / 100000 : ℝ) ^ 2 := by
    rw [cap_exact.2.1, div_lt_iff₀ (by positivity)]
    nlinarith
  have hV_lo : (4987 / 10000 : ℝ) < capV0 := by nlinarith
  have hV_hi : capV0 < 49872 / 100000 := by nlinarith
  have hT2 := cap_exact.2.2
  rw [hU2] at hT2
  have hTlo2 : (487861 / 1000000 : ℝ) ^ 2 < capT ^ 2 := by
    rw [hT2, lt_div_iff₀ (by nlinarith)]
    nlinarith
  have hTlo : (487861 / 1000000 : ℝ) < capT := by nlinarith
  have hThi2 : capT ^ 2 < (487884 / 1000000 : ℝ) ^ 2 := by
    rw [hT2, div_lt_iff₀ (by nlinarith)]
    nlinarith
  have hThi : capT < 487884 / 1000000 := by nlinarith
  -- capC = √(1 − U²)
  have hCdef : capC = Real.sqrt (1 - capU ^ 2) := Real.cos_arcsin capU
  have hC_lo : (971378 / 1000000 : ℝ) < capC := by
    rw [hCdef, hU2, Real.lt_sqrt (show (0 : ℝ) ≤ 971378 / 1000000 by norm_num)]
    norm_num
  have hC_hi : capC < 971379 / 1000000 := by
    rw [hCdef, hU2, Real.sqrt_lt' (show (0 : ℝ) < 971379 / 1000000 by norm_num)]
    norm_num
  -- arcsin v0 与 arcsin t 的角度界（经 sin(π/6+d) 与小角估计）
  have hS1 : Real.sin (π / 6 + -(151 / 100000 : ℝ)) < 4987 / 10000 :=
    (sin_pi_div_six_add_le (by norm_num) (by norm_num)).trans_lt (by norm_num)
  have hS2 : (49872 / 100000 : ℝ) < Real.sin (π / 6 + -(147 / 100000 : ℝ)) :=
    lt_of_lt_of_le (by norm_num) (le_sin_pi_div_six_add (by norm_num) (by norm_num))
  have hT1 : Real.sin (π / 6 + -(1397 / 100000 : ℝ)) < 487861 / 1000000 :=
    (sin_pi_div_six_add_le (by norm_num) (by norm_num)).trans_lt (by norm_num)
  have hT2' : (487884 / 1000000 : ℝ) < Real.sin (π / 6 + -(1393 / 100000 : ℝ)) :=
    lt_of_lt_of_le (by norm_num) (le_sin_pi_div_six_add (by norm_num) (by norm_num))
  have hA_lo : π / 6 + -(151 / 100000 : ℝ) < Real.arcsin capV0 :=
    lt_arcsin_of_sin_lt ⟨by linarith, by linarith⟩
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ (lt_trans hS1 hV_lo)
  have hA_hi : Real.arcsin capV0 < π / 6 + -(147 / 100000 : ℝ) :=
    arcsin_lt_of_lt_sin ⟨by linarith, by linarith⟩
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ (lt_trans hV_hi hS2)
  have hB_lo : π / 6 + -(1397 / 100000 : ℝ) < Real.arcsin capT :=
    lt_arcsin_of_sin_lt ⟨by linarith, by linarith⟩
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ (lt_trans hT1 hTlo)
  have hB_hi : Real.arcsin capT < π / 6 + -(1393 / 100000 : ℝ) :=
    arcsin_lt_of_lt_sin ⟨by linarith, by linarith⟩
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ (lt_trans hThi hT2')
  -- arccos t = π/2 − arcsin t
  have hacos : Real.arccos capT = π / 2 - Real.arcsin capT :=
    Real.arccos_eq_pi_div_two_sub_arcsin capT
  have hBc_lo : π / 3 + 1393 / 100000 ≤ Real.arccos capT := by
    rw [hacos]
    linarith
  have hBc_hi : Real.arccos capT ≤ π / 3 + 1397 / 100000 := by
    rw [hacos]
    linarith
  have hL1 : (971378 / 1000000 : ℝ) * (π / 3 + 1393 / 100000) ≤ capC * Real.arccos capT :=
    mul_le_mul hC_lo.le hBc_lo (by linarith [Real.pi_gt_three]) (by linarith)
  have hL2 : capC * Real.arccos capT ≤ (971379 / 1000000 : ℝ) * (π / 3 + 1397 / 100000) :=
    mul_le_mul hC_hi.le hBc_hi (by linarith [Real.pi_gt_three, hBc_lo]) (by linarith)
  have hArea1 : (179 / 1000 : ℝ) < capArea := by
    unfold capArea
    have hm := mul_le_mul_of_nonneg_right hPi1.le (show (0 : ℝ) ≤ 1 - capC by linarith)
    linarith
  have hArea2 : capArea < 181 / 1000 := by
    unfold capArea
    have hm := mul_le_mul_of_nonneg_right hPi2.le (show (0 : ℝ) ≤ 1 - capC by linarith)
    linarith
  have hLens1 : (71 / 1000 : ℝ) < lensArea := by
    unfold lensArea
    linarith [hA_hi, hL2, hPi1]
  have hLens2 : lensArea < 72 / 1000 := by
    unfold lensArea
    linarith [hA_lo, hL1, hPi2]
  exact ⟨hArea1, hArea2, hLens1, hLens2⟩

/-- 「易核验 $9713<10^4c<9714$、$10^4v_0>4987$、$4878<10^4t<4879$，且 $\sqrt{1-t^2}<7/8$、$2/\sqrt3<7/6$」。 -/
theorem cap_numeric :
    9713 < 10 ^ 4 * capC ∧ 10 ^ 4 * capC < 9714 ∧ 4987 < 10 ^ 4 * capV0 ∧
    4878 < 10 ^ 4 * capT ∧ 10 ^ 4 * capT < 4879 ∧ Real.sqrt (1 - capT ^ 2) < 7 / 8 ∧
    2 / Real.sqrt 3 < 7 / 6 := by
  obtain ⟨hb1, hb2⟩ := sqrt_three_bounds_packing
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h73 : 2 / Real.sqrt 3 < 7 / 6 := by
    rw [div_lt_iff₀ hs3pos]
    linarith
  have hlog : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hsepS : 0 < sepS := by
    unfold sepS
    exact hlog
  have hlenL : 0 < lenL := by
    unfold lenL
    linarith
  have hU2 := capU_sq_eq
  have hUpos : 0 < capU := by
    unfold capU
    exact div_pos (Real.sinh_pos_iff.2 (by linarith)) (by rw [sinh_two_sepS_eq]; norm_num)
  have hsh2 : 0 < Real.sinh (2 * sepS) := by
    rw [sinh_two_sepS_eq]
    norm_num
  have hsBpos : 0 < capSinBeta := by
    unfold capSinBeta
    exact div_pos (Real.sinh_pos_iff.2 (by linarith)) hsh2
  have hsh1 : 0 < Real.sinh (sepS / 2) := Real.sinh_pos_iff.2 (by linarith)
  have hVnn : 0 ≤ capV0 := by
    rw [capV0_eq]
    exact div_nonneg (Real.sinh_pos_iff.2 (by linarith)).le hsh1.le
  have hsB : capSinBeta = capV0 * capU := by
    unfold capV0
    rw [div_mul_cancel₀ _ hUpos.ne']
  have hV2 := cap_exact.2.1
  have hVlo : 530 / 2131 < capV0 ^ 2 := by
    rw [hV2, lt_div_iff₀ (by positivity)]
    linarith
  have hVhi : capV0 ^ 2 < 97 / 390 := by
    rw [hV2, div_lt_iff₀ (by positivity)]
    linarith
  have hV1 : capV0 ^ 2 < 1 := by linarith
  have hC2 : capC ^ 2 = 28897 / 30625 := by
    unfold capC
    rw [Real.cos_arcsin, Real.sq_sqrt (by rw [capU_sq_eq]; norm_num), capU_sq_eq]
    norm_num
  have hC0 : 0 ≤ capC := by
    unfold capC
    exact Real.cos_arcsin_nonneg _
  have hCL : 9713 / 10 ^ 4 < capC := lt_of_sq_lt_sq_left (by norm_num) hC0 (by rw [hC2]; norm_num)
  have hCU : capC < 9714 / 10 ^ 4 := lt_of_sq_lt_sq_right hC0 (by norm_num) (by rw [hC2]; norm_num)
  have hV0lo : 4987 / 10 ^ 4 < capV0 :=
    lt_of_sq_lt_sq_left (by norm_num) hVnn ((by norm_num : (4987 / 10 ^ 4 : ℝ) ^ 2 < 530 / 2131).trans hVlo)
  have hsB2lt : capSinBeta ^ 2 < 1 := by
    rw [hsB, mul_pow, hU2]
    nlinarith
  have hpos1 : 0 < 1 - capSinBeta ^ 2 := by linarith
  have hpos2 : 0 < 1 - capU ^ 2 := by
    rw [hU2]
    norm_num
  have hTpos : 0 < capT := by
    unfold capT
    rw [Real.tan_arcsin, Real.tan_arcsin]
    exact div_pos (div_pos hsBpos (Real.sqrt_pos.2 hpos1)) (div_pos hUpos (Real.sqrt_pos.2 hpos2))
  have hT2 : capT ^ 2 = capV0 ^ 2 * (28897 / 30625) / (1 - 1728 / 30625 * capV0 ^ 2) := by
    rw [cap_exact.2.2, capU_sq_eq]
    norm_num
  have hden : 0 < 1 - 1728 / 30625 * capV0 ^ 2 := by linarith
  have hT2lo : (4878 / 10 ^ 4 : ℝ) ^ 2 < capT ^ 2 := by
    rw [hT2, lt_div_iff₀ hden]
    nlinarith
  have hT2hi : capT ^ 2 < (4879 / 10 ^ 4 : ℝ) ^ 2 := by
    rw [hT2, div_lt_iff₀ hden]
    nlinarith
  have hTlo : 4878 / 10 ^ 4 < capT := lt_of_sq_lt_sq_left (by norm_num) hTpos.le hT2lo
  have hThi : capT < 4879 / 10 ^ 4 := lt_of_sq_lt_sq_right hTpos.le (by norm_num) hT2hi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num at hT2lo ⊢
    linarith
  · exact h73

/-- 「置 $d=\pi/6-\arcsin v_0\le 2(1/2-v_0)/\sqrt3$」（$0\le v_0\le 1/2$）。 -/
theorem pi_div_six_sub_arcsin_le {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 2) :
    π / 6 - Real.arcsin v ≤ 2 * (1 / 2 - v) / Real.sqrt 3 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hasin : Real.arcsin (1 / 2) = π / 6 := by
    rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have hanti : AntitoneOn (fun x : ℝ => Real.arcsin x - 2 / Real.sqrt 3 * x) (Set.Icc 0 (1 / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2))
    · exact (Real.continuous_arcsin.sub (continuous_const.mul continuous_id)).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      have hx1 : x ≠ -1 := by
        intro h
        linarith [hx.1]
      have hx2 : x ≠ 1 := by
        intro h
        linarith [hx.2]
      have hd := (Real.hasDerivAt_arcsin hx1 hx2).sub ((hasDerivAt_id' x).const_mul (2 / Real.sqrt 3))
      exact hd.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx1 : x ≠ -1 := by
        intro h
        linarith [hx.1]
      have hx2 : x ≠ 1 := by
        intro h
        linarith [hx.2]
      have hd : HasDerivAt (fun y : ℝ => Real.arcsin y - 2 / Real.sqrt 3 * y)
          (1 / Real.sqrt (1 - x ^ 2) - 2 / Real.sqrt 3 * 1) x :=
        (Real.hasDerivAt_arcsin hx1 hx2).sub ((hasDerivAt_id' x).const_mul (2 / Real.sqrt 3))
      rw [hd.deriv]
      have hsx : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.2 (by nlinarith [hx.1, hx.2])
      have hsx2 : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith [hx.1, hx.2])
      have hsx0 : 0 ≤ Real.sqrt (1 - x ^ 2) := hsx.le
      have hkey : Real.sqrt 3 ≤ 2 * Real.sqrt (1 - x ^ 2) := by
        nlinarith [hx.1, hx.2]
      have hdiv : 1 / Real.sqrt (1 - x ^ 2) ≤ 2 / Real.sqrt 3 := by
        rw [div_le_div_iff₀ hsx hs3pos]
        linarith
      linarith
  have key := hanti ⟨h0, h1⟩ ⟨by norm_num, le_rfl⟩ h1
  dsimp only at key
  rw [hasin] at key
  have e : 2 * (1 / 2 - v) / Real.sqrt 3 = 2 / Real.sqrt 3 * (1 / 2) - 2 / Real.sqrt 3 * v := by ring
  rw [e]
  linarith

/-- 「与 $e_0=\arccos t-\pi/3\ge(1/2-t)/\sqrt{1-t^2}$」（$0\le t\le 1/2$）。 -/
theorem arccos_sub_pi_div_three_ge {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    (1 / 2 - t) / Real.sqrt (1 - t ^ 2) ≤ Real.arccos t - π / 3 := by
  have hasin : Real.arcsin (1 / 2) = π / 6 := by
    rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have ht2 : 0 < 1 - t ^ 2 := by nlinarith
  have hmono : MonotoneOn (fun x : ℝ => Real.arcsin x - 1 / Real.sqrt (1 - t ^ 2) * x) (Set.Icc t (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc t (1 / 2))
    · exact (Real.continuous_arcsin.sub (continuous_const.mul continuous_id)).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      have hx1 : x ≠ -1 := by
        intro h
        linarith [hx.1]
      have hx2 : x ≠ 1 := by
        intro h
        linarith [hx.2]
      have hd : HasDerivAt (fun y : ℝ => Real.arcsin y - 1 / Real.sqrt (1 - t ^ 2) * y)
          (1 / Real.sqrt (1 - x ^ 2) - 1 / Real.sqrt (1 - t ^ 2) * 1) x :=
        (Real.hasDerivAt_arcsin hx1 hx2).sub ((hasDerivAt_id' x).const_mul (1 / Real.sqrt (1 - t ^ 2)))
      exact hd.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx1 : x ≠ -1 := by
        intro h
        linarith [hx.1]
      have hx2 : x ≠ 1 := by
        intro h
        linarith [hx.2]
      have hd : HasDerivAt (fun y : ℝ => Real.arcsin y - 1 / Real.sqrt (1 - t ^ 2) * y)
          (1 / Real.sqrt (1 - x ^ 2) - 1 / Real.sqrt (1 - t ^ 2) * 1) x :=
        (Real.hasDerivAt_arcsin hx1 hx2).sub ((hasDerivAt_id' x).const_mul (1 / Real.sqrt (1 - t ^ 2)))
      rw [hd.deriv]
      have hxpos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.2 (by nlinarith [hx.1, hx.2])
      have hsle : Real.sqrt (1 - x ^ 2) ≤ Real.sqrt (1 - t ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [hx.1, hx.2])
      have hinv : 1 / Real.sqrt (1 - t ^ 2) ≤ 1 / Real.sqrt (1 - x ^ 2) :=
        one_div_le_one_div_of_le hxpos hsle
      linarith
  have key := hmono ⟨le_rfl, h1⟩ ⟨h1, le_rfl⟩ h1
  dsimp only at key
  rw [hasin] at key
  rw [Real.arccos_eq_pi_div_two_sub_arcsin]
  have e : (1 / 2 - t) / Real.sqrt (1 - t ^ 2) = 1 / Real.sqrt (1 - t ^ 2) * (1 / 2 - t) := by ring
  rw [e]
  linarith

/-- 「则 $\frac{A-7O/8}{4\pi}=\frac{5}{24}(1-c)+\frac{7}{8\pi}(ce_0-d)$」。 -/
theorem cap_ratio_eq :
    (capArea - 7 * lensArea / 8) / (4 * π) =
      5 / 24 * (1 - capC) +
        7 / (8 * π) * (capC * (Real.arccos capT - π / 3) - (π / 6 - Real.arcsin capV0)) := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  unfold capArea lensArea
  field_simp
  ring

/-- 「代入得 $\frac{A-7O/8}{4\pi}>\ldots=\frac{10203143}{1100000000}>\frac{1}{108}$」。 -/
theorem cap_ratio_gt :
    5 / 24 * (286 / 10 ^ 4 : ℝ) + 7 / 8 * (7 / 22) * (9713 / 10 ^ 4 * (121 / 10 ^ 4) * (8 / 7) - 7 / 6 * (13 / 10 ^ 4)) =
        10203143 / 1100000000 ∧
      (10203143 / 1100000000 : ℝ) > 1 / 108 ∧
      10203143 / 1100000000 < (capArea - 7 * lensArea / 8) / (4 * π) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hpi_lt : π < 22 / 7 := by
    have h := Real.pi_lt_d4
    norm_num at h
    linarith
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := cap_numeric
  have hc_lo : 9713 / 10 ^ 4 < capC := by linarith
  have hc_hi : capC < 9714 / 10 ^ 4 := by linarith
  have hv_lo : 4987 / 10 ^ 4 < capV0 := by linarith
  have ht_lo : 4878 / 10 ^ 4 < capT := by linarith
  have ht_hi : capT < 4879 / 10 ^ 4 := by linarith
  have hC0 : 0 ≤ capC := by linarith
  have hv_pos : 0 < capV0 := by linarith
  have hT0 : 0 ≤ capT := by linarith
  have hv_half : capV0 ≤ 1 / 2 := by
    have hb := sqrt_three_bounds_packing.2
    have hs3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    have hlt : capV0 ^ 2 < (1 / 2) ^ 2 := by
      rw [cap_exact.2.1, div_lt_iff₀ (by positivity)]
      norm_num
      linarith
    exact (lt_of_sq_lt_sq_right hv_pos.le (by norm_num) hlt).le
  have hT1 : capT ^ 2 < 1 := by
    have := sq_lt_sq' (show -(4879 / 10 ^ 4 : ℝ) < capT by linarith) ht_hi
    norm_num at this
    linarith
  have hs_pos : 0 < Real.sqrt (1 - capT ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hinv : 8 / 7 < 1 / Real.sqrt (1 - capT ^ 2) := by
    rw [lt_div_iff₀ hs_pos]
    linarith
  have he0 := arccos_sub_pi_div_three_ge hT0 (by linarith : capT ≤ 1 / 2)
  have hL : (121 / 10 ^ 4 : ℝ) * (8 / 7) ≤ (1 / 2 - capT) / Real.sqrt (1 - capT ^ 2) := by
    rw [div_eq_mul_one_div (1 / 2 - capT)]
    exact mul_le_mul (by linarith) hinv.le (by norm_num) (by linarith)
  have hcE : 9713 / 10 ^ 4 * ((121 / 10 ^ 4) * (8 / 7)) ≤ capC * (Real.arccos capT - π / 3) :=
    mul_le_mul hc_lo.le (le_trans hL he0) (by norm_num) hC0
  have hd : π / 6 - Real.arcsin capV0 ≤ 7 / 6 * (13 / 10 ^ 4) := by
    have h := pi_div_six_sub_arcsin_le hv_pos.le hv_half
    have e1 : 2 * (1 / 2 - capV0) / Real.sqrt 3 = (2 / Real.sqrt 3) * (1 / 2 - capV0) := by ring
    have e2 : (2 / Real.sqrt 3) * (1 / 2 - capV0) ≤ 7 / 6 * (1 / 2 - capV0) :=
      mul_le_mul_of_nonneg_right h7.le (by linarith)
    have e3 : 7 / 6 * (1 / 2 - capV0) ≤ 7 / 6 * (13 / 10 ^ 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    linarith
  have hstuff : 9713 / 10 ^ 4 * ((121 / 10 ^ 4) * (8 / 7)) - 7 / 6 * (13 / 10 ^ 4) ≤
      capC * (Real.arccos capT - π / 3) - (π / 6 - Real.arcsin capV0) := by
    linarith
  have hY0 : (0 : ℝ) < 9713 / 10 ^ 4 * ((121 / 10 ^ 4) * (8 / 7)) - 7 / 6 * (13 / 10 ^ 4) := by
    norm_num
  have hk : (49 / 176 : ℝ) < 7 / (8 * π) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hk0 : (0 : ℝ) ≤ 7 / (8 * π) := by positivity
  have hmain : (49 / 176 : ℝ) * (9713 / 10 ^ 4 * ((121 / 10 ^ 4) * (8 / 7)) - 7 / 6 * (13 / 10 ^ 4)) ≤
      7 / (8 * π) * (capC * (Real.arccos capT - π / 3) - (π / 6 - Real.arcsin capV0)) :=
    le_trans (mul_le_mul_of_nonneg_right hk.le hY0.le) (mul_le_mul_of_nonneg_left hstuff hk0)
  have hc1 : (5 / 24 : ℝ) * (286 / 10 ^ 4) < 5 / 24 * (1 - capC) := by
    linarith
  rw [cap_ratio_eq]
  have hid : (5 / 24 : ℝ) * (286 / 10 ^ 4) + 49 / 176 * (9713 / 10 ^ 4 * ((121 / 10 ^ 4) * (8 / 7)) - 7 / 6 * (13 / 10 ^ 4)) = 10203143 / 1100000000 := by
    norm_num
  linarith

/-- 「球冠并面积不超过 $4\pi$，故 $k_v(A-7O/8)\le 4\pi$……从而对所有有限网点一致有 $k_v\le 107$」。前提 $k(A-7O/8)\le4\pi$ 所依赖的几何（球冠互不相交、并面积、$O$ 的 Gauss–Bonnet 计算，
原稿第 734 至 744 行）是作者自己的论证，本定理只证由前提推出 $k\le 107$ 的数值部分。 -/
theorem kv_le {k : ℕ} (h : (k : ℝ) * (capArea - 7 * lensArea / 8) ≤ 4 * π) : k ≤ 107 := by
  have hX : 4 * π / 108 < capArea - 7 * lensArea / 8 := by
    have hpos : 0 < 4 * π := by positivity
    have := cap_ratio_gt.2.2
    rw [lt_div_iff₀ hpos] at this
    have key : (10203143 / 1100000000 : ℝ) * (4 * π) > 4 * π / 108 := by
      have h108 : (1 / 108 : ℝ) < 10203143 / 1100000000 := by norm_num
      nlinarith
    linarith
  by_contra hk
  rw [not_le] at hk
  have hk108 : (108 : ℝ) ≤ k := by exact_mod_cast (show 108 ≤ k by omega)
  have hXpos : 0 < capArea - 7 * lensArea / 8 := by
    have : 0 < 4 * π / 108 := by positivity
    linarith
  have hmul := mul_le_mul_of_nonneg_right hk108 hXpos.le
  linarith

/-! ### 第五步（第 760 至 789 行） -/

/-- 「得 $4(M-2b)+3(2b)=2\sum_vk_v-4m+2b$，即 $M=\frac12\sum_vk_v-m+b$」。前提是四面体计数的结果（原稿第 760 至 774 行，作者自己的组合论证），
本定理只做代数消元。 -/
theorem tetra_count {M b m K : ℝ} (h : 4 * (M - 2 * b) + 3 * (2 * b) = 2 * K - 4 * m + 2 * b) :
    M = 1 / 2 * K - m + b := by
  linarith

/-- 「故真顶点数至多为 $M-2b-(m-b)=\sum_v(k_v/2-2)$」（$m$ 个有限顶点、$K=\sum_vk_v$）。 -/
theorem true_vertices_eq {n : ℕ} (k : Fin n → ℝ) {M b : ℝ} (hM : M = 1 / 2 * ∑ v, k v - n + b) :
    M - 2 * b - (n - b) = ∑ v, (k v / 2 - 2) := by
  rw [hM, Finset.sum_sub_distrib, ← Finset.sum_div]
  simp
  ring

/-- 「因 $k_v/2-2\le 103/2$」。 -/
theorem kv_half_sub_le {k : ℕ} (hk : k ≤ 107) : (k : ℝ) / 2 - 2 ≤ 103 / 2 := by
  have : (k : ℝ) ≤ 107 := by exact_mod_cast hk
  linarith

/-- 辅助函数 $F(y)=\frac{y+y^3}{1-y^2}-\frac12\log\frac{1+y}{1-y}-\frac53y^3$ 在 $(-1,1)$ 上的导数。 -/
private theorem artanh_cubic_deriv (x : ℝ) (hx1 : -1 < x) (hx2 : x < 1) :
    HasDerivAt (fun y : ℝ => (y + y ^ 3) / (1 - y ^ 2) - 1 / 2 * Real.log ((1 + y) / (1 - y)) - 5 / 3 * y ^ 3)
      (x ^ 4 * (9 - 5 * x ^ 2) / (1 - x ^ 2) ^ 2) x := by
  have hxa : 0 < 1 - x := by linarith
  have hxb : 0 < 1 + x := by linarith
  have hxc : 0 < 1 - x ^ 2 := by nlinarith
  have hne1 : (1 - x ^ 2) ≠ 0 := hxc.ne'
  have hne2 : (1 - x) ≠ 0 := hxa.ne'
  have hne3 : (1 + x) / (1 - x) ≠ 0 := (div_pos hxb hxa).ne'
  have hnum : HasDerivAt (fun y : ℝ => y + y ^ 3) (1 + 3 * x ^ 2) x := by
    have := (hasDerivAt_id' x).add (hasDerivAt_pow 3 x)
    convert this using 1
  have hden : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * x)) x := by
    have := (hasDerivAt_pow 2 x).const_sub 1
    convert this using 1
    norm_num
  have hA := hnum.div hden hne1
  have hlog : HasDerivAt (fun y : ℝ => Real.log ((1 + y) / (1 - y)))
      ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2 / ((1 + x) / (1 - x))) x := by
    have hq := ((hasDerivAt_id' x).const_add 1).div ((hasDerivAt_id' x).const_sub 1) hne2
    exact hq.log hne3
  have hB := hlog.const_mul (1 / 2)
  have hC := (hasDerivAt_pow 3 x).const_mul (5 / 3)
  have hF := (hA.sub hB).sub hC
  convert hF using 1
  norm_num
  field_simp
  ring

/-- $\operatorname{artanh}z\le z(1+z^2)/(1-z^2)-\frac53z^3$（$0\le z<1$），由辅助函数在 $[0,1)$ 上单调递增得到。 -/
private theorem artanh_cubic_bound {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 1) :
    5 / 3 * z ^ 3 ≤ z * (1 + z ^ 2) / (1 - z ^ 2) - Real.artanh z := by
  have hmono : MonotoneOn
      (fun y : ℝ => (y + y ^ 3) / (1 - y ^ 2) - 1 / 2 * Real.log ((1 + y) / (1 - y)) - 5 / 3 * y ^ 3)
      (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · intro x hx
      exact (artanh_cubic_deriv x (by linarith [hx.1]) hx.2).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      exact (artanh_cubic_deriv x (by linarith [hx.1]) hx.2).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      rw [(artanh_cubic_deriv x (by linarith [hx.1]) hx.2).deriv]
      apply div_nonneg
      · apply mul_nonneg (pow_nonneg (by linarith [hx.1]) 4)
        have hx2 : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
        linarith
      · positivity
  have hF0 := hmono (a := 0) ⟨le_rfl, by norm_num⟩ (b := z) ⟨h0, h1⟩ h0
  have hart : Real.artanh z = 1 / 2 * Real.log ((1 + z) / (1 - z)) :=
    Real.artanh_eq_half_log ⟨by linarith, h1.le⟩
  have e : z * (1 + z ^ 2) = z + z ^ 3 := by ring
  rw [hart, e]
  norm_num at hF0
  linarith

/-- 「整球体积 $B(L)=\pi(\sinh(2L)-2L)$ 相对 $E$ 尚有余量 $B(L)-E=2\pi\left(z\frac{1+z^2}{1-z^2}-\operatorname{artanh}z\right)
\ge\frac{10\pi}{3}z^3>\frac{1}{300}$（利用 $z>1/14$、$\pi>3$）。$B(L)=\pi(\sinh 2L-2L)$ 是整球体积的几何计算（原稿第 776 行，作者自己的论证）；
本定理只证它与 $E$ 之差的恒等式与数值界。 -/
theorem ball_surplus :
    π * (Real.sinh (2 * lenL) - 2 * lenL) - coreE =
        2 * π * (zN * (1 + zN ^ 2) / (1 - zN ^ 2) - Real.artanh zN) ∧
      10 * π / 3 * zN ^ 3 ≤ 2 * π * (zN * (1 + zN ^ 2) / (1 - zN ^ 2) - Real.artanh zN) ∧
      (1 / 14 : ℝ) < zN ∧ (1 / 300 : ℝ) < 10 * π / 3 * zN ^ 3 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨hb1, hb2⟩ := sqrt_three_bounds_packing
  have hz : zN = 7 - 4 * Real.sqrt 3 := zN_eq
  have hzgt : (1 / 14 : ℝ) < zN := by
    rw [hz]
    linarith
  have hz0 : 0 ≤ zN := by linarith
  have hz1 : zN < 1 := by
    rw [hz]
    linarith
  have hartanh : Real.artanh zN = lenL / 2 := by
    unfold zN
    exact Real.artanh_tanh _
  have hsinh : Real.sinh (2 * lenL) = 7 / 24 := by
    rw [show 2 * lenL = sepS by unfold lenL sepS; ring]
    exact sinh_sepS_eq
  have hden : 1 - zN ^ 2 ≠ 0 := by
    have e : 1 - zN ^ 2 = 56 * Real.sqrt 3 - 96 := by
      rw [hz]
      linear_combination (-16) * hs3
    have : 0 < 56 * Real.sqrt 3 - 96 := by linarith
    rw [e]
    exact this.ne'
  have key : 2 * zN * (1 + zN ^ 2) / (1 - zN ^ 2) = 7 / 24 - 49 * zN / 24 := by
    rw [div_eq_iff hden, hz]
    linear_combination ((16 * Real.sqrt 3 - 56) / 6) * hs3
  have hpart1 : π * (Real.sinh (2 * lenL) - 2 * lenL) - coreE =
      2 * π * (zN * (1 + zN ^ 2) / (1 - zN ^ 2) - Real.artanh zN) := by
    rw [hsinh, hartanh]
    unfold coreE
    linear_combination (-π) * key
  have hcub := artanh_cubic_bound hz0 hz1
  have hpart2 : 10 * π / 3 * zN ^ 3 ≤ 2 * π * (zN * (1 + zN ^ 2) / (1 - zN ^ 2) - Real.artanh zN) := by
    have hp0 : (0 : ℝ) ≤ 2 * π := by positivity
    have := mul_le_mul_of_nonneg_left hcub hp0
    linarith
  have h3 : (1 / 14 : ℝ) ^ 3 ≤ zN ^ 3 := pow_le_pow_left₀ (by norm_num) hzgt.le 3
  have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
  have hpart4 : (1 / 300 : ℝ) < 10 * π / 3 * zN ^ 3 := by
    have h10 : (10 : ℝ) ≤ 10 * π / 3 := by linarith
    have hz3 : (1 / 2744 : ℝ) ≤ zN ^ 3 := by
      have : (1 / 14 : ℝ) ^ 3 = 1 / 2744 := by norm_num
      linarith
    have := mul_le_mul h10 hz3 (by norm_num) (by linarith)
    linarith
  exact ⟨hpart1, hpart2, hzgt, hpart4⟩

/-- 「顶层球顶至多 $e^L<z_+$，非顶层网点高度至多 $z_-$，其 $L$-球亦不及 $z_+$」：$e^L<z_+$、$z_-e^L<z_+$。 -/
theorem heights_lt : Real.exp lenL < zPlus ∧ zMinus * Real.exp lenL < zPlus := by
  have he2 : Real.exp lenL ^ 2 = 4 / 3 := by
    rw [← exp_sepS_eq, ← Real.exp_nat_mul]
    congr 1
    unfold sepS lenL
    push_cast
    ring
  have hepos : 0 < Real.exp lenL := Real.exp_pos _
  unfold zPlus zMinus
  constructor
  · nlinarith
  · nlinarith

/-- 原稿第 782 行的 $Q=\sqrt3W^2/(4z_+^2)$ 的数值界：$1$ 或 $2$ 个尖点时（$W=3a$）$Q>11/50$；
至少 $3$ 个尖点时（$W=16a/5$）$Q>13/50$。本定理只证这两个数值界；「深尖点体积至少为 $Q$」是几何主张，留到阶段 4。 -/
theorem deep_cusp_volume :
    (11 / 50 : ℝ) < Real.sqrt 3 * (3 * latA) ^ 2 / (4 * zPlus ^ 2) ∧
      (13 / 50 : ℝ) < Real.sqrt 3 * (16 * latA / 5) ^ 2 / (4 * zPlus ^ 2) := by
  have hb := sqrt_three_bounds_packing.1
  have e1 : Real.sqrt 3 * (3 * latA) ^ 2 / (4 * zPlus ^ 2) = Real.sqrt 3 * (1323 / 10000) := by
    unfold zPlus
    rw [show (3 * latA) ^ 2 = 9 * latA ^ 2 by ring, latA_sq_eq]
    ring
  have e2 : Real.sqrt 3 * (16 * latA / 5) ^ 2 / (4 * zPlus ^ 2) = Real.sqrt 3 * (28224 / 187500) := by
    unfold zPlus
    rw [show (16 * latA / 5) ^ 2 = 256 / 25 * latA ^ 2 by ring, latA_sq_eq]
    ring
  rw [e1, e2]
  constructor <;> linarith

/-- 「每个尖点至少有 $6$ 个顶层点，计入各点 $>1/300$ 的余量，两种情形下每尖点未用于支付四面体的闲置体积分别大于
$6/25$ 与 $7/25$」。「每尖点至少有 6 个顶层点」与「$Q$ 的下界」是几何主张（原稿第 706、782 行），不在本定理内；
本定理只证由 $Q$ 与 $x$ 的数值界推出闲置体积的界。 -/
theorem idle_volume {Q x : ℝ} (hx : 1 / 300 < x) :
    (11 / 50 < Q → 6 / 25 < Q + 6 * x) ∧ (13 / 50 < Q → 7 / 25 < Q + 6 * x) := by
  constructor <;> intro hQ <;> linarith

/-- 「结算钻孔总代价（每次 $<7/25$）」三种情形：未钻孔剩余 $>6/25>1/5$；钻孔 1 次净剩余 $>2(6/25)-7/25=1/5$；
钻孔 $j\ge2$ 次净剩余 $>(j+1)(7/25)-j(7/25)=7/25>1/5$。体积结算的几何来源（各核心与深尖点互不相交、体积之和，
原稿第 789 行）是作者自己的论证，不在本定理内；本定理只证三种情形下的数值不等式。 -/
theorem settlement {j : ℕ} {idle cost : ℝ} :
    (j = 0 → 6 / 25 < idle → 1 / 5 < idle) ∧
    (j = 1 → 2 * (6 / 25) < idle → cost < 7 / 25 → 1 / 5 < idle - cost) ∧
    (2 ≤ j → (j + 1) * (7 / 25) < idle → cost < j * (7 / 25) → 1 / 5 < idle - cost) := by
  refine ⟨fun _ h1 => by linarith, fun _ h1 h2 => by linarith, fun _ h1 h2 => by linarith⟩

/-- 见证：`norm_sub_le_of_decomp` 的前提可满足（$e=f$ 为同一单位向量、$\vartheta=0$、$b=c=p_0=1/2$）。 -/
theorem norm_sub_le_of_decomp_witness :
    ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 ∧ ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 ∧
      (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ π ∧
      inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
        Real.cos 0 ∧
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 / 2 ∧
      (1 / 2 : ℝ) * Real.cos 0 - Real.sqrt ((1 / 2) ^ 2 - (1 / 2) ^ 2) * Real.sin 0 ≤ 1 / 2 := by
  have hn : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by
    simp
  refine ⟨hn, hn, le_rfl, Real.pi_pos.le, ?_, by norm_num, le_rfl, le_rfl, ?_⟩
  · rw [real_inner_self_eq_norm_sq, hn, Real.cos_zero]
    norm_num
  · norm_num

end LinearVolumeBound
