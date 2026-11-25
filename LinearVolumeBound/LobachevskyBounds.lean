module

public import LinearVolumeBound.LobachevskyFourier
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SumIntegralComparisons

/-!
# Λ 在三个点上的有理界（照原稿第 4、4' 节的论证）

原稿第 4 节第 274 至 278 行给出
$$\frac12 < A < \frac{51}{100},\qquad 0 < C < \frac{23}{50},\qquad 0 < \Lambda(3\pi/8) < \frac{263}{1000},$$
其中 $A = \Lambda(\pi/6)$、$B = \Lambda(\pi/3)$、$C = \Lambda(\pi/4)$（第 272 行）。第 4' 节第 346 行另给下界
$C > 4/9$、$\Lambda(3\pi/8) > 3/16$。

本文件照原稿的论证逐步写成陈述，每条注释标原稿原文：

- **$B$ 与 $A$**（第 278 行）：「由 Fourier 级数 $B = (\sqrt3/4)\sum_{j\ge0}[(3j+1)^{-2} - (3j+2)^{-2}]$：
  前两项给出下界；取前三项后，余项逐项小于 $2/(3j+1)^3$，以首项加积分控制得余项小于
  $2/10^3 + 1/(3\cdot10^2)$，配合 $173/100 < \sqrt3 < 26/15$ 即得 $1/3 < B < 17/50$，从而有上述 $A$ 的界。」
- **$C$ 的上界**（第 278 行）：「对交错级数 $2C = 1 - 1/3^2 + 1/5^2 - \cdots$ 截断至正项 $1/13^2$ 即得 $C < 23/50$。」
- **$\Lambda(3\pi/8)$ 的上界**（第 278 行）：「令 $v = \pi/8$，由 $\log\cos t \le -t^2/2$ 得
  $\Lambda(3\pi/8) = \int_0^v \log(2\cos t)\,dt \le v\log2 - v^3/6$，代入 $157/50 < \pi < 22/7$ 与 $\log2 < 347/500$ 即可。」
- **$C$ 的下界**（第 346 行）：「由交错级数前两项得 $C > 4/9$」。
- **$\Lambda(3\pi/8)$ 的下界**（第 346 行）：「由 $\cos(\pi/8) > \sqrt3/2$ 与 $\log\sqrt3 > 1/2$ 得
  $\Lambda(3\pi/8) \ge (\pi/8)\log(2\cos(\pi/8)) > 3/16$」。

这六个界同时是 Λ 的绝对数值锚点，把 Λ 在三个点上的值钉到约 1% 以内；定义写对的依据有三条：被积函数与原稿逐字一致；唯一性定理；Λ 的 Fourier 展开（`hasSum_lobachevsky`）。
见 `.agents/notes/implemented/形式化/Fourier展开关闭缩放窗口.md`。

另一套不走 Fourier 级数的证法在 `LinearVolumeBound/Alt/LobachevskyBoundsElementary.lean`，只作交叉验证。
-/

@[expose] public section

namespace LinearVolumeBound

open Real

/-! ### 原稿用到的有理界 -/

/-- $173/100 < \sqrt3 < 26/15$（原稿第 278 行）。 -/
theorem sqrt_three_bounds : 173 / 100 < Real.sqrt 3 ∧ Real.sqrt 3 < 26 / 15 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  constructor <;> nlinarith

/-- $157/50 < \pi < 22/7$（原稿第 278 行）。 -/
theorem pi_bounds_manuscript : 157 / 50 < π ∧ π < 22 / 7 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d4
  norm_num at h1 h2
  constructor <;> linarith

/-- $\log 2 < 347/500$（原稿第 278 行）。 -/
theorem log_two_lt_manuscript : Real.log 2 < 347 / 500 := by
  have h := Real.log_two_lt_d9
  norm_num at h ⊢
  linarith

/-! ### $B = \Lambda(\pi/3)$ 与 $A = \Lambda(\pi/6)$（原稿第 278 行） -/

/-- $B$ 的级数第 $j$ 项（不含因子 $\sqrt3/4$）：$(3j+1)^{-2} - (3j+2)^{-2}$。 -/
noncomputable def bTerm (j : ℕ) : ℝ :=
  1 / (3 * (j : ℝ) + 1) ^ 2 - 1 / (3 * (j : ℝ) + 2) ^ 2

/-- 本模块内部：$1/a^2 - 1/(a+1)^2 < 2/a^3$（$a > 0$）。 -/
private lemma inv_sq_sub_lt_aux (a : ℝ) (ha : 0 < a) :
    1 / a ^ 2 - 1 / (a + 1) ^ 2 < 2 / a ^ 3 := by
  have key : 1 / a ^ 2 - 1 / (a + 1) ^ 2 = (2 * a + 1) / (a ^ 2 * (a + 1) ^ 2) := by
    field_simp
    ring
  rw [key, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (pow_pos ha 2) (show (0 : ℝ) < 3 * a + 2 by linarith)]

/-- 本模块内部：级数各项为正，供 `bTerm_pos` 与求和用。 -/
private lemma bTerm_pos_aux (j : ℕ) : 0 < bTerm j := by
  unfold bTerm
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  apply sub_pos.2
  apply one_div_lt_one_div_of_lt (by positivity)
  nlinarith

/-- 本模块内部：余项逐项界，供 `bTerm_lt` 与求和用。 -/
private lemma bTerm_lt_aux (j : ℕ) : bTerm j < 2 / (3 * (j : ℝ) + 1) ^ 3 := by
  have h := inv_sq_sub_lt_aux (3 * (j : ℝ) + 1) (by positivity)
  rw [show 3 * (j : ℝ) + 1 + 1 = 3 * (j : ℝ) + 2 by ring] at h
  unfold bTerm
  exact h

/-- 本模块内部：级数 $\sum_j \mathrm{bTerm}_j$ 可和（由 $0 < \mathrm{bTerm}_j \le 2/(j+1)^3$）。 -/
private lemma summable_bTerm_aux : Summable bTerm := by
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 3) := by
    have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 3) := Real.summable_one_div_nat_pow.2 (by norm_num)
    simpa using (summable_nat_add_iff 1).2 h
  refine Summable.of_nonneg_of_le (fun j => (bTerm_pos_aux j).le) (fun j => ?_) (hs.mul_left 2)
  calc bTerm j ≤ 2 / (3 * (j : ℝ) + 1) ^ 3 := (bTerm_lt_aux j).le
    _ ≤ 2 * (1 / ((j : ℝ) + 1) ^ 3) := by
        rw [mul_one_div]
        gcongr
        linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

/-- 本模块内部：若 $f(3k+2) = 0$，则前 $3j$ 项之和等于前 $j$ 个块 $f(3k)+f(3k+1)$ 之和。 -/
private lemma sum_range_three_mul_aux (f : ℕ → ℝ) (h2 : ∀ j, f (3 * j + 2) = 0) (j : ℕ) :
    ∑ i ∈ Finset.range (3 * j), f i = ∑ k ∈ Finset.range j, (f (3 * k) + f (3 * k + 1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h3 : 3 * (j + 1) = 3 * j + 1 + 1 + 1 := by ring
    have h2' : f (3 * j + 1 + 1) = 0 := h2 j
    rw [h3, Finset.sum_range_succ f (3 * j + 1 + 1), Finset.sum_range_succ f (3 * j + 1),
      Finset.sum_range_succ f (3 * j), ih, h2',
      Finset.sum_range_succ (fun k => f (3 * k) + f (3 * k + 1)) j]
    ring

/-- 本模块内部：若 $f$ 的部分和按三项一块分组后收敛到 $L$，且块和序列可和，则块和序列的和为 $L$。 -/
private lemma hasSum_of_three_blocks_aux (f H : ℕ → ℝ) (L : ℝ) (hL : HasSum f L)
    (h2 : ∀ j, f (3 * j + 2) = 0) (hblock : ∀ j, f (3 * j) + f (3 * j + 1) = H j)
    (hH : Summable H) : HasSum H L := by
  have hT : Filter.Tendsto (fun j : ℕ => ∑ i ∈ Finset.range (3 * j), f i) Filter.atTop (nhds L) :=
    hL.tendsto_sum_nat.comp
      (Filter.tendsto_atTop_atTop.2 fun b => ⟨b, fun a ha => by omega⟩ :
        Filter.Tendsto (fun j : ℕ => 3 * j) Filter.atTop Filter.atTop)
  have hEq : (fun j : ℕ => ∑ i ∈ Finset.range (3 * j), f i) = fun j => ∑ k ∈ Finset.range j, H k := by
    funext j
    rw [sum_range_three_mul_aux f h2 j]
    exact Finset.sum_congr rfl fun k _ => hblock k
  rw [hEq] at hT
  exact (hH.hasSum_iff_tendsto_nat).2 hT

/-- 「由 Fourier 级数 $B = (\sqrt3/4)\sum_{j\ge0}[(3j+1)^{-2} - (3j+2)^{-2}]$」。
由 `hasSum_lobachevsky` 在 $t = \pi/3$ 处按 $n \bmod 3$ 分组得到。 -/
theorem hasSum_lobachevsky_pi_div_three :
    HasSum (fun j : ℕ => Real.sqrt 3 / 4 * bTerm j) (lobachevsky (π / 3)) := by
  have hA : ∀ k : ℕ, Real.sin (2 * (((3 * k : ℕ) : ℝ) + 1) * (π / 3)) = Real.sqrt 3 / 2 := by
    intro k
    have e : 2 * (((3 * k : ℕ) : ℝ) + 1) * (π / 3) = 2 * π / 3 + (k : ℝ) * (2 * π) := by
      push_cast
      ring
    rw [e, Real.sin_add_nat_mul_two_pi, show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hB : ∀ k : ℕ,
      Real.sin (2 * (((3 * k + 1 : ℕ) : ℝ) + 1) * (π / 3)) = -(Real.sqrt 3 / 2) := by
    intro k
    have e : 2 * (((3 * k + 1 : ℕ) : ℝ) + 1) * (π / 3) = (π / 3 + π) + (k : ℝ) * (2 * π) := by
      push_cast
      ring
    rw [e, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_three]
  have hC : ∀ k : ℕ, Real.sin (2 * (((3 * k + 2 : ℕ) : ℝ) + 1) * (π / 3)) = 0 := by
    intro k
    have e : 2 * (((3 * k + 2 : ℕ) : ℝ) + 1) * (π / 3) = ((2 * k + 2 : ℕ) : ℝ) * π := by
      push_cast
      ring
    rw [e, Real.sin_nat_mul_pi]
  have hblock : ∀ k : ℕ,
      Real.sin (2 * (((3 * k : ℕ) : ℝ) + 1) * (π / 3)) / (2 * (((3 * k : ℕ) : ℝ) + 1) ^ 2) +
        Real.sin (2 * (((3 * k + 1 : ℕ) : ℝ) + 1) * (π / 3)) /
          (2 * (((3 * k + 1 : ℕ) : ℝ) + 1) ^ 2) = Real.sqrt 3 / 4 * bTerm k := by
    intro k
    rw [hA k, hB k]
    unfold bTerm
    push_cast
    have h1 : (3 * (k : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (3 * (k : ℝ) + 1 + 1) ≠ 0 := by positivity
    have h3 : (3 * (k : ℝ) + 2) ≠ 0 := by positivity
    field_simp
    ring
  have hz : ∀ j : ℕ,
      (fun n : ℕ => Real.sin (2 * ((n : ℝ) + 1) * (π / 3)) / (2 * ((n : ℝ) + 1) ^ 2)) (3 * j + 2)
        = 0 := by
    intro j
    show Real.sin (2 * (((3 * j + 2 : ℕ) : ℝ) + 1) * (π / 3)) /
        (2 * (((3 * j + 2 : ℕ) : ℝ) + 1) ^ 2) = 0
    rw [hC j, zero_div]
  exact hasSum_of_three_blocks_aux
    (fun n : ℕ => Real.sin (2 * ((n : ℝ) + 1) * (π / 3)) / (2 * ((n : ℝ) + 1) ^ 2))
    (fun j : ℕ => Real.sqrt 3 / 4 * bTerm j) (lobachevsky (π / 3))
    (hasSum_lobachevsky (π / 3)) hz hblock (summable_bTerm_aux.mul_left (Real.sqrt 3 / 4))

/-- 级数各项为正（「前两项给出下界」与「余项」估计都要用）。 -/
theorem bTerm_pos (j : ℕ) : 0 < bTerm j := by
  exact bTerm_pos_aux j

/-- 「前两项给出下界」：$B \ge (\sqrt3/4)(\text{第 0 项} + \text{第 1 项})$。 -/
theorem sqrt_three_div_four_mul_two_terms_le :
    Real.sqrt 3 / 4 * (bTerm 0 + bTerm 1) ≤ lobachevsky (π / 3) := by
  have h := sum_le_hasSum (Finset.range 2)
    (fun i _ => mul_nonneg (by positivity) (bTerm_pos_aux i).le) hasSum_lobachevsky_pi_div_three
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  linarith [mul_add (Real.sqrt 3 / 4) (bTerm 0) (bTerm 1)]

/-- 「余项逐项小于 $2/(3j+1)^3$」。 -/
theorem bTerm_lt (j : ℕ) : bTerm j < 2 / (3 * (j : ℝ) + 1) ^ 3 := by
  exact bTerm_lt_aux j

/-- 本模块内部：$f(x) = 2/(3x+1)^3$ 在 $[3, 3+N]$ 上不增（$x \ge 3$ 时 $3x+1 > 0$，分母随 $x$ 增大）。 -/
private lemma tail_fun_antitone_aux (N : ℕ) :
    AntitoneOn (fun x : ℝ => 2 / (3 * x + 1) ^ 3) (Set.Icc 3 (3 + (N : ℝ))) := by
  intro x hx y _ hxy
  have hx0 : 0 < 3 * x + 1 := by linarith [hx.1]
  have hxy' : 3 * x + 1 ≤ 3 * y + 1 := by linarith
  exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hx0 3) (pow_le_pow_left₀ hx0.le hxy' 3)

/-- 本模块内部：$\int_3^{3+N} 2/(3x+1)^3\,dx = 1/(3\cdot10^2) - 1/(3(3(3+N)+1)^2)$。
原函数取 $-\frac13((3x+1)^2)^{-1}$，由微积分基本定理得到。 -/
private lemma integral_tail_fun_aux (N : ℕ) :
    ∫ x in (3 : ℝ)..(3 + (N : ℝ)), 2 / (3 * x + 1) ^ 3 =
      1 / (3 * 10 ^ 2) - 1 / (3 * (3 * (3 + (N : ℝ)) + 1) ^ 2) := by
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hle : (3 : ℝ) ≤ 3 + (N : ℝ) := by linarith
  have hq : 3 * (3 + (N : ℝ)) + 1 ≠ 0 := by positivity
  have hderiv : ∀ x ∈ Set.uIcc (3 : ℝ) (3 + (N : ℝ)),
      HasDerivAt (fun y : ℝ => -(1 / 3) * ((3 * y + 1) ^ 2)⁻¹) (2 / (3 * x + 1) ^ 3) x := by
    intro x hx
    rw [Set.uIcc_of_le hle] at hx
    have hx0 : 0 < 3 * x + 1 := by linarith [hx.1]
    have hne : 3 * x + 1 ≠ 0 := hx0.ne'
    have h1 : HasDerivAt (fun y : ℝ => 3 * y + 1) 3 x := by
      simpa using ((hasDerivAt_id x).const_mul 3).add_const 1
    have h2 := ((h1.pow 2).inv (pow_pos hx0 2).ne').const_mul (-(1 / 3))
    convert h2 using 1
    norm_num
    field_simp
  have hint : IntervalIntegrable (fun x : ℝ => 2 / (3 * x + 1) ^ 3) MeasureTheory.volume
      3 (3 + (N : ℝ)) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hle]
    refine ContinuousOn.div continuousOn_const (by fun_prop) ?_
    intro x hx
    have hx0 : 0 < 3 * x + 1 := by linarith [hx.1]
    exact (pow_pos hx0 3).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  field_simp
  ring

/-- 本模块内部：前 $n$ 个余项之和不超过 $2/10^3 + 1/(3\cdot10^2)$。首项 $2/10^3$ 单列；
其余各项 $f(i+4) \le \int_{i+3}^{i+4} f$（$f$ 不增），合起来不超过 $\int_3^{3+N} f$。 -/
private lemma partial_tail_le_integral_aux (n : ℕ) :
    ∑ i ∈ Finset.range n, 2 / (3 * ((i : ℝ) + 3) + 1) ^ 3 ≤ 2 / 10 ^ 3 + 1 / (3 * 10 ^ 2) := by
  rcases n with _ | N
  · norm_num
  · have hsum : ∑ i ∈ Finset.range N, 2 / (3 * (3 + ((i + 1 : ℕ) : ℝ)) + 1) ^ 3 ≤
        ∫ x in (3 : ℝ)..(3 + (N : ℝ)), 2 / (3 * x + 1) ^ 3 :=
      (tail_fun_antitone_aux N).sum_le_integral
    rw [integral_tail_fun_aux N] at hsum
    have hre : ∑ i ∈ Finset.range N, 2 / (3 * (((i + 1 : ℕ) : ℝ) + 3) + 1) ^ 3 =
        ∑ i ∈ Finset.range N, 2 / (3 * (3 + ((i + 1 : ℕ) : ℝ)) + 1) ^ 3 :=
      Finset.sum_congr rfl (fun i _ => by ring)
    have h0 : (2 : ℝ) / (3 * (((0 : ℕ) : ℝ) + 3) + 1) ^ 3 = 2 / 10 ^ 3 := by norm_num
    have hnn : (0 : ℝ) ≤ 1 / (3 * (3 * (3 + (N : ℝ)) + 1) ^ 2) := by positivity
    rw [Finset.sum_range_succ', hre]
    linarith [h0, hsum, hnn]

/-- 「以首项加积分控制得余项小于 $2/10^3 + 1/(3\cdot10^2)$」：从第 3 项（$3j+1 = 10$）起，
$\sum_{j\ge3} 2/(3j+1)^3 \le 2/10^3 + \int_3^\infty 2/(3x+1)^3\,dx = 2/10^3 + 1/(3\cdot10^2)$。
原稿的做法是首项单列、其余用积分控制：$f(x) = 2/(3x+1)^3$ 递减，$f(j) \le \int_{j-1}^{j} f$，
合起来不超过 $\int_3^\infty f$。Lean 证明照此做（和与积分的比较，例如 Mathlib 的 `AntitoneOn.sum_le_integral`）。
陈述里带上可和性：Lean 对不可和的级数 `tsum` 取 0，只写不等式会对发散级数空成立。 -/
theorem tsum_tail_le :
    Summable (fun j : ℕ => 2 / (3 * ((j : ℝ) + 3) + 1) ^ 3) ∧
      ∑' j : ℕ, 2 / (3 * ((j : ℝ) + 3) + 1) ^ 3 ≤ 2 / 10 ^ 3 + 1 / (3 * 10 ^ 2) := by
  have hnn : ∀ j : ℕ, 0 ≤ 2 / (3 * ((j : ℝ) + 3) + 1) ^ 3 := fun j => by positivity
  exact ⟨summable_of_sum_range_le hnn partial_tail_le_integral_aux,
    Real.tsum_le_of_sum_range_le hnn partial_tail_le_integral_aux⟩

/-- 「取前三项后」：$B \le (\sqrt3/4)(\text{第 0、1、2 项} + 2/10^3 + 1/(3\cdot10^2))$。 -/
theorem lobachevsky_pi_div_three_le_three_terms :
    lobachevsky (π / 3) ≤
      Real.sqrt 3 / 4 * (bTerm 0 + bTerm 1 + bTerm 2 + (2 / 10 ^ 3 + 1 / (3 * 10 ^ 2))) := by
  have hT := (hasSum_nat_add_iff' 3).2 hasSum_lobachevsky_pi_div_three
  have hb : ∀ n : ℕ, bTerm (n + 3) ≤ 2 / (3 * ((n : ℝ) + 3) + 1) ^ 3 := fun n => by
    have h := bTerm_lt (n + 3)
    push_cast at h
    exact h.le
  have hg : HasSum (fun n : ℕ => Real.sqrt 3 / 4 * (2 / (3 * ((n : ℝ) + 3) + 1) ^ 3))
      (Real.sqrt 3 / 4 * ∑' n : ℕ, 2 / (3 * ((n : ℝ) + 3) + 1) ^ 3) :=
    tsum_tail_le.1.hasSum.mul_left _
  have hle := hasSum_le
    (fun n => mul_le_mul_of_nonneg_left (hb n) (by positivity : (0 : ℝ) ≤ Real.sqrt 3 / 4)) hT hg
  have hup := mul_le_mul_of_nonneg_left tsum_tail_le.2
    (show (0 : ℝ) ≤ Real.sqrt 3 / 4 by positivity)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hle
  linarith

/-- 本模块内部：三个有理值，供 `one_third_lt_lobachevsky_pi_div_three` 等用。 -/
private lemma bTerm_zero_val : bTerm 0 = 3 / 4 := by norm_num [bTerm]

private lemma bTerm_one_val : bTerm 1 = 9 / 400 := by norm_num [bTerm]

private lemma bTerm_two_val : bTerm 2 = 15 / 3136 := by norm_num [bTerm]

/-- 「配合 $173/100 < \sqrt3 < 26/15$ 即得 $1/3 < B$」。 -/
theorem one_third_lt_lobachevsky_pi_div_three : 1 / 3 < lobachevsky (π / 3) := by
  have h := sqrt_three_div_four_mul_two_terms_le
  rw [bTerm_zero_val, bTerm_one_val] at h
  have hs := sqrt_three_bounds.1
  linarith

/-- 「配合 $173/100 < \sqrt3 < 26/15$ 即得 $B < 17/50$」。 -/
theorem lobachevsky_pi_div_three_lt : lobachevsky (π / 3) < 17 / 50 := by
  have h := lobachevsky_pi_div_three_le_three_terms
  rw [bTerm_zero_val, bTerm_one_val, bTerm_two_val] at h
  have hs := sqrt_three_bounds.2
  norm_num at h
  linarith

/-- 「从而有上述 $A$ 的界」：$1/2 < A$（由 $B = 2A/3$，`lobachevsky_pi_div_three`）。 -/
theorem one_half_lt_lobachevsky_pi_div_six : 1 / 2 < lobachevsky (π / 6) := by
  have h := lobachevsky_pi_div_three
  have hb := one_third_lt_lobachevsky_pi_div_three
  linarith

/-- 「从而有上述 $A$ 的界」：$A < 51/100$。 -/
theorem lobachevsky_pi_div_six_lt : lobachevsky (π / 6) < 51 / 100 := by
  have h := lobachevsky_pi_div_three
  have hb := lobachevsky_pi_div_three_lt
  linarith

/-! ### $C = \Lambda(\pi/4)$（原稿第 278、346 行） -/

/-- 交错级数 $2C = 1 - 1/3^2 + 1/5^2 - \cdots$（原稿第 278 行），写成 $C = \sum_n (-1)^n/(2(2n+1)^2)$。
由 `hasSum_lobachevsky` 在 $t = \pi/4$ 处得到（$\sin(n\pi/2)$ 只在奇数 $n$ 非零）。 -/
theorem hasSum_lobachevsky_pi_div_four :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n / (2 * (2 * (n : ℝ) + 1) ^ 2)) (lobachevsky (π / 4)) := by
  have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b hab => by
    simp only at hab
    omega
  have hzero : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ => 2 * k) →
      Real.sin (2 * ((n : ℝ) + 1) * (π / 4)) / (2 * ((n : ℝ) + 1) ^ 2) = 0 := by
    intro n hn
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · exact (hn ⟨m, rfl⟩).elim
    · have e : 2 * (((2 * m + 1 : ℕ) : ℝ) + 1) * (π / 4) = ((m + 1 : ℕ) : ℝ) * π := by
        push_cast
        ring
      rw [e, Real.sin_nat_mul_pi, zero_div]
  have hterm : ∀ k : ℕ,
      Real.sin (2 * (((2 * k : ℕ) : ℝ) + 1) * (π / 4)) / (2 * (((2 * k : ℕ) : ℝ) + 1) ^ 2) =
        (-1 : ℝ) ^ k / (2 * (2 * (k : ℝ) + 1) ^ 2) := by
    intro k
    have e : 2 * (((2 * k : ℕ) : ℝ) + 1) * (π / 4) = (k : ℝ) * π + π / 2 := by
      push_cast
      ring
    rw [e, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
    push_cast
    ring
  have key := (Function.Injective.hasSum_iff (f := fun n : ℕ =>
      Real.sin (2 * ((n : ℝ) + 1) * (π / 4)) / (2 * ((n : ℝ) + 1) ^ 2))
      (a := lobachevsky (π / 4)) hinj hzero).2 (hasSum_lobachevsky (π / 4))
  have hfun : (fun k : ℕ => (-1 : ℝ) ^ k / (2 * (2 * (k : ℝ) + 1) ^ 2)) =
      (fun n : ℕ => Real.sin (2 * ((n : ℝ) + 1) * (π / 4)) / (2 * ((n : ℝ) + 1) ^ 2)) ∘
        (fun k : ℕ => 2 * k) := by
    funext k
    exact (hterm k).symm
  rw [hfun]
  exact key

/-- 本模块内部：$t \mapsto 1/(2t+1)^2$ 在 $\mathbb N$ 上不增。 -/
private lemma antitone_inv_odd_sq_aux : Antitone (fun i : ℕ => 1 / (2 * (i : ℝ) + 1) ^ 2) := by
  intro m n hmn
  have hm : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  show 1 / (2 * (n : ℝ) + 1) ^ 2 ≤ 1 / (2 * (m : ℝ) + 1) ^ 2
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

/-- 本模块内部：$\sum_k (-1)^k \cdot 1/(2k+1)^2$ 以 $2\Lambda(\pi/4)$ 为和，供交错级数界用。 -/
private lemma hasSum_alt_odd_sq_aux :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k * (1 / (2 * (k : ℝ) + 1) ^ 2))
      (2 * lobachevsky (π / 4)) := by
  have h := hasSum_lobachevsky_pi_div_four.mul_left 2
  convert h using 1
  funext k
  field_simp

/-- 本模块内部：交错级数的截断上界（截在正项 $1/13^2$，即前 7 项）。 -/
private lemma alt_upper_aux :
    2 * lobachevsky (π / 4) ≤
      1 - 1 / 3 ^ 2 + 1 / 5 ^ 2 - 1 / 7 ^ 2 + 1 / 9 ^ 2 - 1 / 11 ^ 2 + 1 / 13 ^ 2 := by
  have h := Antitone.tendsto_le_alternating_series hasSum_alt_odd_sq_aux.tendsto_sum_nat
    antitone_inv_odd_sq_aux 3
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith

/-- 本模块内部：交错级数的截断下界（截在第 4 项 $-1/7^2$ 处）。 -/
private lemma alt_lower_aux :
    1 - 1 / 3 ^ 2 + 1 / 5 ^ 2 - 1 / 7 ^ 2 ≤ 2 * lobachevsky (π / 4) := by
  have h := Antitone.alternating_series_le_tendsto hasSum_alt_odd_sq_aux.tendsto_sum_nat
    antitone_inv_odd_sq_aux 2
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith

/-- 「截断至正项 $1/13^2$」：交错级数的部分和截在正项处是上界，
$2C \le 1 - 1/3^2 + 1/5^2 - 1/7^2 + 1/9^2 - 1/11^2 + 1/13^2$。 -/
theorem two_mul_lobachevsky_pi_div_four_le :
    2 * lobachevsky (π / 4) ≤
      1 - 1 / 3 ^ 2 + 1 / 5 ^ 2 - 1 / 7 ^ 2 + 1 / 9 ^ 2 - 1 / 11 ^ 2 + 1 / 13 ^ 2 := by
  exact alt_upper_aux

/-- 「即得 $C < 23/50$」。 -/
theorem lobachevsky_pi_div_four_lt : lobachevsky (π / 4) < 23 / 50 := by
  have h := alt_upper_aux
  norm_num at h
  linarith

/-- 「由交错级数前两项」（第 346 行）：交错级数的部分和截在负项处是下界，$2C \ge 1 - 1/3^2$。 -/
theorem one_sub_one_ninth_le_two_mul_lobachevsky_pi_div_four :
    1 - 1 / 3 ^ 2 ≤ 2 * lobachevsky (π / 4) := by
  have h := Antitone.alternating_series_le_tendsto hasSum_alt_odd_sq_aux.tendsto_sum_nat
    antitone_inv_odd_sq_aux 1
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith

/-- 「得 $C > 4/9$」（第 346 行）。 -/
theorem four_ninths_lt_lobachevsky_pi_div_four : 4 / 9 < lobachevsky (π / 4) := by
  -- 交错级数的标准严格估计：项的绝对值严格递减，所以余项 $2C - (1 - 1/3^2) > 0$。
  -- 这里把余项的第一对写出来：截在 $-1/7^2$ 处的部分和是下界，比前两项多 $1/5^2 - 1/7^2 > 0$。
  have h := alt_lower_aux
  norm_num at h
  linarith

/-! ### $\Lambda(3\pi/8)$（原稿第 278、346 行） -/

/-- 「$\Lambda(3\pi/8) = \int_0^v \log(2\cos t)\,dt$」，$v = \pi/8$（原稿第 278 行）。 -/
theorem lobachevsky_three_pi_div_eight_eq :
    lobachevsky (3 * π / 8) = ∫ t in (0 : ℝ)..(π / 8), Real.log (2 * Real.cos t) := by
  have h0 : ∫ w in (0 : ℝ)..(π / 2), Real.log |2 * Real.sin w| = 0 := by
    have h := lobachevsky_pi_div_two
    unfold lobachevsky at h
    linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_log_abs_two_sin 0 (3 * π / 8))
    (intervalIntegrable_log_abs_two_sin (3 * π / 8) (π / 2))
  have h2 : ∫ w in (3 * π / 8)..(π / 2), Real.log |2 * Real.sin w| =
      ∫ w in (3 * π / 8)..(π / 2), Real.log (2 * Real.sin w) := by
    apply intervalIntegral.integral_congr
    intro w hw
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hw
    have hs : 0 ≤ Real.sin w :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hw.1, Real.pi_pos])
        (by linarith [hw.2, Real.pi_pos])
    simp only
    rw [abs_of_nonneg (show (0 : ℝ) ≤ 2 * Real.sin w by linarith)]
  have h3 := intervalIntegral.integral_comp_sub_left
    (f := fun w => Real.log (2 * Real.sin w)) (a := 0) (b := π / 8) (d := π / 2)
  simp only [Real.sin_pi_div_two_sub] at h3
  rw [show π / 2 - π / 8 = 3 * π / 8 by ring, sub_zero] at h3
  unfold lobachevsky
  linarith

/-- 本模块内部：$\log(2\cos t)$ 在 $[0,\pi/8]$ 上可积。 -/
private lemma intervalIntegrable_log_two_cos_eighth_aux :
    IntervalIntegrable (fun t : ℝ => Real.log (2 * Real.cos t)) MeasureTheory.volume 0 (π / 8) := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.log (continuousOn_const.mul Real.continuous_cos.continuousOn)
  intro t ht
  rw [Set.uIcc_of_le (by positivity)] at ht
  have hc : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], by linarith [ht.2, Real.pi_pos]⟩
  exact (mul_pos two_pos hc).ne'

/-- 本模块内部：$\int_0^v (\log 2 - t^2/2)\,dt = v\log 2 - v^3/6$。 -/
private lemma integral_log_two_sub_sq_div_two_aux (v : ℝ) :
    ∫ t in (0 : ℝ)..v, (Real.log 2 - t ^ 2 / 2) = v * Real.log 2 - v ^ 3 / 6 := by
  have hi1 : IntervalIntegrable (fun _ : ℝ => Real.log 2) MeasureTheory.volume 0 v :=
    intervalIntegrable_const
  have hi2 : IntervalIntegrable (fun t : ℝ => t ^ 2 / 2) MeasureTheory.volume 0 v :=
    ((continuous_pow 2).div_const 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const,
    intervalIntegral.integral_div, integral_pow]
  simp only [smul_eq_mul]
  norm_num
  ring

/-- 本模块内部：$h(s) = \log\cos s + s^2/2$ 在 $[0,\pi/2)$ 上不增，且 $h(0) = 0$，故 $h(s) \le 0$。 -/
private lemma log_cos_add_sq_div_two_nonpos_aux {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < π / 2) :
    Real.log (Real.cos s) + s ^ 2 / 2 ≤ 0 := by
  have hanti : AntitoneOn (fun x : ℝ => Real.log (Real.cos x) + x ^ 2 / 2)
      (Set.Ico 0 (π / 2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 (π / 2))
      (f' := fun x => -Real.sin x / Real.cos x + x) ?_ ?_ ?_
    · have hcon : ContinuousOn (fun x : ℝ => Real.log (Real.cos x)) (Set.Ico 0 (π / 2)) := by
        apply ContinuousOn.log Real.continuous_cos.continuousOn
        intro x hx
        exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩).ne'
      exact hcon.add ((continuous_pow 2).div_const 2).continuousOn
    · intro x hx
      rw [interior_Ico] at hx
      have hc : Real.cos x ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩).ne'
      have h1 := ((Real.hasDerivAt_cos x).log hc).add ((hasDerivAt_pow 2 x).div_const 2)
      apply HasDerivAt.hasDerivWithinAt
      refine h1.congr_deriv ?_
      show -Real.sin x / Real.cos x + ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 =
        -Real.sin x / Real.cos x + x
      norm_num
    · intro x hx
      rw [interior_Ico] at hx
      have hlt := Real.lt_tan hx.1 hx.2
      rw [Real.tan_eq_sin_div_cos] at hlt
      show -Real.sin x / Real.cos x + x ≤ 0
      rw [neg_div]
      linarith
  have h := hanti (Set.left_mem_Ico.2 (by positivity)) ⟨hs0, hs1⟩ hs0
  simpa using h

/-- 「$\log\cos t \le -t^2/2$」（原稿第 278 行），在 $\lvert t\rvert < \pi/2$ 处陈述（那里 $\cos t > 0$，
不碰 `log` 的约定值）。前提可满足，例如 $t = 0$。 -/
theorem log_cos_le {t : ℝ} (h : |t| < π / 2) : Real.log (Real.cos t) ≤ -t ^ 2 / 2 := by
  have h1 := log_cos_add_sq_div_two_nonpos_aux (abs_nonneg t) h
  rw [Real.cos_abs, sq_abs] at h1
  linarith

/-- 「得 $\Lambda(3\pi/8) \le v\log2 - v^3/6$」，$v = \pi/8$。 -/
theorem lobachevsky_three_pi_div_eight_le :
    lobachevsky (3 * π / 8) ≤ π / 8 * Real.log 2 - (π / 8) ^ 3 / 6 := by
  rw [lobachevsky_three_pi_div_eight_eq, ← integral_log_two_sub_sq_div_two_aux]
  apply intervalIntegral.integral_mono_on (by positivity) intervalIntegrable_log_two_cos_eighth_aux
  · exact (by fun_prop : Continuous fun t : ℝ => Real.log 2 - t ^ 2 / 2).intervalIntegrable _ _
  · intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ π / 8 := ht.2
    have hlt : |t| < π / 2 := by
      rw [abs_of_nonneg ht0]
      linarith [Real.pi_pos]
    have hc := log_cos_le hlt
    have hcpos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [Real.log_mul two_ne_zero hcpos.ne']
    linarith

/-- 「代入 $157/50 < \pi < 22/7$ 与 $\log2 < 347/500$ 即可」：$\Lambda(3\pi/8) < 263/1000$。 -/
theorem lobachevsky_three_pi_div_eight_lt : lobachevsky (3 * π / 8) < 263 / 1000 := by
  have h := lobachevsky_three_pi_div_eight_le
  have hpi := pi_bounds_manuscript
  have hlog := log_two_lt_manuscript
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hA : π / 8 * Real.log 2 ≤ (22 / 7) / 8 * (347 / 500) :=
    mul_le_mul (by linarith [hpi.2]) hlog.le hl0 (by positivity)
  have hB : (157 / 400 : ℝ) ^ 3 ≤ (π / 8) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [hpi.1]) 3
  norm_num at hA hB
  linarith

/-- 「$\cos(\pi/8) > \sqrt3/2$」（第 346 行）。 -/
theorem sqrt_three_div_two_lt_cos_pi_div_eight : Real.sqrt 3 / 2 < Real.cos (π / 8) := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi (x := π / 8) (y := π / 6) (by positivity)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_six] at h
  exact h

/-- 「$\log\sqrt3 > 1/2$」（第 346 行）。 -/
theorem one_half_lt_log_sqrt_three : 1 / 2 < Real.log (Real.sqrt 3) := by
  have h1 : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  rw [Real.log_sqrt (by norm_num)]
  linarith

/-- 「$\Lambda(3\pi/8) \ge (\pi/8)\log(2\cos(\pi/8))$」（第 346 行）。 -/
theorem pi_div_eight_mul_log_le_lobachevsky_three_pi_div_eight :
    π / 8 * Real.log (2 * Real.cos (π / 8)) ≤ lobachevsky (3 * π / 8) := by
  rw [lobachevsky_three_pi_div_eight_eq]
  have hc : 0 < Real.cos (π / 8) := by
    have h := sqrt_three_div_two_lt_cos_pi_div_eight
    have h' : 0 < Real.sqrt 3 / 2 := by positivity
    linarith
  have hmono : ∀ t ∈ Set.Icc (0 : ℝ) (π / 8),
      Real.log (2 * Real.cos (π / 8)) ≤ Real.log (2 * Real.cos t) := by
    intro t ht
    apply Real.log_le_log (by linarith)
    have : Real.cos (π / 8) ≤ Real.cos t :=
      Real.cos_le_cos_of_nonneg_of_le_pi ht.1 (by linarith [Real.pi_pos]) ht.2
    linarith
  have hconst : IntervalIntegrable (fun _ : ℝ => Real.log (2 * Real.cos (π / 8)))
      MeasureTheory.volume 0 (π / 8) := intervalIntegrable_const
  have hI := intervalIntegral.integral_mono_on (by positivity) hconst
    intervalIntegrable_log_two_cos_eighth_aux hmono
  rw [intervalIntegral.integral_const] at hI
  simp only [smul_eq_mul, sub_zero] at hI
  linarith

/-- 「$> 3/16$」（第 346 行）。 -/
theorem three_sixteenths_lt_lobachevsky_three_pi_div_eight :
    3 / 16 < lobachevsky (3 * π / 8) := by
  have hc := sqrt_three_div_two_lt_cos_pi_div_eight
  have hlog : 1 / 2 < Real.log (2 * Real.cos (π / 8)) := by
    have h1 : Real.sqrt 3 < 2 * Real.cos (π / 8) := by linarith
    have h2 := Real.log_lt_log (Real.sqrt_pos.2 (by norm_num)) h1
    linarith [one_half_lt_log_sqrt_three]
  have hP : (157 / 400 : ℝ) < π / 8 := by linarith [pi_bounds_manuscript.1]
  have hmul := mul_lt_mul'' hP hlog (by norm_num) (by linarith)
  have hle := pi_div_eight_mul_log_le_lobachevsky_three_pi_div_eight
  linarith

/-! ### 第 275 行列出的两个正性 -/

/-- 「$0 < C$」（原稿第 275 行）。第 4 节列出这一条但没给理由；第 4 节第 290 行（$g(\pi/2) = 2C > 0$）要用它。
由第 278 行同一个交错级数的前两项 $2C \ge 1 - 1/3^2 > 0$ 得到（常规补全），不经第 4' 节的 $C > 4/9$。 -/
theorem zero_lt_lobachevsky_pi_div_four : 0 < lobachevsky (π / 4) := by
  have h := one_sub_one_ninth_le_two_mul_lobachevsky_pi_div_four
  norm_num at h
  linarith

/-- 「$0 < \Lambda(3\pi/8)$」（原稿第 275 行）。第 4 节列出这一条但没给理由。
由 $\Lambda(3\pi/8) = \int_0^{\pi/8}\log(2\cos t)\,dt$ 且 $[0,\pi/8]$ 上 $2\cos t > 1$ 得到（常规补全）。 -/
theorem zero_lt_lobachevsky_three_pi_div_eight : 0 < lobachevsky (3 * π / 8) := by
  rw [lobachevsky_three_pi_div_eight_eq]
  apply intervalIntegral.intervalIntegral_pos_of_pos_on intervalIntegrable_log_two_cos_eighth_aux
  · intro x hx
    have hcos : 1 / 2 < Real.cos x := by
      have h := Real.cos_lt_cos_of_nonneg_of_le_pi (x := x) (y := π / 3) hx.1.le
        (by linarith [Real.pi_pos]) (by linarith [hx.2, Real.pi_pos])
      rw [Real.cos_pi_div_three] at h
      exact h
    apply Real.log_pos
    linarith
  · positivity

end LinearVolumeBound
