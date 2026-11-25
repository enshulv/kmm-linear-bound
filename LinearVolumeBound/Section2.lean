module

public import LinearVolumeBound.KnotPremises
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# 第 2 节：命题 2.1（原稿第 79 至 151 行）

命题 2.1：若对称量子 $6j$-符号满足 $|\{6j\}_{e^{ih}}|\le C_ar^{b_a}e^{c/h}$，则 $|j_N(K)|\le AN^pe^{cTN/(2\pi)}$。

原稿的证明分两段：

1. 第 95 至 119 行：在奇数阶单位根 $q=e^{2\pi ia/r}$ 上估计 $P_N(K;q^2)$，得式 (2.2)。用到的几何、拓扑断言是
   $(2.1)$（作者）、Detcherry–Kalfagianni–Yang 公式（文献）、「赋平凡表示等价于删去 $B$」（作者）；
   其余（$|q^N-q^{-N}|\ge4/r$、开方吸收）是要证的定理。
2. 第 121 至 151 行：取 $2N$ 个奇数阶节点，用 Lagrange 插值与留数定理回到 $e^{2\pi i/N}$。只用
   Garoufalidis–Lê 的系数界（文献）与复分析，全部是要证的定理。

陈述照原稿的推导顺序排列，每条注释引原稿原文。

## 约定值

- $q-q^{-1}=0$ 时 `qBracket` 按除以 0 得 0；本文件只在 $r\ge3$ 为奇数、与 $a$ 互素时用它，这时 $q-q^{-1}\ne0$。
- `rNode` 用自然数减法 $2aN-(2j-1)$；节点只取 $1\le j\le N$、$a\ge1$，这时 $2j-1\le 2aN$，不截断。
- `nodeU` 在 $a=0$ 或 $N=0$ 时分母为 0、按约定取 0；陈述都要求 $a\ge1$、$N\ge1$。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Finset Complex

/-! ### 具体定义 -/

/-- $A_r=(-1)^{a+1}e^{\pi ia/r}$（原稿第 95 行）。 -/
noncomputable def aR (a r : ℕ) : ℂ := (-1) ^ (a + 1) * Complex.exp (π * Complex.I * a / r)

/-- $H=cT/(2\pi)$（原稿第 115 行）。 -/
noncomputable def hConst (c : ℝ) (T : ℕ) : ℝ := c * T / (2 * π)

/-- $G_N(z)=e^{-HN(1+z)}P_N\!\left(K;\exp\frac{2\pi i}{N(1+z)}\right)$（原稿第 126 行）。 -/
noncomputable def gN (P : ℕ → ℤ →₀ ℂ) (H : ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (-((H : ℂ) * N * (1 + z))) * laurentEval (P N) (Complex.exp (2 * π * Complex.I / (N * (1 + z))))

/-- 节点 $u_j^\pm=\pm(j-1/2)/(aN)$（原稿第 131 行）；`true` 对应 $+$。 -/
noncomputable def nodeU (a N : ℕ) (s : Bool) (j : ℕ) : ℝ := (if s then 1 else -1) * ((j : ℝ) - 1 / 2) / (a * N)

/-- 节点对应的阶数 $r_j^\pm=2aN\pm(2j-1)$（原稿第 134 行）。 -/
def rNode (a N : ℕ) (s : Bool) (j : ℕ) : ℕ := if s then 2 * a * N + (2 * j - 1) else 2 * a * N - (2 * j - 1)

/-- 节点的下标集 $\{\pm\}\times\{1,\ldots,N\}$，共 $2N$ 个。 -/
def nodeIdx (N : ℕ) : Finset (Bool × ℕ) := Finset.univ ×ˢ Finset.Icc 1 N

/-- $\Omega(z)=\prod_{j=1}^N(z-u_j^+)(z-u_j^-)$（原稿第 139 行）。 -/
noncomputable def omegaC (a N : ℕ) (z : ℂ) : ℂ := ∏ x ∈ nodeIdx N, (z - (nodeU a N x.1 x.2 : ℂ))

/-- 中心插值权重 $w_x=\prod_{y\ne x}\frac{0-u_y}{u_x-u_y}$：Lagrange 基多项式在 $0$ 处的值（原稿第 145 行）。 -/
noncomputable def centerWeight (a N : ℕ) (x : Bool × ℕ) : ℝ :=
  ∏ y ∈ (nodeIdx N).erase x, (0 - nodeU a N y.1 y.2) / (nodeU a N x.1 x.2 - nodeU a N y.1 y.2)

/-- Lagrange 插值多项式在 $0$ 处的值 $I(0)=\sum_xw_xG(u_x)$（原稿第 139 行）。 -/
noncomputable def lagrangeCenter (a N : ℕ) (G : ℂ → ℂ) : ℂ :=
  ∑ x ∈ nodeIdx N, (centerWeight a N x : ℂ) * G (nodeU a N x.1 x.2)

/-- 命题 2.1 的假设（原稿第 83 至 87 行）：「对每个固定的 $2$ 的幂 $a\ge4$，当奇数 $r$ 充分大时……每个可容许着色的
对称量子 $6j$-符号均满足 $|\{6j\}_{e^{ih}}|\le C_ar^{b_a}e^{c/h}$，其中 $c$ 与 $a,r$ 及具体着色无关，$C_a,b_a$ 可依赖于 $a$」。 -/
def SixjHypOf (sixj : ℕ → ℕ → (Fin 6 → ℕ) → ℝ) (c : ℝ) : Prop :=
  ∀ a : ℕ, IsPowTwoGe4 a → ∃ Ca ba : ℝ, ∃ r₀ : ℕ, SixjBoundAtOf sixj c a Ca ba r₀

/-- 命题 2.1 的假设，取 `D.sixj`。 -/
def SixjHyp (D : KnotData) (c : ℝ) : Prop := SixjHypOf D.sixj c

/-- 辅助：$\Omega$ 的两个节点的下标集（$N=1$）。 -/
theorem s4b_nodeIdx_one : nodeIdx 1 = {(true, 1), (false, 1)} := by
  decide

/-- 辅助：$e^{2\pi i/4}=i$。 -/
theorem s4b_exp_quarter : Complex.exp (2 * π * Complex.I / 4) = Complex.I := by
  have h : (2 * π * Complex.I / 4 : ℂ) = ((π / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

/-! ### 锚点 -/

/-- 锚点：$a=1$、$r=3$ 时 $A_r=e^{\pi i/3}$。 -/
theorem aR_one_three : aR 1 3 = Complex.exp (π * Complex.I / 3) := by
  norm_num [aR]

/-- 锚点：$c=2\pi$、$T=3$ 时 $H=3$。 -/
theorem hConst_two_pi : hConst (2 * π) 3 = 3 := by
  unfold hConst
  have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- 锚点：$P_1=t$、$H=1$ 时 $G_1(0)=e^{-1}\cdot e^{2\pi i}=e^{-1}$。 -/
theorem gN_anchor : gN (fun _ => Finsupp.single 1 1) 1 1 0 = Complex.exp (-1) := by
  unfold gN laurentEval
  simp [Finsupp.sum_single_index, Complex.exp_two_pi_mul_I]

/-- 锚点：$P_N\equiv t$、$H=0$、$N=2$、$z=1$ 时 $G_2(1)=\exp\frac{2\pi i}{2\cdot2}=i$（检验 $N(1+z)$ 的归一化）。 -/
theorem gN_anchor_two : gN (fun _ => Finsupp.single 1 1) 0 2 1 = Complex.I := by
  unfold gN laurentEval
  norm_num [Finsupp.sum_single_index, s4b_exp_quarter]

/-- 锚点：模恒为 $0$ 时 $c=0$ 的假设成立；模为 $e^r$ 时不成立（对固定的 $a=4$，$e^r$ 不受 $C_ar^{b_a}$ 控制）。 -/
theorem sixjHypOf_anchor :
    SixjHypOf (fun _ _ _ => 0) 0 ∧ ¬ SixjHypOf (fun _ r _ => Real.exp r) 0 := by
  constructor
  · intro a _
    exact ⟨0, 0, 0, fun r _ _ col _ => by simp⟩
  · intro h
    obtain ⟨Ca, ba, r₀, hb⟩ := h 4 ⟨2, le_refl 2, by norm_num⟩
    have hev : ∀ᶠ x : ℝ in Filter.atTop, Ca * x ^ ba < Real.exp x := by
      have hlo := (isLittleO_rpow_exp_pos_mul_atTop ba one_pos).bound
        (show (0:ℝ) < 1 / (|Ca| + 1) by positivity)
      filter_upwards [hlo, Filter.eventually_gt_atTop 0] with x hx hxpos
      have hxr : 0 < x ^ ba := Real.rpow_pos_of_pos hxpos ba
      have h1 : x ^ ba ≤ 1 / (|Ca| + 1) * Real.exp x := by
        have h0 := hx
        simp only [Real.norm_eq_abs, one_mul, abs_of_pos hxr, Real.abs_exp] at h0
        exact h0
      have h2 : (|Ca| + 1) * x ^ ba ≤ Real.exp x := by
        calc (|Ca| + 1) * x ^ ba ≤ (|Ca| + 1) * (1 / (|Ca| + 1) * Real.exp x) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = Real.exp x := by field_simp
      have hCa : Ca * x ^ ba ≤ |Ca| * x ^ ba := mul_le_mul_of_nonneg_right (le_abs_self Ca) hxr.le
      linarith
    obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 hev
    set n : ℕ := r₀ + ⌈X⌉₊ + 1 with hn
    have hr0 : r₀ ≤ 2 * n + 1 := by omega
    have hodd : Odd (2 * n + 1) := ⟨n, rfl⟩
    have hXr : X ≤ ((2 * n + 1 : ℕ) : ℝ) := by
      have h4 : ⌈X⌉₊ ≤ n := by omega
      have h5 : (⌈X⌉₊ : ℝ) ≤ n := by exact_mod_cast h4
      have h6 := Nat.le_ceil X
      push_cast
      linarith
    have hadm : Admissible (2 * n + 1) (fun _ => 0) := by
      refine ⟨fun e => ⟨by simp, by simp⟩, by simp [Tri], by simp [Tri], by simp [Tri], by simp [Tri],
        fun i => by fin_cases i <;> simp [faceSum]⟩
    have hb' := hb (2 * n + 1) hr0 hodd (fun _ => 0) hadm
    have h3 : Real.exp ((2 * n + 1 : ℕ) : ℝ) ≤ Ca * ((2 * n + 1 : ℕ) : ℝ) ^ ba := by
      simpa using hb'
    have hlt := hX _ hXr
    linarith

/-- 锚点：$a=4$、$N=2$ 时 $u_1^+=1/16$、$u_2^-=-3/16$。 -/
theorem nodeU_anchor : nodeU 4 2 true 1 = 1 / 16 ∧ nodeU 4 2 false 2 = -3 / 16 := by
  exact ⟨by norm_num [nodeU], by norm_num [nodeU]⟩

/-- 锚点：$a=4$、$N=2$ 时 $r_1^+=17$、$r_2^-=13$。 -/
theorem rNode_anchor : rNode 4 2 true 1 = 17 ∧ rNode 4 2 false 2 = 13 := by
  exact ⟨by norm_num [rNode], by norm_num [rNode]⟩

/-- 锚点：$a=2$、$N=1$ 时节点为 $\pm1/4$，$\Omega(z)=z^2-1/16$，$\Omega(1)=15/16$。 -/
theorem omegaC_anchor : omegaC 2 1 1 = 15 / 16 := by
  unfold omegaC
  rw [s4b_nodeIdx_one]
  simp [nodeU]
  norm_num

/-- 锚点：$N=1$ 时两个节点对称，中心权重各为 $1/2$。 -/
theorem centerWeight_anchor : centerWeight 2 1 (true, 1) = 1 / 2 := by
  unfold centerWeight
  rw [s4b_nodeIdx_one]
  have h2 : ({(true, 1), (false, 1)} : Finset (Bool × ℕ)).erase (true, 1) = {(false, 1)} := by
    decide
  rw [h2]
  simp [nodeU]
  norm_num

/-- 锚点：$N=1$、$G(z)=z+1$ 时 $I(0)=\frac12(1+\frac14)+\frac12(1-\frac14)=1$。 -/
theorem lagrangeCenter_anchor : lagrangeCenter 2 1 (fun z => z + 1) = 1 := by
  unfold lagrangeCenter
  rw [s4b_nodeIdx_one, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [centerWeight, s4b_nodeIdx_one]
  have h2 : ({(true, 1), (false, 1)} : Finset (Bool × ℕ)).erase (true, 1) = {(false, 1)} := by
    decide
  have h3 : ({(true, 1), (false, 1)} : Finset (Bool × ℕ)).erase (false, 1) = {(true, 1)} := by
    decide
  rw [h2, h3]
  simp [nodeU]
  norm_num

/-! ### 第 95 行：单位根 -/

/-- 「$A_r^2=q$」。 -/
theorem aR_sq (a r : ℕ) : aR a r ^ 2 = qOf a r := by
  have hs : ((-1 : ℂ) ^ (a + 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  unfold aR qOf
  rw [mul_pow, hs, one_mul, ← Complex.exp_nat_mul]
  congr 1
  unfold stepH
  push_cast
  ring

/-- 「由于 $r$ 为奇数且与 $a$ 互素，$A_r$ 是本原 $2r$ 次单位根」。 -/
theorem aR_isPrimitiveRoot {a r : ℕ} (hr : Odd r) (hcop : Nat.Coprime a r) : IsPrimitiveRoot (aR a r) (2 * r) := by
  obtain ⟨m, hm⟩ := hr
  have hr0 : r ≠ 0 := by omega
  have hr0' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0
  have h2r : 2 * r ≠ 0 := by omega
  have hprim := Complex.isPrimitiveRoot_exp (2 * r) h2r
  have hodd : Odd (a + r * (a + 1)) := ⟨a + m * (a + 1), by subst hm; ring⟩
  have hcopE : Nat.Coprime (a + r * (a + 1)) (2 * r) := by
    apply Nat.Coprime.mul_right
    · exact Nat.coprime_two_right.2 hodd
    · exact (Nat.coprime_add_mul_left_left a r (a + 1)).2 hcop
  have h3 : ((a + r * (a + 1) : ℕ) : ℂ) * (2 * π * Complex.I / ((2 * r : ℕ) : ℂ))
      = ((a + 1 : ℕ) : ℂ) * (π * Complex.I) + π * Complex.I * a / r := by
    push_cast
    field_simp
    ring
  have hA : aR a r = Complex.exp (2 * π * Complex.I / ((2 * r : ℕ) : ℂ)) ^ (a + r * (a + 1)) := by
    unfold aR
    rw [← Complex.exp_nat_mul, h3, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  rw [hA]
  exact hprim.pow_of_coprime _ hcopE

/-- 「相应的有色 Jones 多项式变量为 $t=A_r^4=q^2$」。 -/
theorem aR_pow_four (a r : ℕ) : aR a r ^ 4 = qOf a r ^ 2 := by
  have hs : ((-1 : ℂ) ^ (a + 1)) ^ 4 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  unfold aR qOf
  rw [mul_pow, hs, one_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  congr 1
  unfold stepH
  push_cast
  ring

/-- 辅助：$q^2=e^{4\pi ia/r}$（$q=e^{ih}$，$h=2\pi a/r$）。 -/
theorem s4b_qOf_sq (a r : ℕ) : qOf a r ^ 2 = Complex.exp (4 * π * Complex.I * a / r) := by
  unfold qOf
  rw [← Complex.exp_nat_mul]
  congr 1
  unfold stepH
  push_cast
  ring

/-- 辅助：$e^{x}$ 与 $e^{-x}$ 之差。 -/
theorem s4b_exp_sub_exp (z : ℂ) :
    Complex.exp (z * Complex.I) - Complex.exp (-(z * Complex.I)) = 2 * Complex.sin z * Complex.I := by
  rw [Complex.sin]
  have h : Complex.exp (-(z * Complex.I)) = Complex.exp (-z * Complex.I) := by ring_nf
  rw [h]
  linear_combination (Complex.exp (z * Complex.I) - Complex.exp (-z * Complex.I)) * Complex.I_mul_I

/-- 辅助：$|\sin t|=\sin|t|$，$|t|\le\pi/2$。 -/
theorem s4b_abs_sin_eq (t : ℝ) (ht : |t| ≤ π / 2) : |Real.sin t| = Real.sin |t| := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [Real.pi_pos]))]
  · rw [abs_of_nonpos h]
    have h0 : 0 ≤ Real.sin (-t) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    rw [Real.sin_neg] at h0
    rw [Real.sin_neg, abs_of_nonpos (by linarith)]

/-! ### 第 109 至 113 行 -/

/-- 「只要 $1\le N\le m$，该项便落在上述非负平方和中，结合 (2.1) 即得」左半：
$\frac{|q^N-q^{-N}|^2}{r}|P_N(K;q^2)|^2\le U_r(P;q)$。 -/
theorem term_le_stateSum (D : KnotData) (lit : Sec2Literature D) (au : Sec2Author D)
    {a : ℕ} (ha : IsPowTwoGe4 a) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → Odd r → ∀ N : ℕ, 1 ≤ N → N ≤ (r - 1) / 2 →
      ‖qOf a r ^ N - (qOf a r)⁻¹ ^ N‖ ^ 2 / r * ‖laurentEval (D.coeffP N) (qOf a r ^ 2)‖ ^ 2 ≤ ‖D.U a r‖ := by
  obtain ⟨r₁, hdky⟩ := lit.dky a ha
  obtain ⟨r₂, htriv⟩ := au.trivial_color_deletes_B a ha
  obtain ⟨r₃, hunred⟩ := au.unreduced_value a ha
  refine ⟨max (max r₁ r₂) (max r₃ 3), fun r hr hodd N hN1 hNm => ?_⟩
  have hr1 : r₁ ≤ r := by omega
  have hr2 : r₂ ≤ r := by omega
  have hr3 : r₃ ≤ r := by omega
  have hr3' : 3 ≤ r := by omega
  have hdU := hdky r hr1 hodd
  have hmem : (Fin.cons N (fun _ => 1) : Fin (D.nB + 1) → ℕ) ∈ colorBox D.nB ((r - 1) / 2) := by
    unfold colorBox
    rw [Fintype.mem_piFinset]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero, Finset.mem_Icc]
      omega
    · simp only [Fin.cons_succ, Finset.mem_Icc]
      omega
  have hsum : ‖D.Jmulti a r (Fin.cons N fun _ => 1)‖ ^ 2
      ≤ ∑ i ∈ colorBox D.nB ((r - 1) / 2), ‖D.Jmulti a r i‖ ^ 2 :=
    Finset.single_le_sum (f := fun i => ‖D.Jmulti a r i‖ ^ 2) (fun i _ => sq_nonneg _) hmem
  have hnormU : ‖D.U a r‖ = ‖qOf a r - (qOf a r)⁻¹‖ ^ 2 / r *
      ∑ i ∈ colorBox D.nB ((r - 1) / 2), ‖D.Jmulti a r i‖ ^ 2 := by
    rw [hdU, ← Complex.ofReal_sum, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)),
      Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  have hq : ‖qOf a r ^ N - (qOf a r)⁻¹ ^ N‖ = ‖qBracket (qOf a r) N‖ * ‖qOf a r - (qOf a r)⁻¹‖ := by
    unfold qBracket
    by_cases h0 : qOf a r - (qOf a r)⁻¹ = 0
    · have hq' : (qOf a r)⁻¹ = qOf a r := by linear_combination -h0
      rw [h0, div_zero, norm_zero, zero_mul, hq', sub_self, norm_zero]
    · rw [← norm_mul, div_mul_cancel₀ _ h0]
  have hJ : ‖D.Jmulti a r (Fin.cons N fun _ => 1)‖
      = ‖qBracket (qOf a r) N‖ * ‖laurentEval (D.coeffP N) (qOf a r ^ 2)‖ := by
    rw [htriv r hr2 hodd N hN1 hNm]
    exact hunred r hr3 hodd N hN1 hNm
  have hX : ‖qOf a r ^ N - (qOf a r)⁻¹ ^ N‖ ^ 2 / r * ‖laurentEval (D.coeffP N) (qOf a r ^ 2)‖ ^ 2
      = ‖qOf a r - (qOf a r)⁻¹‖ ^ 2 / r * ‖D.Jmulti a r (Fin.cons N fun _ => 1)‖ ^ 2 := by
    rw [hq, hJ]
    ring
  have hc : 0 ≤ ‖qOf a r - (qOf a r)⁻¹‖ ^ 2 / r := by positivity
  rw [hX, hnormU]
  exact mul_le_mul_of_nonneg_left hsum hc

/-- 辅助：$2\pi aN/r$ 与 $k\pi$ 之差的绝对值不为零时，距离不小于 $\pi/r$（$\gcd(2a,r)=1$、$0<N<r$）。 -/
theorem s4b_nonzero_int {a r N : ℕ} (hcop : Nat.Coprime (2 * a) r) (hN0 : 0 < N) (hNr : N < r) (k : ℤ) :
    (2 * (a : ℤ) * N - k * r) ≠ 0 := by
  intro h0
  have hc : IsCoprime (r : ℤ) ((2 * a : ℕ) : ℤ) := (Nat.isCoprime_iff_coprime.2 hcop).symm
  have hdvd : (r : ℤ) ∣ ((2 * a : ℕ) : ℤ) * (N : ℤ) := ⟨k, by push_cast; linarith⟩
  have hrN : (r : ℤ) ∣ (N : ℤ) := hc.dvd_of_dvd_mul_left hdvd
  have hrN' : r ∣ N := Int.natCast_dvd_natCast.1 hrN
  have := Nat.le_of_dvd hN0 hrN'
  omega

/-! ### 第 115 行 -/

/-- 「因为 $\gcd(2a,r)=1$ 且 $0<N<r$，角度 $2\pi aN/r$ 距 $\pi\mathbb Z$ 至少为 $\pi/r$」。 -/
theorem angle_dist_ge {a r N : ℕ} (hcop : Nat.Coprime (2 * a) r) (hN0 : 0 < N) (hNr : N < r) (k : ℤ) :
    π / r ≤ |2 * π * a * N / r - k * π| := by
  have hr : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hne := s4b_nonzero_int hcop hN0 hNr k
  have key : 2 * π * a * N / r - k * π = π * ((2 * (a : ℤ) * N - k * r : ℤ) : ℝ) / r := by
    push_cast
    field_simp
  rw [key, abs_div, abs_mul, abs_of_pos hr, abs_of_pos Real.pi_pos]
  have h1 : (1 : ℝ) ≤ |((2 * (a : ℤ) * N - k * r : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hne
  apply div_le_div_of_nonneg_right _ hr.le
  nlinarith [Real.pi_pos]

/-- 「从而 $|q^N-q^{-N}|\ge2\sin(\pi/r)$」。 -/
theorem two_sin_le_norm {a r N : ℕ} (hcop : Nat.Coprime (2 * a) r) (hN0 : 0 < N) (hNr : N < r) :
    2 * Real.sin (π / r) ≤ ‖qOf a r ^ N - (qOf a r)⁻¹ ^ N‖ := by
  have hr : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hq : qOf a r ^ N - (qOf a r)⁻¹ ^ N
      = 2 * (Real.sin (2 * π * a * N / r) : ℂ) * Complex.I := by
    unfold qOf
    rw [← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have e1 : ((N : ℕ) : ℂ) * (Complex.I * (stepH a r : ℂ))
        = ((2 * π * a * N / r : ℝ) : ℂ) * Complex.I := by
      unfold stepH; push_cast; ring
    have e2 : ((N : ℕ) : ℂ) * (-(Complex.I * (stepH a r : ℂ)))
        = -(((2 * π * a * N / r : ℝ) : ℂ) * Complex.I) := by
      unfold stepH; push_cast; ring
    rw [e1, e2, s4b_exp_sub_exp, ← Complex.ofReal_sin]
  have hn : ‖qOf a r ^ N - (qOf a r)⁻¹ ^ N‖ = 2 * |Real.sin (2 * π * a * N / r)| := by
    rw [hq, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hn]
  suffices h : Real.sin (π / r) ≤ |Real.sin (2 * π * a * N / r)| by linarith
  obtain ⟨k, hk⟩ : ∃ k : ℤ, |2 * π * a * N / r / π - k| ≤ 1 / 2 :=
    ⟨round (2 * π * a * N / r / π), abs_sub_round _⟩
  have ht : |2 * π * a * N / r - k * π| ≤ π / 2 := by
    have e : 2 * π * a * N / r - k * π = π * (2 * π * a * N / r / π - k) := by
      field_simp
    rw [e, abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hd : π / r ≤ |2 * π * a * N / r - k * π| := angle_dist_ge hcop hN0 hNr k
  have hsin : |Real.sin (2 * π * a * N / r)| = |Real.sin (2 * π * a * N / r - k * π)| := by
    have e : 2 * π * a * N / r = (2 * π * a * N / r - k * π) + (k : ℝ) * π := by ring
    conv_lhs => rw [e]
    rw [Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [hsin, s4b_abs_sin_eq _ ht]
  apply Real.sin_le_sin_of_le_of_le_pi_div_two
  · have : 0 < π / r := div_pos Real.pi_pos hr
    linarith [Real.pi_pos]
  · exact ht
  · exact hd

/-- 「$2\sin(\pi/r)\ge4/r$」。 -/
theorem four_div_le_two_sin {r : ℕ} (hr : 2 ≤ r) : 4 / (r : ℝ) ≤ 2 * Real.sin (π / r) := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hpos : (0 : ℝ) < r := by linarith
  have hx0 : 0 ≤ π / r := div_nonneg Real.pi_pos.le hpos.le
  have hx2 : π / r ≤ π / 2 := by gcongr
  have h := Real.mul_le_sin hx0 hx2
  have e : 2 / π * (π / r) = 2 / r := by field_simp
  rw [e] at h
  have e2 : 4 / (r : ℝ) = 2 * (2 / r) := by ring
  rw [e2]
  linarith

/-- 式 (2.2)：「记 $H=cT/(2\pi)$，对上式两边开方并将 $r$ 的幂吸收进前因子，得到
$|P_N(K;e^{4\pi ia/r})|\le C'_ar^{p_a}e^{Hr/(2a)}$，$1\le N\le\frac{r-1}{2}$」。 -/
theorem eq_two_two (D : KnotData) (lit : Sec2Literature D) (au : Sec2Author D)
    {c : ℝ} (hc : 0 ≤ c) {a : ℕ} (ha : IsPowTwoGe4 a) {Ca ba : ℝ} {r₀ : ℕ} (h6j : SixjBoundAt D c a Ca ba r₀) :
    ∃ C' p : ℝ, ∃ r₁ : ℕ, ∀ r : ℕ, r₁ ≤ r → Odd r → ∀ N : ℕ, 1 ≤ N → N ≤ (r - 1) / 2 →
      ‖laurentEval (D.coeffP N) (Complex.exp (4 * π * Complex.I * a / r))‖ ≤
        C' * (r : ℝ) ^ p * Real.exp (hConst c D.T * r / (2 * a)) := by
  obtain ⟨C, d, hU⟩ := au.stateSum_bound c a Ca ba r₀ hc ha h6j
  obtain ⟨r₁, hterm⟩ := term_le_stateSum D lit au ha
  refine ⟨Real.sqrt (max C 0 / 16), (d + 3) / 2, max (max r₀ r₁) 3,
    fun r hr hodd N hN1 hNm => ?_⟩
  have hr1 : r₀ ≤ r := by omega
  have hr2 : r₁ ≤ r := by omega
  have hr3 : 3 ≤ r := by omega
  have hNr : N < r := by omega
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hcop : Nat.Coprime (2 * a) r := by
    obtain ⟨k, _, hak⟩ := ha
    rw [hak, ← pow_succ']
    exact Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hodd)
  have hUb : ‖D.U a r‖ ≤ max C 0 * (r : ℝ) ^ d * Real.exp (c * D.T / stepH a r) := by
    have h1 := hU r hr1 hodd
    have h2 : C * (r : ℝ) ^ d * Real.exp (c * D.T / stepH a r)
        ≤ max C 0 * (r : ℝ) ^ d * Real.exp (c * D.T / stepH a r) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
        (Real.exp_pos _).le
    linarith
  have hterm' := hterm r hr2 hodd N hN1 hNm
  have hsinb := two_sin_le_norm hcop (show 0 < N by omega) hNr
  have hdist : (4 : ℝ) / r ≤ ‖qOf a r ^ N - (qOf a r)⁻¹ ^ N‖ :=
    le_trans (four_div_le_two_sin (by omega)) hsinb
  have hS : (4 / (r : ℝ)) ^ 2 ≤ ‖qOf a r ^ N - (qOf a r)⁻¹ ^ N‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdist 2
  have hL : ‖laurentEval (D.coeffP N) (qOf a r ^ 2)‖ ^ 2 ≤
      max C 0 * (r : ℝ) ^ d * Real.exp (c * D.T / stepH a r) * (r : ℝ) ^ 3 / 16 := by
    have h4 : (4 / (r : ℝ)) ^ 2 / r * ‖laurentEval (D.coeffP N) (qOf a r ^ 2)‖ ^ 2
        ≤ ‖qOf a r ^ N - (qOf a r)⁻¹ ^ N‖ ^ 2 / r * ‖laurentEval (D.coeffP N) (qOf a r ^ 2)‖ ^ 2 := by
      gcongr
    have h5 : (4 / (r : ℝ)) ^ 2 / r * ‖laurentEval (D.coeffP N) (qOf a r ^ 2)‖ ^ 2
        = 16 / (r : ℝ) ^ 3 * ‖laurentEval (D.coeffP N) (qOf a r ^ 2)‖ ^ 2 := by
      field_simp
      ring
    rw [h5] at h4
    have h6 : 16 / (r : ℝ) ^ 3 * ‖laurentEval (D.coeffP N) (qOf a r ^ 2)‖ ^ 2
        ≤ max C 0 * (r : ℝ) ^ d * Real.exp (c * D.T / stepH a r) := le_trans h4 (le_trans hterm' hUb)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h6
    have h7 : 16 * ‖laurentEval (D.coeffP N) (qOf a r ^ 2)‖ ^ 2 ≤
        max C 0 * (r : ℝ) ^ d * Real.exp (c * D.T / stepH a r) * (r : ℝ) ^ 3 := by
      nlinarith [h6]
    linarith
  have hE : Real.exp (c * D.T / stepH a r)
      = (Real.exp (hConst c D.T * r / (2 * a))) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    unfold stepH hConst
    field_simp
    ring
  rw [hE] at hL
  rw [← s4b_qOf_sq]
  set F := Real.exp (hConst c D.T * r / (2 * a)) with hFdef
  have hFpos : 0 ≤ F := (Real.exp_pos _).le
  have hB2 : ((r : ℝ) ^ (((d + 3) / 2) : ℝ)) ^ 2 = (r : ℝ) ^ (d + 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrpos.le]
    norm_num
  have hr3' : (r : ℝ) ^ (d + 3) = (r : ℝ) ^ d * (r : ℝ) ^ 3 := by
    rw [Real.rpow_add hrpos]
    norm_cast
  have hK : 0 ≤ max C 0 / 16 := by positivity
  have hsq : (Real.sqrt (max C 0 / 16) * (r : ℝ) ^ (((d + 3) / 2) : ℝ) * F) ^ 2
      = max C 0 / 16 * (r : ℝ) ^ (d + 3) * F ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hK, hB2]
  have hLB : ‖laurentEval (D.coeffP N) (qOf a r ^ 2)‖ ^ 2
      ≤ (Real.sqrt (max C 0 / 16) * (r : ℝ) ^ (((d + 3) / 2) : ℝ) * F) ^ 2 := by
    rw [hsq, hr3']
    nlinarith [hL]
  have hBnn : 0 ≤ Real.sqrt (max C 0 / 16) * (r : ℝ) ^ (((d + 3) / 2) : ℝ) * F := by positivity
  nlinarith [hLB, hBnn, norm_nonneg (laurentEval (D.coeffP N) (qOf a r ^ 2))]

/-- 「若令 $r=2aN$，式 (2.2) 中的单位根恰好为 $e^{2\pi i/N}$」。 -/
theorem exp_root_two_a_N {a N : ℕ} (ha : 1 ≤ a) (hN : 1 ≤ N) :
    Complex.exp (4 * π * Complex.I * a / (2 * a * N : ℕ)) = Complex.exp (2 * π * Complex.I / N) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  congr 1
  push_cast
  field_simp
  ring

/-- 辅助：$|1+z|\ge1/2$ 与 $\operatorname{Re}(1+z)\ge1/2$（$|z|\le1/2$）。 -/
theorem s4b_one_add_facts {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : 1 / 2 ≤ ‖1 + z‖ ∧ 1 / 2 ≤ (1 + z).re := by
  have h1 := norm_sub_le (1 + z) z
  simp only [add_sub_cancel_right, norm_one] at h1
  have h2 := Complex.abs_re_le_norm z
  rw [abs_le] at h2
  constructor
  · linarith
  · simp only [Complex.add_re, Complex.one_re]
    linarith [h2.1]

/-! ### 第 123 至 129 行：$G_N$ 的界 -/

/-- 「它在闭圆盘 $|z|\le1/2$ 的某邻域内全纯」。 -/
theorem gN_differentiableOn (P : ℕ → ℤ →₀ ℂ) (H : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ ρ : ℝ, 1 / 2 < ρ ∧ DifferentiableOn ℂ (gN P H N) (Metric.ball 0 ρ) := by
  refine ⟨1, by norm_num, fun z hz => ?_⟩
  have hz1 : ‖z‖ < 1 := by simpa using hz
  have hne : (1 + z) ≠ 0 := by
    intro h
    have hz' : z = -1 := by linear_combination h
    rw [hz'] at hz1
    norm_num at hz1
  have hNz : (N : ℂ) * (1 + z) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (show N ≠ 0 by omega)) hne
  have hE : DifferentiableAt ℂ (fun y : ℂ => Complex.exp (2 * π * Complex.I / (N * (1 + y)))) z := by
    apply DifferentiableAt.cexp
    apply DifferentiableAt.div (differentiableAt_const _)
    · exact DifferentiableAt.mul (differentiableAt_const _)
        ((differentiableAt_const _).add differentiableAt_id)
    · exact hNz
  have hL : DifferentiableAt ℂ
      (fun y : ℂ => laurentEval (P N) (Complex.exp (2 * π * Complex.I / (N * (1 + y))))) z := by
    unfold laurentEval Finsupp.sum
    apply DifferentiableAt.fun_sum
    intro k _
    apply DifferentiableAt.mul (differentiableAt_const _)
    exact DifferentiableAt.zpow hE (Or.inl (Complex.exp_ne_zero _))
  have hX : DifferentiableAt ℂ (fun y : ℂ => Complex.exp (-((H : ℂ) * N * (1 + y)))) z := by
    apply DifferentiableAt.cexp
    fun_prop
  apply DifferentiableAt.differentiableWithinAt
  unfold gN
  exact hX.mul hL

/-- 「在此闭圆盘上 $|1/(1+z)|\le2$ 且 $\operatorname{Re}(1+z)>0$」。 -/
theorem disk_facts {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : ‖1 / (1 + z)‖ ≤ 2 ∧ 0 < (1 + z).re := by
  obtain ⟨h1, h2⟩ := s4b_one_add_facts hz
  constructor
  · rw [norm_div, norm_one, div_le_iff₀ (by linarith)]
    linarith
  · linarith

/-- 「故 $|e^{-HN(1+z)}|\le1$」（$H\ge0$）。 -/
theorem norm_exp_neg_le_one {H : ℝ} (hH : 0 ≤ H) (N : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.exp (-((H : ℂ) * N * (1 + z)))‖ ≤ 1 := by
  obtain ⟨_, h2⟩ := s4b_one_add_facts hz
  have e : -((H : ℂ) * N * (1 + z)) = -(((H * N : ℝ) : ℂ) * (1 + z)) := by
    push_cast
    ring
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hpos : 0 ≤ H * N := mul_nonneg hH hN
  have h3 : (0 : ℝ) ≤ 1 + z.re := by
    simp only [Complex.add_re, Complex.one_re] at h2
    linarith
  have h4 : (-(((H * N : ℝ) : ℂ) * (1 + z))).re = -((H * N) * (1 + z.re)) := by
    simp [Complex.mul_re]
  rw [e, Complex.norm_exp]
  apply Real.exp_le_one_iff.2
  rw [h4]
  nlinarith [mul_nonneg hpos h3]

/-- 「每个单项 $t^k$ 的模至多为 $e^{4\pi D'_0N}$」（$|k|\le D'_0N^2$）。 -/
theorem norm_monomial_le {D₀ : ℝ} {N : ℕ} (hN : 1 ≤ N) {k : ℤ} (hk : |(k : ℝ)| ≤ D₀ * (N : ℝ) ^ 2)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.exp (2 * π * Complex.I / (N * (1 + z))) ^ k‖ ≤ Real.exp (4 * π * D₀ * N) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨h1, _⟩ := s4b_one_add_facts hz
  have hw : (N : ℝ) / 2 ≤ ‖(N : ℂ) * (1 + z)‖ := by
    rw [norm_mul, Complex.norm_natCast]
    nlinarith
  have hwpos : (0 : ℝ) < ‖(N : ℂ) * (1 + z)‖ := by linarith [show (0 : ℝ) < N / 2 by positivity]
  rw [← Complex.exp_int_mul, Complex.norm_exp]
  apply Real.exp_le_exp.2
  have hk' : |(k : ℝ)| ≤ D₀ * (N : ℝ) ^ 2 := hk
  calc ((k : ℂ) * (2 * π * Complex.I / (N * (1 + z)))).re
      ≤ ‖(k : ℂ) * (2 * π * Complex.I / (N * (1 + z)))‖ := Complex.re_le_norm _
    _ = |(k : ℝ)| * (2 * π / ‖(N : ℂ) * (1 + z)‖) := by
        rw [norm_mul, norm_div]
        simp [norm_mul, abs_of_pos Real.pi_pos]
    _ ≤ (D₀ * (N : ℝ) ^ 2) * (2 * π / ((N : ℝ) / 2)) := by
        apply mul_le_mul hk' _ (by positivity) (le_trans (abs_nonneg _) hk')
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hw
    _ = 4 * π * D₀ * N := by
        field_simp
        ring

/-- 「记 $M=\log A_0+4\pi D'_0$，则 $|G_N(z)|\le e^{MN}$」（$|z|\le1/2$，系数满足 Garoufalidis–Lê 的两条界）。 -/
theorem norm_gN_le {P : ℕ → ℤ →₀ ℂ} {A₀ D₀ H : ℝ} {N : ℕ} (hN : 1 ≤ N) (hH : 0 ≤ H) (hA : 1 ≤ A₀)
    (hsupp : ∀ k ∈ (P N).support, |(k : ℝ)| ≤ D₀ * (N : ℝ) ^ 2) (hsum : (P N).sum (fun _ c => ‖c‖) ≤ A₀ ^ N)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖gN P H N z‖ ≤ Real.exp ((Real.log A₀ + 4 * π * D₀) * N) := by
  have hE := norm_exp_neg_le_one hH N hz
  have hbound : ∀ k ∈ (P N).support,
      ‖Complex.exp (2 * π * Complex.I / (N * (1 + z))) ^ k‖ ≤ Real.exp (4 * π * D₀ * N) :=
    fun k hk => norm_monomial_le hN (hsupp k hk) hz
  have hL : ‖laurentEval (P N) (Complex.exp (2 * π * Complex.I / (N * (1 + z))))‖
      ≤ (P N).sum (fun _ c => ‖c‖) * Real.exp (4 * π * D₀ * N) := by
    unfold laurentEval Finsupp.sum
    calc _ ≤ ∑ k ∈ (P N).support, ‖(P N) k * Complex.exp (2 * π * Complex.I / (N * (1 + z))) ^ k‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ (P N).support, ‖(P N) k‖ * Real.exp (4 * π * D₀ * N) :=
          Finset.sum_le_sum fun k hk => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hbound k hk) (norm_nonneg _)
      _ = (∑ k ∈ (P N).support, ‖(P N) k‖) * Real.exp (4 * π * D₀ * N) :=
          (Finset.sum_mul _ _ _).symm
  have hA0eq : Real.exp (Real.log A₀ * N) = A₀ ^ N := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by linarith)]
  have hexp : A₀ ^ N * Real.exp (4 * π * D₀ * N) = Real.exp ((Real.log A₀ + 4 * π * D₀) * N) := by
    rw [add_mul, Real.exp_add, hA0eq]
  unfold gN
  rw [norm_mul]
  calc ‖Complex.exp (-((H : ℂ) * N * (1 + z)))‖ *
        ‖laurentEval (P N) (Complex.exp (2 * π * Complex.I / (N * (1 + z))))‖
      ≤ 1 * ((P N).sum (fun _ c => ‖c‖) * Real.exp (4 * π * D₀ * N)) :=
        mul_le_mul hE (le_trans hL le_rfl) (norm_nonneg _) zero_le_one |>.trans_eq' rfl |> fun h => by
          exact mul_le_mul hE hL (norm_nonneg _) zero_le_one
    _ ≤ 1 * (A₀ ^ N * Real.exp (4 * π * D₀ * N)) := by
        rw [one_mul, one_mul]
        exact mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le
    _ = Real.exp ((Real.log A₀ + 4 * π * D₀) * N) := by
        rw [one_mul, hexp]

/-- 辅助：节点下标的分量范围。 -/
theorem s4b_mem_nodeIdx {N : ℕ} {x : Bool × ℕ} (hx : x ∈ nodeIdx N) : 1 ≤ x.2 ∧ x.2 ≤ N := by
  unfold nodeIdx at hx
  have := (Finset.mem_product.1 hx).2
  simpa [Finset.mem_Icc] using this

/-- 辅助：$|u_j^\pm|<1/a$（$a\ge1$、$1\le j\le N$）。 -/
theorem s4b_abs_nodeU_lt {a N : ℕ} (ha : 1 ≤ a) (hN : 1 ≤ N) {x : Bool × ℕ} (hx : x ∈ nodeIdx N) :
    |nodeU a N x.1 x.2| < 1 / a := by
  obtain ⟨s, j⟩ := x
  obtain ⟨hj1, hjN⟩ := s4b_mem_nodeIdx hx
  have ha' : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hjN' : (j : ℝ) ≤ N := by exact_mod_cast hjN
  have hq : 0 < ((j : ℝ) - 1 / 2) / (a * N) := div_pos (by linarith) (by positivity)
  have hlt : ((j : ℝ) - 1 / 2) / (a * N) < 1 / a := by
    rw [div_lt_div_iff₀ (by positivity) ha']
    nlinarith
  cases s
  · have e : nodeU a N false j = -(((j : ℝ) - 1 / 2) / (a * N)) := by
      unfold nodeU
      simp only [Bool.false_eq_true, ite_false]
      ring
    rw [e, abs_neg, abs_of_pos hq]
    exact hlt
  · have e : nodeU a N true j = ((j : ℝ) - 1 / 2) / (a * N) := by
      unfold nodeU
      simp only [ite_true]
      ring
    rw [e, abs_of_pos hq]
    exact hlt

/-- 辅助：$1+u_j^\pm>0$（$a\ge1$、$1\le j\le N$）。 -/
theorem s4b_one_add_nodeU_pos {a N : ℕ} (ha : 1 ≤ a) (hN : 1 ≤ N) {x : Bool × ℕ} (hx : x ∈ nodeIdx N) :
    0 < 1 + nodeU a N x.1 x.2 := by
  obtain ⟨s, j⟩ := x
  obtain ⟨hj1, hjN⟩ := s4b_mem_nodeIdx hx
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hjN' : (j : ℝ) ≤ N := by exact_mod_cast hjN
  have hAN : (N : ℝ) ≤ a * N := by nlinarith
  have hq : 0 ≤ ((j : ℝ) - 1 / 2) / (a * N) := div_nonneg (by linarith) (by positivity)
  have hlt : ((j : ℝ) - 1 / 2) / (a * N) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  cases s
  · have e : nodeU a N false j = -(((j : ℝ) - 1 / 2) / (a * N)) := by
      unfold nodeU
      simp only [Bool.false_eq_true, ite_false]
      ring
    rw [e]
    linarith
  · have e : nodeU a N true j = ((j : ℝ) - 1 / 2) / (a * N) := by
      unfold nodeU
      simp only [ite_true]
      ring
    rw [e]
    linarith

/-! ### 第 131 至 137 行：节点 -/

/-- 「先选定仅依赖于 $K$ 的 $2$ 的幂 $a\ge4$，使 $e^M(2/(a-2))^2<1$」。 -/
theorem exists_pow_two_choice (M : ℝ) : ∃ a : ℕ, IsPowTwoGe4 a ∧ Real.exp M * (2 / ((a : ℝ) - 2)) ^ 2 < 1 := by
  have htpos : 0 < Real.exp M := Real.exp_pos M
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * Real.exp M + 4) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨2 ^ (n + 2), ⟨n + 2, by omega, rfl⟩, ?_⟩
  have hbig : 2 * Real.exp M + 4 ≤ ((2 ^ (n + 2) : ℕ) : ℝ) := by
    have h1 : (2 : ℝ) ^ n ≤ 2 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    push_cast
    linarith
  have hsq : (2 * Real.exp M + 2) ^ 2 ≤ (((2 ^ (n + 2) : ℕ) : ℝ) - 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  rw [div_pow, ← mul_div_assoc, div_lt_one (by nlinarith)]
  nlinarith

/-- 「$r_j^\pm=2aN(1+u_j^\pm)=2aN\pm(2j-1)$」。 -/
theorem rNode_eq {a N : ℕ} (ha : 1 ≤ a) (hN : 1 ≤ N) {x : Bool × ℕ} (hx : x ∈ nodeIdx N) :
    (rNode a N x.1 x.2 : ℝ) = 2 * a * N * (1 + nodeU a N x.1 x.2) := by
  obtain ⟨s, j⟩ := x
  obtain ⟨hj1, hjN⟩ := s4b_mem_nodeIdx hx
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hT : N ≤ a * N := Nat.le_mul_of_pos_left N (by omega)
  have h1 : ((2 * j - 1 : ℕ) : ℝ) = 2 * (j : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  cases s
  · have hsub : 2 * j - 1 ≤ 2 * a * N := by
      rw [mul_assoc]
      omega
    have e : rNode a N false j = 2 * a * N - (2 * j - 1) := by
      unfold rNode
      simp
    rw [e, Nat.cast_sub hsub, h1]
    unfold nodeU
    simp only [Bool.false_eq_true, ite_false]
    push_cast
    field_simp
    ring
  · have e : rNode a N true j = 2 * a * N + (2 * j - 1) := by
      unfold rNode
      simp
    rw [e, Nat.cast_add, h1]
    unfold nodeU
    simp only [ite_true]
    push_cast
    field_simp

/-- 「这些 $r_j^\pm$ 均为与 $a$ 互素的奇数」（$a$ 为 $2$ 的幂）。 -/
theorem rNode_odd_coprime {a N : ℕ} (ha : IsPowTwoGe4 a) {x : Bool × ℕ} (hx : x ∈ nodeIdx N) :
    Odd (rNode a N x.1 x.2) ∧ Nat.Coprime a (rNode a N x.1 x.2) := by
  obtain ⟨k, _, rfl⟩ := ha
  obtain ⟨s, j⟩ := x
  obtain ⟨hj1, hjN⟩ := s4b_mem_nodeIdx hx
  have hT : N ≤ 2 ^ k * N := Nat.le_mul_of_pos_left N (by positivity)
  have hodd : Odd (rNode (2 ^ k) N s j) := by
    have e2 : 2 * 2 ^ k * N = 2 * (2 ^ k * N) := by ring
    cases s
    · have hsub : 2 * j - 1 ≤ 2 * 2 ^ k * N := by
        rw [e2]
        omega
      have e : rNode (2 ^ k) N false j = 2 * 2 ^ k * N - (2 * j - 1) := by
        unfold rNode
        simp
      rw [e, Nat.odd_iff, e2]
      generalize 2 ^ k * N = T at *
      omega
    · have e : rNode (2 ^ k) N true j = 2 * 2 ^ k * N + (2 * j - 1) := by
        unfold rNode
        simp
      rw [e, Nat.odd_iff, e2]
      generalize 2 ^ k * N = T at *
      omega
  exact ⟨hodd, Nat.Coprime.pow_left k (Nat.coprime_two_left.2 hodd)⟩

/-- 「满足 $r_j^\pm\ge(2a-2)N+1\ge2N+1$ 与 $r_j^\pm=O_a(N)$」；$O_a(N)$ 取显式界 $r_j^\pm\le(2a+2)N$。 -/
theorem rNode_bounds {a N : ℕ} (ha : 2 ≤ a) {x : Bool × ℕ} (hx : x ∈ nodeIdx N) :
    (2 * a - 2) * N + 1 ≤ rNode a N x.1 x.2 ∧ 2 * N + 1 ≤ (2 * a - 2) * N + 1 ∧
      rNode a N x.1 x.2 ≤ (2 * a + 2) * N := by
  obtain ⟨s, j⟩ := x
  obtain ⟨hj1, hjN⟩ := s4b_mem_nodeIdx hx
  have e1 : (2 * a - 2) * N + 2 * N = 2 * (a * N) := by
    obtain ⟨u, rfl⟩ : ∃ u, a = u + 2 := ⟨a - 2, by omega⟩
    rw [show 2 * (u + 2) - 2 = 2 * u + 2 by omega]
    ring
  have e2 : (2 * a + 2) * N = 2 * (a * N) + 2 * N := by ring
  have e3 : 2 * N + 1 ≤ (2 * a - 2) * N + 1 := by
    have : 2 * N ≤ (2 * a - 2) * N := Nat.mul_le_mul_right N (by omega)
    omega
  cases s
  · have e : rNode a N false j = 2 * (a * N) - (2 * j - 1) := by
      unfold rNode
      simp only [Bool.false_eq_true, ite_false]
      rw [mul_assoc]
    rw [e]
    generalize (2 * a - 2) * N = X at *
    generalize a * N = T at *
    refine ⟨by omega, e3, by omega⟩
  · have e : rNode a N true j = 2 * (a * N) + (2 * j - 1) := by
      unfold rNode
      simp only [ite_true]
      rw [mul_assoc]
    rw [e]
    generalize (2 * a - 2) * N = X at *
    generalize a * N = T at *
    refine ⟨by omega, e3, by omega⟩

/-- 「代入 (2.2) 后，指数 $Hr_j^\pm/(2a)=HN(1+u_j^\pm)$」。 -/
theorem exponent_cancel (H : ℝ) {a N : ℕ} (ha : 1 ≤ a) (hN : 1 ≤ N) {x : Bool × ℕ} (hx : x ∈ nodeIdx N) :
    H * rNode a N x.1 x.2 / (2 * a) = H * N * (1 + nodeU a N x.1 x.2) := by
  have h := rNode_eq ha hN hx
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  rw [h]
  field_simp

/-- 节点处 (2.2) 的单位根与 $G_N$ 的自变量对应：$e^{4\pi ia/r_j^\pm}=\exp\frac{2\pi i}{N(1+u_j^\pm)}$。 -/
theorem eval_point_node {a N : ℕ} (ha : 1 ≤ a) (hN : 1 ≤ N) {x : Bool × ℕ} (hx : x ∈ nodeIdx N) :
    Complex.exp (4 * π * Complex.I * a / (rNode a N x.1 x.2 : ℕ)) =
      Complex.exp (2 * π * Complex.I / (N * (1 + (nodeU a N x.1 x.2 : ℂ)))) := by
  have hc : ((rNode a N x.1 x.2 : ℕ) : ℂ) = 2 * a * N * (1 + (nodeU a N x.1 x.2 : ℂ)) := by
    have h := rNode_eq ha hN hx
    exact_mod_cast h
  have hpos : 0 < 1 + nodeU a N x.1 x.2 := s4b_one_add_nodeU_pos ha hN hx
  have hne : (1 + (nodeU a N x.1 x.2 : ℂ)) ≠ 0 := by
    have : ((1 + nodeU a N x.1 x.2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    simpa using this
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [hc]
  congr 1
  field_simp
  ring

/-- 「……恰好被 $G_N$ 中的归一化因子抵消，故所有节点上均有 $|G_N(u_j^\pm)|\le C''_aN^{p_a}$」
（$N$ 充分大，使 $r_j^\pm$ 落入 (2.2) 的「$r$ 充分大」范围）。 -/
theorem norm_gN_node_le (D : KnotData) (lit : Sec2Literature D) (au : Sec2Author D)
    {c : ℝ} (hc : 0 ≤ c) {a : ℕ} (ha : IsPowTwoGe4 a) {Ca ba : ℝ} {r₀ : ℕ} (h6j : SixjBoundAt D c a Ca ba r₀) :
    ∃ C'' p : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N → ∀ x ∈ nodeIdx N,
      ‖gN D.coeffP (hConst c D.T) N (nodeU a N x.1 x.2)‖ ≤ C'' * (N : ℝ) ^ p := by
  obtain ⟨C', p, r₁, hEq⟩ := eq_two_two D lit au hc ha h6j
  have ha1 : 1 ≤ a := by
    obtain ⟨k, _, hak⟩ := ha
    rw [hak]
    exact Nat.one_le_two_pow
  have ha2 : 2 ≤ a := by
    obtain ⟨k, hk, hak⟩ := ha
    rw [hak]
    calc 2 ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have ha2R : (2 : ℝ) ≤ a := by exact_mod_cast ha2
  have ha0 : (0 : ℝ) < a := by linarith
  set K : ℝ := (2 * (a : ℝ) + 2) ^ p + (2 : ℝ) ^ p with hK
  refine ⟨max C' 0 * K, p, r₁, fun N hN hN1 x hx => ?_⟩
  obtain ⟨s, j⟩ := x
  dsimp only
  have hodd : Odd (rNode a N s j) := (rNode_odd_coprime ha hx).1
  have hr_ge : r₁ ≤ rNode a N s j := by
    obtain ⟨hr1, hr2, _⟩ := rNode_bounds ha2 hx
    dsimp only at hr1 hr2
    omega
  have hN_le : N ≤ (rNode a N s j - 1) / 2 := by
    obtain ⟨hr1, hr2, _⟩ := rNode_bounds ha2 hx
    dsimp only at hr1 hr2
    omega
  have hbound := hEq (rNode a N s j) hr_ge hodd N hN1 hN_le
  rw [eval_point_node ha1 hN1 hx] at hbound
  have hexpY := exponent_cancel (hConst c D.T) ha1 hN1 hx
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hrR : (rNode a N s j : ℝ) = 2 * (a : ℝ) * N * (1 + nodeU a N s j) := rNode_eq ha1 hN1 hx
  have hu : |nodeU a N s j| < 1 / a := s4b_abs_nodeU_lt ha1 hN1 hx
  have hau : |(a : ℝ) * nodeU a N s j| < 1 := by
    rw [abs_mul, abs_of_pos ha0]
    calc (a : ℝ) * |nodeU a N s j| < a * (1 / a) := mul_lt_mul_of_pos_left hu ha0
      _ = 1 := by field_simp
  obtain ⟨hau1, hau2⟩ := abs_lt.1 hau
  have hratio : (rNode a N s j : ℝ) / N = 2 * (a : ℝ) * (1 + nodeU a N s j) := by
    rw [hrR]
    field_simp
  have hq_lo : (2 : ℝ) ≤ (rNode a N s j : ℝ) / N := by
    rw [hratio]
    nlinarith
  have hq_hi : (rNode a N s j : ℝ) / N ≤ 2 * (a : ℝ) + 2 := by
    rw [hratio]
    nlinarith
  have hq0 : (0 : ℝ) ≤ (rNode a N s j : ℝ) / N := by linarith
  have hqp : ((rNode a N s j : ℝ) / N) ^ p ≤ K := by
    rw [hK]
    have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ p := Real.rpow_nonneg (by norm_num) p
    have h1p : (0 : ℝ) ≤ (2 * (a : ℝ) + 2) ^ p := Real.rpow_nonneg (by positivity) p
    rcases le_total 0 p with hp | hp
    · have := Real.rpow_le_rpow hq0 hq_hi hp
      linarith
    · have := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 2) hq_lo hp
      linarith
  have hpow : (rNode a N s j : ℝ) ^ p ≤ (N : ℝ) ^ p * K := by
    have hsplit : (rNode a N s j : ℝ) = (N : ℝ) * ((rNode a N s j : ℝ) / N) := by
      field_simp
    rw [hsplit, Real.mul_rpow hN0.le hq0]
    exact mul_le_mul_of_nonneg_left hqp (Real.rpow_nonneg hN0.le p)
  have hEnorm : ‖Complex.exp (-(((hConst c D.T : ℝ) : ℂ) * (N : ℂ) * (1 + ((nodeU a N s j : ℝ) : ℂ))))‖
      = Real.exp (-(hConst c D.T * N * (1 + nodeU a N s j))) := by
    rw [Complex.norm_exp]
    congr 1
    simp
  have hYX : Real.exp (-(hConst c D.T * N * (1 + nodeU a N s j))) *
      Real.exp (hConst c D.T * (rNode a N s j : ℝ) / (2 * (a : ℝ))) = 1 := by
    rw [hexpY, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  unfold gN
  rw [norm_mul, hEnorm]
  calc Real.exp (-(hConst c D.T * N * (1 + nodeU a N s j))) *
        ‖laurentEval (D.coeffP N) (Complex.exp (2 * π * Complex.I / (N * (1 + (nodeU a N s j : ℂ)))))‖
      ≤ Real.exp (-(hConst c D.T * N * (1 + nodeU a N s j))) *
          (C' * (rNode a N s j : ℝ) ^ p *
            Real.exp (hConst c D.T * (rNode a N s j : ℝ) / (2 * (a : ℝ)))) :=
        mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
    _ = C' * (rNode a N s j : ℝ) ^ p *
          (Real.exp (-(hConst c D.T * N * (1 + nodeU a N s j))) *
            Real.exp (hConst c D.T * (rNode a N s j : ℝ) / (2 * (a : ℝ)))) := by ring
    _ = C' * (rNode a N s j : ℝ) ^ p := by rw [hYX, mul_one]
    _ ≤ max C' 0 * (rNode a N s j : ℝ) ^ p :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C' 0 * ((N : ℝ) ^ p * K) :=
        mul_le_mul_of_nonneg_left hpow (le_max_right _ _)
    _ = max C' 0 * K * (N : ℝ) ^ p := by ring

/-! ### 第 139 至 142 行：插值误差 -/

/-- 「由于 $|u_j^\pm|<1/a$」。 -/
theorem abs_nodeU_lt {a N : ℕ} (ha : 1 ≤ a) (hN : 1 ≤ N) {x : Bool × ℕ} (hx : x ∈ nodeIdx N) :
    |nodeU a N x.1 x.2| < 1 / a := by
  obtain ⟨s, j⟩ := x
  obtain ⟨hj1, hjN⟩ := s4b_mem_nodeIdx hx
  have ha' : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hjN' : (j : ℝ) ≤ N := by exact_mod_cast hjN
  have hq : 0 < ((j : ℝ) - 1 / 2) / (a * N) := div_pos (by linarith) (by positivity)
  have hlt : ((j : ℝ) - 1 / 2) / (a * N) < 1 / a := by
    rw [div_lt_div_iff₀ (by positivity) ha']
    nlinarith
  cases s
  · have e : nodeU a N false j = -(((j : ℝ) - 1 / 2) / (a * N)) := by
      unfold nodeU
      simp only [Bool.false_eq_true, if_false]
      ring
    rw [e, abs_neg, abs_of_pos hq]
    exact hlt
  · have e : nodeU a N true j = ((j : ℝ) - 1 / 2) / (a * N) := by
      unfold nodeU
      simp only [if_true]
      ring
    rw [e, abs_of_pos hq]
    exact hlt

/-- 「在圆周 $|z|=1/2$ 上有 $|\Omega(0)/\Omega(z)|\le(2/(a-2))^{2N}$」（$a\ge3$）。 -/
theorem omega_ratio_le {a N : ℕ} (ha : 3 ≤ a) (hN : 1 ≤ N) {z : ℂ} (hz : ‖z‖ = 1 / 2) :
    ‖omegaC a N 0 / omegaC a N z‖ ≤ (2 / ((a : ℝ) - 2)) ^ (2 * N) := by
  have ha' : (3 : ℝ) ≤ a := by exact_mod_cast ha
  have hcard : (nodeIdx N).card = 2 * N := by
    unfold nodeIdx
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, Nat.card_Icc]
    omega
  have hu : ∀ x ∈ nodeIdx N, |nodeU a N x.1 x.2| ≤ 1 / a := fun x hx =>
    (abs_nodeU_lt (by omega) hN hx).le
  have hpos : (0 : ℝ) < 1 / 2 - 1 / (a : ℝ) := by
    have : 1 / (a : ℝ) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hnum : ‖omegaC a N 0‖ ≤ (1 / (a : ℝ)) ^ (2 * N) := by
    unfold omegaC
    rw [norm_prod, ← hcard, ← Finset.prod_const]
    apply Finset.prod_le_prod₀ (fun x _ => norm_nonneg _)
    intro x hx
    rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact hu x hx
  have hden : (1 / 2 - 1 / (a : ℝ)) ^ (2 * N) ≤ ‖omegaC a N z‖ := by
    unfold omegaC
    rw [norm_prod, ← hcard, ← Finset.prod_const]
    apply Finset.prod_le_prod₀ (fun _ _ => hpos.le)
    intro x hx
    have h1 := norm_sub_norm_le z (nodeU a N x.1 x.2 : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, hz] at h1
    linarith [hu x hx]
  have hzpos : (0 : ℝ) < (1 / 2 - 1 / (a : ℝ)) ^ (2 * N) := by positivity
  have ha2 : (a : ℝ) - 2 ≠ 0 := by intro h; linarith
  have ha0 : (a : ℝ) ≠ 0 := by intro h; linarith
  rw [norm_div]
  calc ‖omegaC a N 0‖ / ‖omegaC a N z‖
      ≤ (1 / (a : ℝ)) ^ (2 * N) / (1 / 2 - 1 / (a : ℝ)) ^ (2 * N) := by
        gcongr
    _ = (2 / ((a : ℝ) - 2)) ^ (2 * N) := by
        rw [← div_pow]
        congr 1
        field_simp

/-- 辅助：节点下标集有 $2N$ 个元素。 -/
theorem s4b_card_nodeIdx (N : ℕ) : (nodeIdx N).card = 2 * N := by
  unfold nodeIdx
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, Nat.card_Icc]
  omega

/-- 辅助：$aN\,u_j^\pm=\pm(j-1/2)$（$a,N\ge1$）。 -/
theorem s4b_nodeU_mul {a N : ℕ} (ha : 1 ≤ a) (hN : 1 ≤ N) (s : Bool) (j : ℕ) :
    nodeU a N s j * (a * N) = (if s then 1 else -1) * ((j : ℝ) - 1 / 2) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold nodeU
  field_simp

/-- 辅助：节点不为 $0$。 -/
theorem s4b_nodeU_ne_zero {a N : ℕ} (ha : 1 ≤ a) (hN : 1 ≤ N) {x : Bool × ℕ} (hx : x ∈ nodeIdx N) :
    (nodeU a N x.1 x.2 : ℂ) ≠ 0 := by
  obtain ⟨s, j⟩ := x
  obtain ⟨hj1, -⟩ := s4b_mem_nodeIdx hx
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  intro h
  have h0 : nodeU a N s j = 0 := by exact_mod_cast h
  have e := s4b_nodeU_mul ha hN s j
  rw [h0, zero_mul] at e
  cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true] at e <;> linarith

/-- 辅助：节点两两不同。 -/
theorem s4b_nodeU_injOn {a N : ℕ} (ha : 1 ≤ a) (hN : 1 ≤ N) :
    Set.InjOn (fun x : Bool × ℕ => (nodeU a N x.1 x.2 : ℂ)) (nodeIdx N) := by
  rintro ⟨s, j⟩ hx ⟨t, k⟩ hy hxy
  have hxy' : nodeU a N s j = nodeU a N t k := Complex.ofReal_injective hxy
  obtain ⟨hj1, -⟩ := s4b_mem_nodeIdx hx
  obtain ⟨hk1, -⟩ := s4b_mem_nodeIdx hy
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have e := s4b_nodeU_mul ha hN s j
  rw [hxy', s4b_nodeU_mul ha hN t k] at e
  cases s <;> cases t <;> simp only [Bool.false_eq_true, ite_false, ite_true] at e
  · have : (j : ℝ) = k := by linarith
    simp only [Prod.mk.injEq, true_and]
    exact_mod_cast this
  · linarith
  · linarith
  · have : (j : ℝ) = k := by linarith
    simp only [Prod.mk.injEq, true_and]
    exact_mod_cast this

/-- 辅助：$\|u_j^\pm\|<1/2$（$a\ge3$），节点在积分圆内。 -/
theorem s4b_norm_nodeU_lt_half {a N : ℕ} (ha : 3 ≤ a) (hN : 1 ≤ N) {x : Bool × ℕ} (hx : x ∈ nodeIdx N) :
    ‖(nodeU a N x.1 x.2 : ℂ)‖ < 1 / 2 := by
  have ha' : (3 : ℝ) ≤ a := by exact_mod_cast ha
  have h := abs_nodeU_lt (show 1 ≤ a by omega) hN hx
  have : 1 / (a : ℝ) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  rw [Complex.norm_real, Real.norm_eq_abs]
  linarith

/-- 辅助：中心权重写成复数乘积。 -/
theorem s4b_centerWeight_cast (a N : ℕ) (x : Bool × ℕ) :
    (centerWeight a N x : ℂ) = ∏ y ∈ (nodeIdx N).erase x,
      (0 - (nodeU a N y.1 y.2 : ℂ)) / ((nodeU a N x.1 x.2 : ℂ) - (nodeU a N y.1 y.2 : ℂ)) := by
  unfold centerWeight
  push_cast
  rfl

/-- 辅助（Lagrange 插值的多项式恒等式）：$\Omega(z)-\Omega(0)=z\sum_xw_x\prod_{y\ne x}(z-u_y)$。
两边之差是次数不超过 $2N$ 的多项式，在 $0$ 与 $2N$ 个节点上为零，故恒为零。 -/
theorem s4b_omega_lagrange {a N : ℕ} (ha : 1 ≤ a) (hN : 1 ≤ N) (z : ℂ) :
    omegaC a N z - omegaC a N 0 =
      z * ∑ x ∈ nodeIdx N, (centerWeight a N x : ℂ) *
        ∏ y ∈ (nodeIdx N).erase x, (z - (nodeU a N y.1 y.2 : ℂ)) := by
  classical
  set u : Bool × ℕ → ℂ := fun x => (nodeU a N x.1 x.2 : ℂ) with hu
  set S := nodeIdx N with hS
  have hinj : Set.InjOn u S := s4b_nodeU_injOn ha hN
  let P : Polynomial ℂ := ∏ x ∈ S, (Polynomial.X - Polynomial.C (u x)) - Polynomial.C (omegaC a N 0) -
      Polynomial.X * ∑ x ∈ S, Polynomial.C (centerWeight a N x : ℂ) *
        ∏ y ∈ S.erase x, (Polynomial.X - Polynomial.C (u y))
  have hevalP : ∀ w, P.eval w = omegaC a N w - omegaC a N 0 -
      w * ∑ x ∈ S, (centerWeight a N x : ℂ) * ∏ y ∈ S.erase x, (w - u y) := by
    intro w
    simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_finsetSum, omegaC, u, S]
  have hcard := s4b_card_nodeIdx N
  have hprod_deg : ∀ T : Finset (Bool × ℕ),
      (∏ y ∈ T, (Polynomial.X - Polynomial.C (u y))).natDegree ≤ T.card := by
    intro T
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ y ∈ T, (Polynomial.X - Polynomial.C (u y)).natDegree
        ≤ ∑ _y ∈ T, 1 :=
          Finset.sum_le_sum (f := fun y => (Polynomial.X - Polynomial.C (u y)).natDegree)
            fun y _ => Polynomial.natDegree_X_sub_C_le _
      _ = T.card := by simp
  have hdeg : P.natDegree ≤ 2 * N := by
    have h1 : (∏ x ∈ S, (Polynomial.X - Polynomial.C (u x))).natDegree ≤ 2 * N :=
      (hprod_deg S).trans hcard.le
    have h2 : (Polynomial.X * ∑ x ∈ S, Polynomial.C (centerWeight a N x : ℂ) *
        ∏ y ∈ S.erase x, (Polynomial.X - Polynomial.C (u y))).natDegree ≤ 2 * N := by
      refine Polynomial.natDegree_mul_le.trans ?_
      have hs : (∑ x ∈ S, Polynomial.C (centerWeight a N x : ℂ) *
          ∏ y ∈ S.erase x, (Polynomial.X - Polynomial.C (u y))).natDegree ≤ 2 * N - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun x hx => ?_
        refine (Polynomial.natDegree_C_mul_le _ _).trans ((hprod_deg _).trans ?_)
        rw [Finset.card_erase_of_mem hx, hcard]
      have hX := Polynomial.natDegree_X_le (R := ℂ)
      omega
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ h2)
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le h1 ?_)
    rw [Polynomial.natDegree_C]
    omega
  have hroot0 : P.eval 0 = 0 := by
    rw [hevalP]
    ring
  have hrootu : ∀ x ∈ S, P.eval (u x) = 0 := by
    intro x hx
    rw [hevalP]
    have hΩ : omegaC a N (u x) = 0 :=
      Finset.prod_eq_zero hx (sub_self _)
    have hsum : ∑ x' ∈ S, (centerWeight a N x' : ℂ) * ∏ y ∈ S.erase x', (u x - u y)
        = ∏ y ∈ S.erase x, (0 - u y) := by
      rw [Finset.sum_eq_single x]
      · rw [s4b_centerWeight_cast, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun y hy => ?_
        have hne : u x - u y ≠ 0 := by
          rw [sub_ne_zero]
          intro h
          exact (Finset.ne_of_mem_erase hy) (hinj (Finset.mem_of_mem_erase hy) hx h.symm)
        exact div_mul_cancel₀ _ hne
      · intro x' _ hx'
        rw [Finset.prod_eq_zero (i := x) (Finset.mem_erase.2 ⟨fun h => hx' h.symm, hx⟩) (sub_self _),
          mul_zero]
      · intro h
        exact absurd hx h
    have hΩ0 : omegaC a N 0 = (0 - u x) * ∏ y ∈ S.erase x, (0 - u y) :=
      (Finset.mul_prod_erase S (fun y => 0 - u y) hx).symm
    rw [hΩ, hsum, hΩ0]
    ring
  have hP : P = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P (insert 0 (S.image u)) ?_ ?_
    · intro w hw
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact hroot0
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
        exact hrootu x hx
    · have h0 : (0 : ℂ) ∉ S.image u := by
        intro h
        obtain ⟨x, hx, hx0⟩ := Finset.mem_image.1 h
        exact s4b_nodeU_ne_zero ha hN hx hx0
      rw [Finset.card_insert_of_notMem h0, Finset.card_image_of_injOn hinj, hcard]
      omega
  have := hevalP z
  rw [hP, Polynomial.eval_zero] at this
  linear_combination -this

/-- 辅助（部分分式）：圆周 $|z|=1/2$ 上
$\frac{G(z)\Omega(0)}{z\Omega(z)}=\frac{G(z)}{z}-\sum_xw_x\frac{G(z)}{z-u_x}$。 -/
theorem s4b_partial_fraction {G : ℂ → ℂ} {a N : ℕ} (ha : 3 ≤ a) (hN : 1 ≤ N) {z : ℂ} (hz : ‖z‖ = 1 / 2) :
    G z * omegaC a N 0 / (z * omegaC a N z) =
      (z - 0)⁻¹ • G z - ∑ x ∈ nodeIdx N, (centerWeight a N x : ℂ) •
        ((z - (nodeU a N x.1 x.2 : ℂ))⁻¹ • G z) := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    norm_num at hz
  have hzu : ∀ x ∈ nodeIdx N, z - (nodeU a N x.1 x.2 : ℂ) ≠ 0 := by
    intro x hx h
    rw [sub_eq_zero] at h
    have := s4b_norm_nodeU_lt_half ha hN hx
    rw [← h, hz] at this
    exact lt_irrefl _ this
  have hΩ : omegaC a N z ≠ 0 := Finset.prod_ne_zero_iff.2 hzu
  have herase : ∀ x ∈ nodeIdx N, ∏ y ∈ (nodeIdx N).erase x, (z - (nodeU a N y.1 y.2 : ℂ))
      = omegaC a N z * (z - (nodeU a N x.1 x.2 : ℂ))⁻¹ := by
    intro x hx
    rw [eq_mul_inv_iff_mul_eq₀ (hzu x hx), mul_comm]
    exact Finset.mul_prod_erase _ (fun y : Bool × ℕ => z - (nodeU a N y.1 y.2 : ℂ)) hx
  have hΩ0 : omegaC a N 0 = omegaC a N z -
      z * (omegaC a N z * ∑ x ∈ nodeIdx N, (centerWeight a N x : ℂ) *
        (z - (nodeU a N x.1 x.2 : ℂ))⁻¹) := by
    have h := s4b_omega_lagrange (show 1 ≤ a by omega) hN z
    rw [Finset.sum_congr rfl fun x hx => by rw [herase x hx]] at h
    have hre : ∑ x ∈ nodeIdx N, (centerWeight a N x : ℂ) *
          (omegaC a N z * (z - (nodeU a N x.1 x.2 : ℂ))⁻¹)
        = omegaC a N z * ∑ x ∈ nodeIdx N, (centerWeight a N x : ℂ) *
          (z - (nodeU a N x.1 x.2 : ℂ))⁻¹ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hre] at h
    linear_combination -h
  have hsum : ∑ x ∈ nodeIdx N, (centerWeight a N x : ℂ) • ((z - (nodeU a N x.1 x.2 : ℂ))⁻¹ • G z)
      = (∑ x ∈ nodeIdx N, (centerWeight a N x : ℂ) * (z - (nodeU a N x.1 x.2 : ℂ))⁻¹) * G z := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [smul_eq_mul]
    ring
  rw [hsum, hΩ0, sub_zero, smul_eq_mul]
  field_simp

/-- 辅助：$(z-c)^{-1}G(z)$ 在圆周 $|z|=1/2$ 上连续（$\|c\|<1/2$）。 -/
theorem s4b_continuousOn_inv_smul {G : ℂ → ℂ} {ρ : ℝ} (hρ : 1 / 2 < ρ)
    (hG : DifferentiableOn ℂ G (Metric.ball 0 ρ)) {c : ℂ} (hc : ‖c‖ < 1 / 2) :
    ContinuousOn (fun z => (z - c)⁻¹ • G z) (Metric.sphere 0 (1 / 2)) := by
  apply ContinuousOn.fun_smul
  · apply ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const)
    intro z hz h
    have h' : z - c = 0 := h
    rw [sub_eq_zero] at h'
    rw [mem_sphere_zero_iff_norm, h'] at hz
    linarith
  · refine hG.continuousOn.mono fun z hz => ?_
    rw [mem_sphere_zero_iff_norm] at hz
    rw [mem_ball_zero_iff]
    linarith

/-- 「对 $G_N(z)\Omega(0)/(z\Omega(z))$ 沿 $|z|=1/2$ 运用留数定理」：围道积分等于 $2\pi i\,(G(0)-I(0))$
（$G$ 在半径大于 $1/2$ 的圆盘上全纯，节点都在圆内）。 -/
theorem residue_identity {G : ℂ → ℂ} {ρ : ℝ} (hρ : 1 / 2 < ρ) (hG : DifferentiableOn ℂ G (Metric.ball 0 ρ))
    {a N : ℕ} (ha : 3 ≤ a) (hN : 1 ≤ N) :
    (∮ z in C(0, 1 / 2), G z * omegaC a N 0 / (z * omegaC a N z)) =
      2 * π * Complex.I * (G 0 - lagrangeCenter a N G) := by
  have hR : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hcl : DifferentiableOn ℂ G (Metric.closedBall 0 (1 / 2)) :=
    hG.mono (Metric.closedBall_subset_ball hρ)
  have hu : ∀ x ∈ nodeIdx N, ‖(nodeU a N x.1 x.2 : ℂ)‖ < 1 / 2 :=
    fun x hx => s4b_norm_nodeU_lt_half ha hN hx
  have hcont : ∀ c : ℂ, ‖c‖ < 1 / 2 → ContinuousOn (fun z => (z - c)⁻¹ • G z) (Metric.sphere 0 (1 / 2)) :=
    fun c hc => s4b_continuousOn_inv_smul hρ hG hc
  -- 被积函数拆成部分分式：一个在 0 的单极点，加 2N 个在节点的单极点
  rw [circleIntegral.integral_congr hR
    (fun z hz => s4b_partial_fraction (G := G) ha hN (mem_sphere_zero_iff_norm.1 hz))]
  have hterm : ∀ x ∈ nodeIdx N, CircleIntegrable
      (fun z => (centerWeight a N x : ℂ) • ((z - (nodeU a N x.1 x.2 : ℂ))⁻¹ • G z)) 0 (1 / 2) :=
    fun x hx => ContinuousOn.circleIntegrable hR ((hcont _ (hu x hx)).fun_const_smul _)
  rw [circleIntegral.integral_sub (ContinuousOn.circleIntegrable hR (hcont 0 (by simp)))
      (ContinuousOn.circleIntegrable hR (continuousOn_finsetSum _ fun x hx =>
        (hcont _ (hu x hx)).fun_const_smul _)),
    circleIntegral.integral_fun_sum hterm]
  -- 每个单极点套 Cauchy 积分公式
  rw [hcl.circleIntegral_sub_inv_smul (mem_ball_zero_iff.2 (by simp))]
  rw [Finset.sum_congr rfl fun x hx => by
    rw [circleIntegral.integral_smul, hcl.circleIntegral_sub_inv_smul (mem_ball_zero_iff.2 (hu x hx))]]
  unfold lagrangeCenter
  simp only [smul_eq_mul]
  rw [mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- 「立得插值误差 $|G_N(0)-I(0)|\le e^{MN}(2/(a-2))^{2N}$」：圆周上 $|G|\le B$ 时误差不超过 $B(2/(a-2))^{2N}$。 -/
theorem interp_error_le {G : ℂ → ℂ} {ρ : ℝ} (hρ : 1 / 2 < ρ) (hG : DifferentiableOn ℂ G (Metric.ball 0 ρ))
    {a N : ℕ} (ha : 3 ≤ a) (hN : 1 ≤ N) {B : ℝ} (hB : ∀ z : ℂ, ‖z‖ = 1 / 2 → ‖G z‖ ≤ B) :
    ‖G 0 - lagrangeCenter a N G‖ ≤ B * (2 / ((a : ℝ) - 2)) ^ (2 * N) := by
  set K := (2 / ((a : ℝ) - 2)) ^ (2 * N) with hK
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (1 / 2) (by norm_num))
  -- 圆周上被积函数的界：$|G|\cdot|\Omega(0)/\Omega(z)|/|z|\le 2BK$
  have hbound : ∀ z ∈ Metric.sphere (0 : ℂ) (1 / 2),
      ‖G z * omegaC a N 0 / (z * omegaC a N z)‖ ≤ 2 * B * K := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have hr := omega_ratio_le ha hN hz
    have hGz := hB z hz
    have e : G z * omegaC a N 0 / (z * omegaC a N z) = G z * (omegaC a N 0 / omegaC a N z) / z := by
      ring
    rw [e, norm_div, norm_mul, hz]
    have : ‖G z‖ * ‖omegaC a N 0 / omegaC a N z‖ ≤ B * K :=
      mul_le_mul hGz hr (norm_nonneg _) hB0
    linarith
  have hint := circleIntegral.norm_integral_le_of_norm_le_const (by norm_num) hbound
  rw [residue_identity hρ hG ha hN, norm_mul] at hint
  have hnorm : ‖2 * (π : ℂ) * Complex.I‖ = 2 * π := by
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    norm_num
  rw [hnorm] at hint
  have hpi : 0 < 2 * π := by positivity
  nlinarith

/-- 「$e^{MN}(2/(a-2))^{2N}<1$」（$e^M(2/(a-2))^2<1$、$N\ge1$）。 -/
theorem interp_error_lt_one {M : ℝ} {a N : ℕ} (ha : 3 ≤ a) (hN : 1 ≤ N)
    (hchoice : Real.exp M * (2 / ((a : ℝ) - 2)) ^ 2 < 1) :
    Real.exp (M * N) * (2 / ((a : ℝ) - 2)) ^ (2 * N) < 1 := by
  have ha0 : (0 : ℝ) ≤ (2 / ((a : ℝ) - 2)) ^ 2 := by positivity
  have hexp : Real.exp (M * N) = Real.exp M ^ N := by
    rw [mul_comm, Real.exp_nat_mul]
  have hfac : Real.exp (M * N) * (2 / ((a : ℝ) - 2)) ^ (2 * N)
      = (Real.exp M * (2 / ((a : ℝ) - 2)) ^ 2) ^ N := by
    rw [hexp, mul_pow, ← pow_mul]
  rw [hfac]
  exact pow_lt_one₀ (by positivity) hchoice (by omega)

/-- 辅助：$\prod_{l=1}^N l=N!$（实数）。 -/
theorem s4b_prod_Icc_factorial (N : ℕ) : ∏ l ∈ Finset.Icc 1 N, (l : ℝ) = (N.factorial : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ]
    push_cast
    ring

/-- 辅助：$m!\,(m+1)!\le(m+1-j)!\,(m+j)!$（$1\le j\le m+1$），由二项式系数在中间最大。 -/
theorem s4b_fact_ineq (m j : ℕ) (hj1 : 1 ≤ j) (hjm : j ≤ m + 1) :
    m.factorial * (m + 1).factorial ≤ (m + 1 - j).factorial * (m + j).factorial := by
  have hamle : m + 1 - j ≤ 2 * m + 1 := by omega
  have h1 := Nat.choose_mul_factorial_mul_factorial hamle
  have hb : 2 * m + 1 - (m + 1 - j) = m + j := by omega
  rw [hb] at h1
  have h2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m + 1 by omega)
  have h2' : 2 * m + 1 - m = m + 1 := by omega
  rw [h2'] at h2
  have hcle : Nat.choose (2 * m + 1) (m + 1 - j) ≤ Nat.choose (2 * m + 1) m := by
    have h3 := Nat.choose_le_middle (m + 1 - j) (2 * m + 1)
    have hmid : (2 * m + 1) / 2 = m := by omega
    rw [hmid] at h3
    exact h3
  have hdpos : 0 < Nat.choose (2 * m + 1) m := Nat.choose_pos (by omega)
  apply Nat.le_of_mul_le_mul_right _ hdpos
  calc m.factorial * (m + 1).factorial * Nat.choose (2 * m + 1) m
      = Nat.choose (2 * m + 1) m * m.factorial * (m + 1).factorial := by ring
    _ = (2 * m + 1).factorial := h2
    _ = Nat.choose (2 * m + 1) (m + 1 - j) * (m + 1 - j).factorial * (m + j).factorial := h1.symm
    _ = (m + 1 - j).factorial * (m + j).factorial * Nat.choose (2 * m + 1) (m + 1 - j) := by ring
    _ ≤ (m + 1 - j).factorial * (m + j).factorial * Nat.choose (2 * m + 1) m :=
        Nat.mul_le_mul_left _ hcle

/-- 辅助：$\prod_{l=1}^m(k+1-l)\cdot(k-m)!=k!$（$m\le k$），实数。 -/
theorem s4b_prod_sub_factorial (k m : ℕ) (hm : m ≤ k) :
    (∏ l ∈ Finset.Icc 1 m, ((k : ℝ) + 1 - l)) * ((k - m).factorial : ℝ) = (k.factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega)]
    have ih' := ih (by omega)
    obtain ⟨t, ht⟩ : ∃ t, k = m + 1 + t := ⟨k - (m + 1), by omega⟩
    have e1 : k - m = t + 1 := by omega
    have e2 : k - (m + 1) = t := by omega
    rw [e1, Nat.factorial_succ] at ih'
    rw [e2]
    have hkR : (k : ℝ) = (m : ℝ) + 1 + t := by
      rw [ht]
      push_cast
      ring
    push_cast at ih' ⊢
    rw [hkR] at ih' ⊢
    linear_combination ih'

/-- 辅助：$\prod_{l=1}^N(j+l-1)\cdot(j-1)!=(N+j-1)!$（$j\ge1$），实数。 -/
theorem s4b_prod_add_factorial (j N : ℕ) (hj : 1 ≤ j) :
    (∏ l ∈ Finset.Icc 1 N, ((j : ℝ) + l - 1)) * ((j - 1).factorial : ℝ) = ((N + j - 1).factorial : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega)]
    have e : n + 1 + j - 1 = (n + j - 1) + 1 := by omega
    have hc : ((n + j - 1 : ℕ) : ℝ) = (n : ℝ) + j - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [e, Nat.factorial_succ]
    push_cast
    rw [hc]
    linear_combination ((n : ℝ) + j) * ih

/-- 辅助：Lagrange 因子的模（网格尺度已消去）：同号时为 $v_l/|j-l|$，异号时为 $v_l/(j+l-1)$，$v_l=l-1/2$。 -/
theorem s4b_ratio {a N : ℕ} (ha : 1 ≤ a) {σ τ : Bool} {j l : ℕ} (hj : j ∈ Finset.Icc 1 N)
    (hl : l ∈ Finset.Icc 1 N) (hne : (τ, l) ≠ (σ, j)) :
    |(0 - nodeU a N τ l) / (nodeU a N σ j - nodeU a N τ l)| =
      if τ = σ then ((l : ℝ) - 1 / 2) / |(j : ℝ) - l| else ((l : ℝ) - 1 / 2) / ((j : ℝ) + l - 1) := by
  rw [Finset.mem_Icc] at hj hl
  have hA : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hc : (0 : ℝ) < (a : ℝ) * N := mul_pos hA hN
  have hvl : (0 : ℝ) < (l : ℝ) - 1 / 2 := by
    have : (1 : ℝ) ≤ l := by exact_mod_cast hl.1
    linarith
  have hjl : (0 : ℝ) < (j : ℝ) + l - 1 := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj.1
    have : (1 : ℝ) ≤ l := by exact_mod_cast hl.1
    linarith
  have hpt : nodeU a N true l = ((l : ℝ) - 1 / 2) / ((a : ℝ) * N) := by
    unfold nodeU
    simp <;> ring
  have hpf : nodeU a N false l = -(((l : ℝ) - 1 / 2) / ((a : ℝ) * N)) := by
    unfold nodeU
    simp <;> ring
  have hp_t : |nodeU a N true l| = ((l : ℝ) - 1 / 2) / ((a : ℝ) * N) := by
    rw [hpt, abs_div, abs_of_pos hc, abs_of_pos hvl]
  have hp_f : |nodeU a N false l| = ((l : ℝ) - 1 / 2) / ((a : ℝ) * N) := by
    rw [hpf, abs_neg, abs_div, abs_of_pos hc, abs_of_pos hvl]
  have hd_tt : nodeU a N true j - nodeU a N true l = ((j : ℝ) - l) / ((a : ℝ) * N) := by
    unfold nodeU
    simp <;> ring
  have hd_ff : nodeU a N false j - nodeU a N false l = -((j : ℝ) - l) / ((a : ℝ) * N) := by
    unfold nodeU
    simp <;> ring
  have hd_tf : nodeU a N false j - nodeU a N true l = -((j : ℝ) + l - 1) / ((a : ℝ) * N) := by
    unfold nodeU
    simp <;> ring
  have hd_ft : nodeU a N true j - nodeU a N false l = ((j : ℝ) + l - 1) / ((a : ℝ) * N) := by
    unfold nodeU
    simp <;> ring
  cases τ <;> cases σ
  · rw [if_pos rfl, abs_div, zero_sub, abs_neg, hp_f, hd_ff, abs_div, abs_neg, abs_of_pos hc]
    exact div_div_div_cancel_right₀ hc.ne' _ _
  · rw [if_neg (by decide), abs_div, zero_sub, abs_neg, hp_f, hd_ft, abs_div, abs_of_pos hjl,
      abs_of_pos hc]
    exact div_div_div_cancel_right₀ hc.ne' _ _
  · rw [if_neg (by decide), abs_div, zero_sub, abs_neg, hp_t, hd_tf, abs_div, abs_neg,
      abs_of_pos hjl, abs_of_pos hc]
    exact div_div_div_cancel_right₀ hc.ne' _ _
  · rw [if_pos rfl, abs_div, zero_sub, abs_neg, hp_t, hd_tt, abs_div, abs_of_pos hc]
    exact div_div_div_cancel_right₀ hc.ne' _ _

/-- 辅助：单个因子的分派（$\tau=\sigma$ 与否）。 -/
theorem s4b_elem {a N : ℕ} (ha : 1 ≤ a) {σ τ : Bool} {j l : ℕ} (hj : j ∈ Finset.Icc 1 N)
    (hl : l ∈ Finset.Icc 1 N) :
    (if (τ, l) = (σ, j) then (1 : ℝ) else |(0 - nodeU a N τ l) / (nodeU a N σ j - nodeU a N τ l)|) =
      if τ = σ then (if l = j then (1 : ℝ) else ((l : ℝ) - 1 / 2) / |(j : ℝ) - l|)
      else ((l : ℝ) - 1 / 2) / ((j : ℝ) + l - 1) := by
  by_cases h : (τ, l) = (σ, j)
  · obtain ⟨hτ, hlj⟩ := Prod.mk.inj h
    rw [if_pos h, if_pos hτ, if_pos hlj]
  · rw [if_neg h, s4b_ratio ha hj hl h]
    by_cases hτ : τ = σ
    · have hlj : l ≠ j := fun hlj => h (by rw [hτ, hlj])
      rw [if_pos hτ, if_pos hτ, if_neg hlj]
    · rw [if_neg hτ, if_neg hτ]

/-- 辅助：$|w_x|$ 拆成两个乘积（$x=(\sigma,j)$）。 -/
theorem s4b_abs_cw_prod {a N : ℕ} (ha : 1 ≤ a) {σ : Bool} {j : ℕ} (hj : j ∈ Finset.Icc 1 N) :
    |centerWeight a N (σ, j)| =
      (∏ l ∈ Finset.Icc 1 N, (if l = j then (1 : ℝ) else ((l : ℝ) - 1 / 2) / |(j : ℝ) - l|)) *
      (∏ l ∈ Finset.Icc 1 N, ((l : ℝ) - 1 / 2) / ((j : ℝ) + l - 1)) := by
  have hx : ((σ, j) : Bool × ℕ) ∈ nodeIdx N := by
    unfold nodeIdx
    rw [Finset.mem_product]
    exact ⟨Finset.mem_univ _, hj⟩
  unfold centerWeight
  rw [Finset.abs_prod]
  have step : ∏ y ∈ (nodeIdx N).erase (σ, j),
      |(0 - nodeU a N y.1 y.2) / (nodeU a N σ j - nodeU a N y.1 y.2)| =
      ∏ y ∈ nodeIdx N, (if y = (σ, j) then (1 : ℝ)
        else |(0 - nodeU a N y.1 y.2) / (nodeU a N σ j - nodeU a N y.1 y.2)|) := by
    rw [← Finset.mul_prod_erase (nodeIdx N) _ hx, if_pos rfl, one_mul]
    apply Finset.prod_congr rfl
    intro y hy
    rw [if_neg (Finset.ne_of_mem_erase hy)]
  rw [step]
  unfold nodeIdx
  rw [Finset.prod_product, Fintype.prod_bool]
  have h1 : ∏ l ∈ Finset.Icc 1 N, (if ((true, l) : Bool × ℕ) = (σ, j) then (1 : ℝ)
      else |(0 - nodeU a N true l) / (nodeU a N σ j - nodeU a N true l)|) =
      ∏ l ∈ Finset.Icc 1 N, (if true = σ then (if l = j then (1 : ℝ) else ((l : ℝ) - 1 / 2) / |(j : ℝ) - l|)
        else ((l : ℝ) - 1 / 2) / ((j : ℝ) + l - 1)) :=
    Finset.prod_congr rfl fun l hl => s4b_elem ha hj hl
  have h2 : ∏ l ∈ Finset.Icc 1 N, (if ((false, l) : Bool × ℕ) = (σ, j) then (1 : ℝ)
      else |(0 - nodeU a N false l) / (nodeU a N σ j - nodeU a N false l)|) =
      ∏ l ∈ Finset.Icc 1 N, (if false = σ then (if l = j then (1 : ℝ) else ((l : ℝ) - 1 / 2) / |(j : ℝ) - l|)
        else ((l : ℝ) - 1 / 2) / ((j : ℝ) + l - 1)) :=
    Finset.prod_congr rfl fun l hl => s4b_elem ha hj hl
  rw [h1, h2]
  cases σ
  · simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, ite_false, ite_true]
    exact mul_comm _ _
  · simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, ite_false, ite_true]

/-- 辅助：闭式。对 $N=j+m$ 归纳，基点 $N=j$ 用阶乘恒等式，步骤用 $v_{N+1}^2/((N+1-j)(N+j))$。 -/
theorem s4b_closed_aux (j : ℕ) (hj1 : 1 ≤ j) (m : ℕ) :
    (∏ l ∈ Finset.Icc 1 (j + m), (if l = j then (1 : ℝ) else ((l : ℝ) - 1 / 2) / |(j : ℝ) - l|)) *
      (∏ l ∈ Finset.Icc 1 (j + m), ((l : ℝ) - 1 / 2) / ((j : ℝ) + l - 1)) =
    (∏ l ∈ Finset.Icc 1 (j + m), ((l : ℝ) - 1 / 2)) ^ 2 /
      (((j : ℝ) - 1 / 2) * ((j + m - j).factorial : ℝ) * ((j + m + j - 1).factorial : ℝ)) := by
  induction m with
  | zero =>
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hQ := s4b_prod_add_factorial (k + 1) (k + 1) (by omega)
    rw [show k + 1 + (k + 1) - 1 = 2 * k + 1 by omega, show k + 1 - 1 = k by omega] at hQ
    have hP : (∏ l ∈ Finset.Icc 1 (k + 1), ((l : ℝ) - 1 / 2)) =
        (∏ l ∈ Finset.Icc 1 k, ((l : ℝ) - 1 / 2)) * (((k + 1 : ℕ) : ℝ) - 1 / 2) := by
      rw [Finset.prod_Icc_succ_top (show 1 ≤ k + 1 by omega)]
    have hA : (∏ l ∈ Finset.Icc 1 (k + 1),
        (if l = k + 1 then (1 : ℝ) else ((l : ℝ) - 1 / 2) / |((k + 1 : ℕ) : ℝ) - l|))
        = (∏ l ∈ Finset.Icc 1 k, ((l : ℝ) - 1 / 2)) / (k.factorial : ℝ) := by
      rw [Finset.prod_Icc_succ_top (show 1 ≤ k + 1 by omega), if_pos rfl, mul_one]
      rw [← s4b_prod_sub_factorial k k le_rfl, Nat.sub_self, Nat.factorial_zero, Nat.cast_one,
        mul_one, ← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro l hl
      rw [Finset.mem_Icc] at hl
      have hlk : (l : ℝ) ≤ k := by exact_mod_cast hl.2
      rw [if_neg (show l ≠ k + 1 by omega), abs_of_pos (by push_cast; linarith)]
      push_cast
      ring_nf
    have hB : (∏ l ∈ Finset.Icc 1 (k + 1), ((l : ℝ) - 1 / 2) / (((k + 1 : ℕ) : ℝ) + l - 1)) =
        (∏ l ∈ Finset.Icc 1 (k + 1), ((l : ℝ) - 1 / 2)) /
          (∏ l ∈ Finset.Icc 1 (k + 1), (((k + 1 : ℕ) : ℝ) + l - 1)) :=
      by rw [Finset.prod_div_distrib]
    have hQ0 : (∏ l ∈ Finset.Icc 1 (k + 1), (((k + 1 : ℕ) : ℝ) + l - 1)) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hQ
      exact (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) hQ.symm
    have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hw0 : (((k + 1 : ℕ) : ℝ) - 1 / 2) ≠ 0 := by
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + 1 by omega)
      intro h0
      linarith
    rw [hA, hB, hP, show (k + 1 + 0 - (k + 1)) = 0 by omega, Nat.factorial_zero, Nat.cast_one,
      show k + 1 + 0 + (k + 1) - 1 = 2 * k + 1 by omega, Nat.add_zero, ← hQ]
    field_simp
    ring
  | succ n ih =>
    rw [show j + (n + 1) = (j + n) + 1 from rfl]
    rw [Finset.prod_Icc_succ_top (show 1 ≤ j + n + 1 by omega),
      Finset.prod_Icc_succ_top (show 1 ≤ j + n + 1 by omega),
      Finset.prod_Icc_succ_top (show 1 ≤ j + n + 1 by omega)]
    rw [if_neg (show j + n + 1 ≠ j by omega)]
    have habs : |(j : ℝ) - ((j + n + 1 : ℕ) : ℝ)| = (n : ℝ) + 1 := by
      rw [show (j : ℝ) - ((j + n + 1 : ℕ) : ℝ) = -((n : ℝ) + 1) by push_cast; ring, abs_neg,
        abs_of_pos (by positivity)]
    rw [habs]
    have hf1 : (j + n + 1 - j).factorial = (n + 1) * n.factorial := by
      rw [show j + n + 1 - j = n + 1 by omega, Nat.factorial_succ]
    have hf2 : (j + n + 1 + j - 1).factorial = (j + n + j) * (j + n + j - 1).factorial := by
      rw [show j + n + 1 + j - 1 = (j + n + j - 1) + 1 by omega, Nat.factorial_succ,
        show j + n + j - 1 + 1 = j + n + j by omega]
    have hB' : (j : ℝ) + ((j + n + 1 : ℕ) : ℝ) - 1 = (j : ℝ) + n + j := by
      push_cast
      ring
    rw [show j + n - j = n by omega] at ih
    rw [hB', hf1, hf2]
    rw [mul_mul_mul_comm, ih]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hnj : (j : ℝ) + n + j ≠ 0 := by
      have : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
      positivity
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hF : ((j + n + j - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hc2 : ((j + n + j - 1 : ℕ) : ℝ) = (j : ℝ) + n + j - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hvj : (j : ℝ) - 1 / 2 ≠ 0 := by
      have : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
      intro h0
      linarith
    push_cast
    field_simp
    ring

/-- 辅助：闭式（$1\le j\le N$）。 -/
theorem s4b_closed {j N : ℕ} (hj : j ∈ Finset.Icc 1 N) :
    (∏ l ∈ Finset.Icc 1 N, (if l = j then (1 : ℝ) else ((l : ℝ) - 1 / 2) / |(j : ℝ) - l|)) *
      (∏ l ∈ Finset.Icc 1 N, ((l : ℝ) - 1 / 2) / ((j : ℝ) + l - 1)) =
    (∏ l ∈ Finset.Icc 1 N, ((l : ℝ) - 1 / 2)) ^ 2 /
      (((j : ℝ) - 1 / 2) * ((N - j).factorial : ℝ) * ((N + j - 1).factorial : ℝ)) := by
  rw [Finset.mem_Icc] at hj
  obtain ⟨m, rfl⟩ : ∃ m, N = j + m := ⟨N - j, by omega⟩
  exact s4b_closed_aux j hj.1 m

/-! ### 第 145 至 151 行：中心权重与汇总 -/

/-- 「由对称性 $|w_j^+|=|w_j^-|$」。 -/
theorem abs_centerWeight_symm {a N j : ℕ} (ha : 1 ≤ a) (hj : j ∈ Finset.Icc 1 N) :
    |centerWeight a N (true, j)| = |centerWeight a N (false, j)| := by
  rw [s4b_abs_cw_prod ha hj, s4b_abs_cw_prod ha hj]

/-- 「消去公共网格尺度后直接化简 Lagrange 乘积，有
$|w_j^\pm|=\frac{\prod_{l=1}^N(l-1/2)^2}{(j-1/2)(N-j)!(N+j-1)!}$」。 -/
theorem abs_centerWeight_eq {a N : ℕ} (ha : 1 ≤ a) {x : Bool × ℕ} (hx : x ∈ nodeIdx N) :
    |centerWeight a N x| = (∏ l ∈ Finset.Icc 1 N, ((l : ℝ) - 1 / 2) ^ 2) /
      (((x.2 : ℝ) - 1 / 2) * (N - x.2).factorial * (N + x.2 - 1).factorial) := by
  obtain ⟨σ, j⟩ := x
  have hj : j ∈ Finset.Icc 1 N := by
    rw [Finset.mem_Icc]
    exact s4b_mem_nodeIdx hx
  rw [s4b_abs_cw_prod ha hj, s4b_closed hj, ← Finset.prod_pow]

/-- 「$\le\frac{(N!)^2}{\frac12(N-1)!N!}=2N$」。 -/
theorem weight_formula_le {N j : ℕ} (hj : j ∈ Finset.Icc 1 N) :
    (∏ l ∈ Finset.Icc 1 N, ((l : ℝ) - 1 / 2) ^ 2) / (((j : ℝ) - 1 / 2) * (N - j).factorial * (N + j - 1).factorial) ≤
      ((N.factorial : ℝ) ^ 2) / (1 / 2 * (N - 1).factorial * N.factorial) ∧
    ((N.factorial : ℝ) ^ 2) / (1 / 2 * (N - 1).factorial * N.factorial) = 2 * N := by
  rw [Finset.mem_Icc] at hj
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have hfac : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hsub : m + 1 - 1 = m := by omega
  have hadd : m + 1 + j - 1 = m + j := by omega
  rw [hsub, hadd]
  have hineq : m.factorial * (m + 1).factorial ≤ (m + 1 - j).factorial * (m + j).factorial :=
    s4b_fact_ineq m j (by omega) (by omega)
  have hineqR : ((m.factorial : ℝ) * ((m + 1).factorial : ℝ)) ≤
      ((m + 1 - j).factorial : ℝ) * ((m + j).factorial : ℝ) := by
    exact_mod_cast hineq
  have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
  have hD : (1 / 2 : ℝ) * (m.factorial : ℝ) * ((m + 1).factorial : ℝ)
      ≤ ((j : ℝ) - 1 / 2) * ((m + 1 - j).factorial : ℝ) * ((m + j).factorial : ℝ) := by
    have hpos1 : (0 : ℝ) ≤ (m + 1 - j).factorial := by positivity
    have hpos2 : (0 : ℝ) ≤ (m + j).factorial := by positivity
    have hm : (0 : ℝ) < m.factorial := by positivity
    have hcoef : (1 / 2 : ℝ) ≤ (j : ℝ) - 1 / 2 := by linarith
    have h4 : (1 / 2 : ℝ) * ((m.factorial : ℝ) * ((m + 1).factorial : ℝ))
        ≤ (1 / 2 : ℝ) * (((m + 1 - j).factorial : ℝ) * ((m + j).factorial : ℝ)) := by
      apply mul_le_mul_of_nonneg_left hineqR (by norm_num)
    have h5 : (1 / 2 : ℝ) * (((m + 1 - j).factorial : ℝ) * ((m + j).factorial : ℝ))
        ≤ ((j : ℝ) - 1 / 2) * (((m + 1 - j).factorial : ℝ) * ((m + j).factorial : ℝ)) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    calc (1 / 2 : ℝ) * (m.factorial : ℝ) * ((m + 1).factorial : ℝ)
        = (1 / 2 : ℝ) * ((m.factorial : ℝ) * ((m + 1).factorial : ℝ)) := by ring
      _ ≤ _ := h4
      _ ≤ _ := h5
      _ = ((j : ℝ) - 1 / 2) * ((m + 1 - j).factorial : ℝ) * ((m + j).factorial : ℝ) := by ring
  have hnum : ∏ l ∈ Finset.Icc 1 (m + 1), ((l : ℝ) - 1 / 2) ^ 2 ≤ ((m + 1).factorial : ℝ) ^ 2 := by
    rw [← s4b_prod_Icc_factorial, ← Finset.prod_pow]
    apply Finset.prod_le_prod₀ (fun l _ => sq_nonneg _)
    intro l hl
    rw [Finset.mem_Icc] at hl
    have : (1 : ℝ) ≤ l := by exact_mod_cast hl.1
    nlinarith
  have hnum0 : (0 : ℝ) ≤ ∏ l ∈ Finset.Icc 1 (m + 1), ((l : ℝ) - 1 / 2) ^ 2 :=
    Finset.prod_nonneg fun l _ => sq_nonneg _
  have hpos : (0 : ℝ) < 1 / 2 * (m.factorial : ℝ) * ((m + 1).factorial : ℝ) := by positivity
  constructor
  · calc (∏ l ∈ Finset.Icc 1 (m + 1), ((l : ℝ) - 1 / 2) ^ 2)
          / (((j : ℝ) - 1 / 2) * ((m + 1 - j).factorial : ℝ) * ((m + j).factorial : ℝ))
        ≤ ((m + 1).factorial : ℝ) ^ 2 / (1 / 2 * (m.factorial : ℝ) * ((m + 1).factorial : ℝ)) := by
          apply div_le_div₀ (by positivity) hnum hpos
          linarith [hD]
      _ = _ := rfl
  · rw [hfac]
    field_simp
    push_cast
    ring

/-- 「因节点共 $2N$ 个，故 $|G_N(0)|\le1+4C''_aN^{p_a+2}$」：插值误差小于 $1$、节点值不超过 $C''N^p$ 时。 -/
theorem norm_center_le {G : ℂ → ℂ} {a N : ℕ} (ha : 1 ≤ a) (hN : 1 ≤ N) {C'' p : ℝ}
    (herr : ‖G 0 - lagrangeCenter a N G‖ < 1)
    (hnode : ∀ x ∈ nodeIdx N, ‖G (nodeU a N x.1 x.2)‖ ≤ C'' * (N : ℝ) ^ p) :
    ‖G 0‖ ≤ 1 + 4 * C'' * (N : ℝ) ^ (p + 2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hcard : (nodeIdx N).card = 2 * N := by
    unfold nodeIdx
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, Nat.card_Icc]
    omega
  have hw : ∀ x ∈ nodeIdx N, ‖(centerWeight a N x : ℂ)‖ ≤ 2 * (N : ℝ) := by
    intro x hx
    obtain ⟨σ, j⟩ := x
    obtain ⟨h1, h2⟩ := s4b_mem_nodeIdx hx
    rw [Complex.norm_real, Real.norm_eq_abs, abs_centerWeight_eq ha hx]
    dsimp only
    have hw' := weight_formula_le (N := N) (j := j) (Finset.mem_Icc.2 ⟨h1, h2⟩)
    linarith [hw'.1, hw'.2]
  have hI : ‖lagrangeCenter a N G‖ ≤ 2 * (N : ℝ) * (2 * (N : ℝ) * (C'' * (N : ℝ) ^ p)) := by
    unfold lagrangeCenter
    calc ‖∑ x ∈ nodeIdx N, (centerWeight a N x : ℂ) * G (nodeU a N x.1 x.2)‖
        ≤ ∑ x ∈ nodeIdx N, ‖(centerWeight a N x : ℂ) * G (nodeU a N x.1 x.2)‖ := norm_sum_le _ _
      _ ≤ ∑ x ∈ nodeIdx N, (2 * (N : ℝ)) * (C'' * (N : ℝ) ^ p) := by
          apply Finset.sum_le_sum
          intro x hx
          rw [norm_mul]
          exact mul_le_mul (hw x hx) (hnode x hx) (norm_nonneg _) (by positivity)
      _ = 2 * (N : ℝ) * (2 * (N : ℝ) * (C'' * (N : ℝ) ^ p)) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
          push_cast
          ring
  have hsplit := norm_add_le (G 0 - lagrangeCenter a N G) (lagrangeCenter a N G)
  rw [sub_add_cancel] at hsplit
  have hpow : (N : ℝ) ^ (p + 2) = (N : ℝ) ^ p * (N : ℝ) ^ 2 := by
    rw [Real.rpow_add hN0, Real.rpow_two]
  rw [hpow]
  have hid : 2 * (N : ℝ) * (2 * (N : ℝ) * (C'' * (N : ℝ) ^ p)) = 4 * C'' * ((N : ℝ) ^ p * (N : ℝ) ^ 2) := by
    ring
  linarith [hI, hid, herr, hsplit]

/-- 「还原 $G_N(0)=e^{-HN}j_N(K)$」。 -/
theorem gN_zero_eq (D : KnotData) (H : ℝ) (N : ℕ) :
    gN D.coeffP H N 0 = Complex.exp (-((H : ℂ) * N)) * D.jN N := by
  unfold gN KnotData.jN jNOf
  simp

/-- 命题 2.1（原稿第 83 至 92 行）：设 $c\ge0$，对称量子 $6j$-符号满足命题的假设，则存在常数 $A,p$，
对所有 $N\ge1$ 有 $|j_N(K)|\le AN^pe^{cTN/(2\pi)}$。「将有限个尚未满足充分大条件的较小 $N$ 吸收至常数 $A$ 中」。 -/
theorem proposition_2_1 (D : KnotData) (lit : Sec2Literature D) (au : Sec2Author D)
    {c : ℝ} (hc : 0 ≤ c) (h6j : SixjHyp D c) :
    ∃ A p : ℝ, ∀ N : ℕ, 1 ≤ N → ‖D.jN N‖ ≤ A * (N : ℝ) ^ p * Real.exp (c * D.T * N / (2 * π)) := by
  obtain ⟨A₀, D₀, hA₀, hD₀, hgar⟩ := lit.garoufalidis_le
  obtain ⟨a, ha, hchoice⟩ := exists_pow_two_choice (Real.log A₀ + 4 * π * D₀)
  have ha3 : 3 ≤ a := by
    obtain ⟨k, hk, hak⟩ := ha
    rw [hak]
    calc 3 ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  obtain ⟨Ca, ba, r₀, h6a⟩ := h6j a ha
  obtain ⟨C'', p'', N₀, hnode⟩ := norm_gN_node_le D lit au hc ha h6a
  have hH0 : 0 ≤ hConst c D.T := by
    unfold hConst
    positivity
  have hS0 : 0 ≤ ∑ N ∈ Finset.Icc 1 N₀, ‖D.jN N‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨(1 + 4 * |C''|) + ∑ N ∈ Finset.Icc 1 N₀, ‖D.jN N‖, max (p'' + 2) 0, ?_⟩
  intro N hN1
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hE1 : 1 ≤ Real.exp (c * D.T * N / (2 * π)) := by
    apply Real.one_le_exp
    have : 0 ≤ c * D.T * N / (2 * π) := by positivity
    exact this
  have hNp : (1 : ℝ) ≤ (N : ℝ) ^ (max (p'' + 2) 0) := Real.one_le_rpow hNR (le_max_right _ _)
  have hApos : (0 : ℝ) ≤ (1 + 4 * |C''|) + ∑ N ∈ Finset.Icc 1 N₀, ‖D.jN N‖ := by
    have : (0 : ℝ) ≤ 1 + 4 * |C''| := by positivity
    linarith
  by_cases hlarge : N₀ ≤ N
  · obtain ⟨ρ, hρ, hdiff⟩ := gN_differentiableOn D.coeffP (hConst c D.T) hN1
    obtain ⟨hsupp, hsum⟩ := hgar N hN1
    have hB : ∀ z : ℂ, ‖z‖ = 1 / 2 →
        ‖gN D.coeffP (hConst c D.T) N z‖ ≤ Real.exp ((Real.log A₀ + 4 * π * D₀) * N) :=
      fun z hz => norm_gN_le hN1 hH0 hA₀ hsupp hsum (le_of_eq hz)
    have herr := interp_error_le hρ hdiff ha3 hN1 hB
    have hlt := interp_error_lt_one (M := Real.log A₀ + 4 * π * D₀) ha3 hN1 hchoice
    have hlt1 : ‖gN D.coeffP (hConst c D.T) N 0
        - lagrangeCenter a N (gN D.coeffP (hConst c D.T) N)‖ < 1 :=
      lt_of_le_of_lt herr hlt
    have hcen := norm_center_le (by omega : 1 ≤ a) hN1 hlt1 (hnode N hlarge hN1)
    have hz := gN_zero_eq D (hConst c D.T) N
    have hexp_norm : ‖Complex.exp (-((hConst c D.T : ℂ) * (N : ℂ)))‖ =
        Real.exp (-(hConst c D.T * N)) := by
      rw [Complex.norm_exp]
      congr 1
      simp
    have key : ‖gN D.coeffP (hConst c D.T) N 0‖ = Real.exp (-(hConst c D.T * N)) * ‖D.jN N‖ := by
      rw [hz, norm_mul, hexp_norm]
    have hjN : ‖D.jN N‖ = Real.exp (hConst c D.T * N) * ‖gN D.coeffP (hConst c D.T) N 0‖ := by
      rw [key, ← mul_assoc, ← Real.exp_add]
      simp
    have hHN : hConst c D.T * N = c * D.T * N / (2 * π) := by
      unfold hConst
      ring
    have hq1 : (N : ℝ) ^ (p'' + 2) ≤ (N : ℝ) ^ (max (p'' + 2) 0) :=
      Real.rpow_le_rpow_of_exponent_le hNR (le_max_left _ _)
    have hX0 : (0 : ℝ) ≤ (N : ℝ) ^ (p'' + 2) := Real.rpow_nonneg (by linarith) _
    have hq2 : 1 + 4 * C'' * (N : ℝ) ^ (p'' + 2) ≤ (1 + 4 * |C''|) * (N : ℝ) ^ (max (p'' + 2) 0) := by
      have h4 : 4 * C'' * (N : ℝ) ^ (p'' + 2) ≤ 4 * |C''| * (N : ℝ) ^ (max (p'' + 2) 0) := by
        have h5 : 4 * C'' * (N : ℝ) ^ (p'' + 2) ≤ 4 * |C''| * (N : ℝ) ^ (p'' + 2) := by
          apply mul_le_mul_of_nonneg_right _ hX0
          linarith [le_abs_self C'']
        have h6 : 4 * |C''| * (N : ℝ) ^ (p'' + 2) ≤ 4 * |C''| * (N : ℝ) ^ (max (p'' + 2) 0) :=
          mul_le_mul_of_nonneg_left hq1 (by positivity)
        linarith
      nlinarith [abs_nonneg C'']
    have hfin : ‖D.jN N‖ ≤ ((1 + 4 * |C''|) + ∑ N ∈ Finset.Icc 1 N₀, ‖D.jN N‖) *
        (N : ℝ) ^ (max (p'' + 2) 0) * Real.exp (c * D.T * N / (2 * π)) := by
      rw [hjN, ← hHN]
      have hstep : Real.exp (hConst c D.T * N) * ‖gN D.coeffP (hConst c D.T) N 0‖ ≤
          Real.exp (hConst c D.T * N) * ((1 + 4 * |C''|) * (N : ℝ) ^ (max (p'' + 2) 0)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        linarith [hcen, hq2]
      have hA' : (1 + 4 * |C''|) * (N : ℝ) ^ (max (p'' + 2) 0) ≤
          ((1 + 4 * |C''|) + ∑ N ∈ Finset.Icc 1 N₀, ‖D.jN N‖) * (N : ℝ) ^ (max (p'' + 2) 0) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc Real.exp (hConst c D.T * N) * ‖gN D.coeffP (hConst c D.T) N 0‖
          ≤ Real.exp (hConst c D.T * N) * ((1 + 4 * |C''|) * (N : ℝ) ^ (max (p'' + 2) 0)) := hstep
        _ = (1 + 4 * |C''|) * (N : ℝ) ^ (max (p'' + 2) 0) * Real.exp (hConst c D.T * N) := by ring
        _ ≤ ((1 + 4 * |C''|) + ∑ N ∈ Finset.Icc 1 N₀, ‖D.jN N‖) * (N : ℝ) ^ (max (p'' + 2) 0) *
            Real.exp (hConst c D.T * N) := mul_le_mul_of_nonneg_right hA' (Real.exp_pos _).le
        _ = _ := by rw [hHN]
    exact hfin
  · have hmem : N ∈ Finset.Icc 1 N₀ := by
      rw [Finset.mem_Icc]
      exact ⟨hN1, by omega⟩
    have hsingle : ‖D.jN N‖ ≤ ∑ N ∈ Finset.Icc 1 N₀, ‖D.jN N‖ :=
      Finset.single_le_sum (f := fun N => ‖D.jN N‖) (fun _ _ => norm_nonneg _) hmem
    have hprod : 1 ≤ (N : ℝ) ^ (max (p'' + 2) 0) * Real.exp (c * D.T * N / (2 * π)) :=
      one_le_mul_of_one_le_of_one_le hNp hE1
    calc ‖D.jN N‖ ≤ ∑ N ∈ Finset.Icc 1 N₀, ‖D.jN N‖ := hsingle
      _ ≤ ((1 + 4 * |C''|) + ∑ N ∈ Finset.Icc 1 N₀, ‖D.jN N‖) * 1 := by
          have : (0 : ℝ) ≤ ∑ N ∈ Finset.Icc 1 N₀, ‖D.jN N‖ := hS0
          nlinarith [abs_nonneg C'']
      _ ≤ ((1 + 4 * |C''|) + ∑ N ∈ Finset.Icc 1 N₀, ‖D.jN N‖) *
          ((N : ℝ) ^ (max (p'' + 2) 0) * Real.exp (c * D.T * N / (2 * π))) :=
          mul_le_mul_of_nonneg_left hprod hApos
      _ = _ := by ring

end LinearVolumeBound
