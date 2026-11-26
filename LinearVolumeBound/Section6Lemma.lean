module

public import LinearVolumeBound.Section6PiEnd

/-!
# 第 6 节（二）：$0$-端角与引理 6.1（原稿第 460 至 506 行）

接 `Section6PiEnd.lean`。第四行角为 $0$、余下七角之和为 $3\pi$。次序照原稿：

1. 第 462 行：引理 6.1 的陈述。
2. 第 466 行：$\rho=0$，四个循环匹配与 $E_0<93/25$。
3. 第 468 至 480 行：低径向段 $[0,3/4]$，$\mathrm{Li}_2$ 插值、切线、两端点与三个有理界。
4. 第 482 至 498 行：高径向段 $[3/4,1]$，十二项平均 $G_\rho$、$A_x$、径向导数恒等式与 $G_\rho-G$ 的积分式。
5. 第 500 至 504 行：$A_x$ 的上界与四个区域的估计。
6. 第 506 行：$D>0$、$D=0$ 两种情形与紧性。

证明全部留 `sorry`。

记号：第 460 行的 $U=\Lambda(\pi/6)$ 直接写 `lobachevsky (π / 6)`（与第 7 节的 $U=4\sin^2s$ 不同）；$\ell_2=\log2$ 写
`Real.log 2`；第 482 行的倾斜系数 $\lambda=-u+D/2$ 叫 `highTilt`，$D=-\log\rho$ 直接写 `-Real.log ρ`。

## Lean 的约定值

- `Real.log 0 = 0`：`highTilt` 与 `gRho` 里的 $\log\rho$ 只在 $\rho\in[3/4,1]$ 上使用，$\rho>0$。
- `Real.cot` 在 $\sin=0$ 处取 $0$：`aX x θ` 在 $\theta\in\{0,\pi\}$ 时按约定为 $0$。径向导数恒等式与 $G_\rho-G$ 的积分式只在
  $\theta\in(0,\pi)$ 上陈述（在端点上 Lean 的值使等式不成立）；四个区域的估计在闭区间上陈述，原稿第 500 行写「端点由连续性覆盖」。
- `tsum` 对不可和级数取 $0$：`dilog` 只在 $[0,3/4]$ 上使用，级数由几何级数控制；`lobRhoRadial` 只在 $0<w<1$ 上使用。
- 区间积分对不可积函数取 $0$：$x\mapsto A_x(\theta)$ 在 $[0,D]$ 上连续，可积。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Set

/-! ### 定义（第 468、482、491、494 行） -/

/-- 二重对数 $\operatorname{Li}_2(x)=\sum_{n\ge1}x^n/n^2$（第 468 行）。求和下标从 $0$ 起，第 $n$ 项对应原稿的 $n+1$。 -/
noncomputable def dilog (x : ℝ) : ℝ := ∑' n : ℕ, x ^ (n + 1) / ((n : ℝ) + 1) ^ 2

/-- 倾斜系数 $\lambda=-u+D/2$，$D=-\log\rho$（第 482 行）。 -/
noncomputable def highTilt (ρ : ℝ) : ℝ := -uConst + -Real.log ρ / 2

/-- $G_\rho(s,t)=3\Lambda_\rho(s)+4\Lambda_\rho(t)-6\Lambda(s+t)-2\Lambda(t)-\lambda(3s+4t-3\pi)$（第 491 行），即
$F_\rho(s,t)-\lambda(3s+4t-3\pi)$。 -/
noncomputable def gRho (ρ s t : ℝ) : ℝ := fRho ρ s t - highTilt ρ * (3 * s + 4 * t - 3 * π)

/-- $A_x(\theta)=\arctan(\tanh(x/2)\cot\theta)$，$0<\theta<\pi$（第 494 行）。 -/
noncomputable def aX (x θ : ℝ) : ℝ := Real.arctan (Real.tanh (x / 2) * Real.cot θ)

/-! ### 定义的锚点 -/

/-- 本模块内部：$\operatorname{Li}_2$ 的级数在 $[0,1)$ 上可和（几何级数控制）。 -/
private theorem s6b1_dilog_summable {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    Summable (fun n : ℕ => x ^ (n + 1) / ((n : ℝ) + 1) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n => div_nonneg (pow_nonneg h0 _) (by positivity))
    (fun n => ?_) ((summable_geometric_of_lt_one h0 h1).mul_left x)
  have hd : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  calc x ^ (n + 1) / ((n : ℝ) + 1) ^ 2 ≤ x ^ (n + 1) := div_le_self (pow_nonneg h0 _) hd
    _ = x * x ^ n := by ring

/-- 本模块内部：$\operatorname{Li}_2$ 自第 $k$ 项起的尾项不超过几何级数上界 $x^{k+1}/(k+1)^2\cdot(1-x)^{-1}$。 -/
private theorem s6b1_dilog_tail {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (k : ℕ) :
    ∑' i : ℕ, x ^ (i + k + 1) / (((i + k : ℕ) : ℝ) + 1) ^ 2 ≤
      x ^ (k + 1) / ((k : ℝ) + 1) ^ 2 * (1 - x)⁻¹ := by
  have hgs : Summable (fun i : ℕ => x ^ (k + 1) / ((k : ℝ) + 1) ^ 2 * x ^ i) :=
    (summable_geometric_of_lt_one h0 h1).mul_left _
  have hnn : ∀ i : ℕ, 0 ≤ x ^ (i + k + 1) / (((i + k : ℕ) : ℝ) + 1) ^ 2 := fun i =>
    div_nonneg (pow_nonneg h0 _) (by positivity)
  have hterm : ∀ i : ℕ, x ^ (i + k + 1) / (((i + k : ℕ) : ℝ) + 1) ^ 2 ≤
      x ^ (k + 1) / ((k : ℝ) + 1) ^ 2 * x ^ i := by
    intro i
    have hk : (k : ℝ) ≤ ((i + k : ℕ) : ℝ) := by
      push_cast
      linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    have hA : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
    have hd : ((k : ℝ) + 1) ^ 2 ≤ (((i + k : ℕ) : ℝ) + 1) ^ 2 := by
      have hk1 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    have hp : 0 ≤ x ^ (k + 1) * x ^ i := mul_nonneg (pow_nonneg h0 _) (pow_nonneg h0 _)
    have e : x ^ (i + k + 1) = x ^ (k + 1) * x ^ i := by ring
    have e2 : x ^ (k + 1) / ((k : ℝ) + 1) ^ 2 * x ^ i = x ^ (k + 1) * x ^ i / ((k : ℝ) + 1) ^ 2 := by
      ring
    rw [e, e2]
    exact div_le_div_of_nonneg_left hp hA hd
  calc ∑' i : ℕ, x ^ (i + k + 1) / (((i + k : ℕ) : ℝ) + 1) ^ 2
      ≤ ∑' i : ℕ, x ^ (k + 1) / ((k : ℝ) + 1) ^ 2 * x ^ i :=
        Summable.tsum_le_tsum hterm (Summable.of_nonneg_of_le hnn hterm hgs) hgs
    _ = x ^ (k + 1) / ((k : ℝ) + 1) ^ 2 * (1 - x)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one h0 h1]

/-- 锚点：$\operatorname{Li}_2(1/4)\approx0.267653$。 -/
theorem dilog_quarter : 2676 / 10000 < dilog (1 / 4) ∧ dilog (1 / 4) < 2677 / 10000 := by
  have hs := s6b1_dilog_summable (x := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  have hsplit : ∑ n ∈ Finset.range 5, (1 / 4 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 +
      ∑' i : ℕ, (1 / 4 : ℝ) ^ (i + 5 + 1) / (((i + 5 : ℕ) : ℝ) + 1) ^ 2 = dilog (1 / 4) :=
    hs.sum_add_tsum_nat_add 5
  have htail := s6b1_dilog_tail (x := (1 / 4 : ℝ)) (by norm_num) (by norm_num) 5
  have hnn : 0 ≤ ∑' i : ℕ, (1 / 4 : ℝ) ^ (i + 5 + 1) / (((i + 5 : ℕ) : ℝ) + 1) ^ 2 :=
    tsum_nonneg fun i => by positivity
  have hfin : (2676 / 10000 : ℝ) < ∑ n ∈ Finset.range 5, (1 / 4 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 ∧
      ∑ n ∈ Finset.range 5, (1 / 4 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 < 26765 / 100000 := by
    norm_num [Finset.sum_range_succ]
  have htb : (1 / 4 : ℝ) ^ (5 + 1) / (((5 : ℕ) : ℝ) + 1) ^ 2 * (1 - 1 / 4)⁻¹ < 1 / 100000 := by
    norm_num
  constructor
  · linarith [hfin.1]
  · linarith [hfin.2]

/-- 锚点：$\rho=1$ 时 $\lambda=-u$；$\rho=3/4$ 时 $\lambda=-u+\log(4/3)/2\approx-0.050159$。 -/
theorem highTilt_anchor :
    highTilt 1 = -uConst ∧ -51 / 1000 < highTilt (3 / 4) ∧ highTilt (3 / 4) < -50 / 1000 := by
  sorry

/-- 锚点：「特别地 $G_1=G$」（第 494 行）。 -/
theorem gRho_one (s t : ℝ) : gRho 1 s t = GFn s t := by
  sorry

/-- 锚点：$G_{3/4}(0.83,1.728)\approx3.926295$（$G(0.83,1.728)\approx4.130571$）。 -/
theorem gRho_three_quarters_anchor :
    392 / 100 < gRho (3 / 4) (83 / 100) (1728 / 1000) ∧ gRho (3 / 4) (83 / 100) (1728 / 1000) < 393 / 100 := by
  sorry

/-- 锚点：$\tanh(\log3/2)=1/2$，$A_{\log3}(\pi/4)=\arctan(1/2)\approx0.463648$。 -/
theorem aX_log_three_pi_div_four :
    463 / 1000 < aX (Real.log 3) (π / 4) ∧ aX (Real.log 3) (π / 4) < 464 / 1000 := by
  sorry

/-- 锚点：$A_{\log3}(3\pi/4)=-\arctan(1/2)$（$\cot\theta<0$，钉住符号）。 -/
theorem aX_log_three_three_pi_div_four :
    -464 / 1000 < aX (Real.log 3) (3 * π / 4) ∧ aX (Real.log 3) (3 * π / 4) < -463 / 1000 := by
  sorry

/-- 锚点：$A_{\log3}(\pi/6)=\arctan(\sqrt3/2)\approx0.713724$。排除 $\cot$ 写成 $\tan$ 的错误（换成 $\tan$ 时值约 $0.281035$）。 -/
theorem aX_log_three_pi_div_six :
    7137236 / 10000000 < aX (Real.log 3) (π / 6) ∧ aX (Real.log 3) (π / 6) < 7137251 / 10000000 := by
  sorry

/-- 见证：第 460 行的前提可满足：$x=(\pi,\pi,\pi,0)$、$y=(0,0,0,0)$，第四行角为 $0$，总角 $3\pi$。 -/
theorem zero_end_witness :
    AnglesIcc ![π, π, π, 0] ![0, 0, 0, 0] ∧ (![π, π, π, 0] : Fin 4 → ℝ) 3 = 0 ∧
      totalAngle ![π, π, π, 0] ![0, 0, 0, 0] = 3 * π := by
  refine ⟨⟨fun i => ?_, fun j => ?_⟩, by simp, ?_⟩
  · fin_cases i <;> simp [Real.pi_pos.le]
  · fin_cases j <;> simp [Real.pi_pos.le]
  · norm_num [totalAngle, Fin.sum_univ_four] <;> ring

/-! ### 第 466 行：$\rho=0$

原文：「当 $\rho=0$ 时，$E_0=-\frac12\sum_{i,j=1}^4\Lambda(x_i+y_j)$。拆为四个循环匹配，每组四个模 $\pi$ 角和 $w_i$ 之和为 $\pi$ 的整数倍。
在给定总和的紧切片上取极值，非端点坐标必有相同的导数 $-\log(2\sin w)$，故只能取某 $\theta$ 或 $\pi-\theta$。逐对删去互补角不改变
函数和与总和的模 $\pi$ 同余类，余下 $k\in\{2,3,4\}$ 个相等角 $m\pi/k$，逐一核验得 $\sum_{i=1}^4\Lambda(w_i)\le\max\{4\Lambda(\pi/4),3U\}$；
取补角得负和亦受此界控制。利用 $\Lambda(\pi/4)<(1-1/9+1/25)/2$，有 $E_0<93/25$。」 -/

/-- 第 466 行：$E_0=-\frac12\sum_{i,j}\Lambda(x_i+y_j)$。 -/
theorem eRho_zero_eq (x y : Fin 4 → ℝ) : eRho 0 x y = -(1 / 2) * ∑ i, ∑ j, lobachevsky (x i + y j) := by
  have h0 : ∀ t : ℝ, lobachevskyRho 0 t = 0 := fun t => by
    unfold lobachevskyRho
    simp
  unfold eRho
  simp only [h0, Finset.sum_const_zero]
  ring

/-- 第 466 行「拆为四个循环匹配」：$\sum_{i,j}\Lambda(x_i+y_j)=\sum_k\sum_i\Lambda(x_i+y_{i+k})$，每个匹配的角和之和是总角。 -/
theorem sum_lob_eq_sum_matchings (x y : Fin 4 → ℝ) :
    ∑ i, ∑ j, lobachevsky (x i + y j) = ∑ k : Fin 4, ∑ i, lobachevsky (x i + y (i + k)) ∧
      ∀ k : Fin 4, ∑ i, (x i + y (i + k)) = totalAngle x y := by
  refine ⟨?_, fun k => ?_⟩
  · calc ∑ i, ∑ j, lobachevsky (x i + y j)
        = ∑ i, ∑ k : Fin 4, lobachevsky (x i + y (i + k)) :=
          Finset.sum_congr rfl fun i _ =>
            (Equiv.sum_comp (Equiv.addLeft i) (fun j => lobachevsky (x i + y j))).symm
      _ = ∑ k : Fin 4, ∑ i, lobachevsky (x i + y (i + k)) := Finset.sum_comm
  · have h2 : ∑ i, y (i + k) = ∑ j, y j := Equiv.sum_comp (Equiv.addRight k) y
    simp only [totalAngle, Finset.sum_add_distrib, h2]

/-- 常规补全：$\sum_i\Lambda(w_i)$ 在紧切片 `gSlice c` 上取到最大值（切片非空时）。 -/
theorem exists_isMaxOn_sum_lob_slice {c : ℝ} (hc : c ∈ Icc 0 (4 * π)) :
    ∃ w ∈ gSlice c, IsMaxOn (fun v : Fin 4 → ℝ => ∑ i, lobachevsky (v i)) (gSlice c) w := by
  have hne : (gSlice c).Nonempty := by
    refine ⟨fun _ => c / 4, fun i => ⟨by dsimp only; linarith [hc.1],
      by dsimp only; linarith [hc.2, Real.pi_pos]⟩, ?_⟩
    simp only [Fin.sum_univ_four]
    ring
  have hcont : Continuous (fun v : Fin 4 → ℝ => ∑ i, lobachevsky (v i)) :=
    continuous_finsetSum _ fun i _ => continuous_lobachevsky.comp (continuous_apply i)
  exact (isCompact_gSlice c).exists_isMaxOn hne hcont.continuousOn

/-- 本模块内部：两点同和微调的和，形式同 `CurvatureComparison.lean` 中的同名私有引理。 -/
private theorem s6b1_sum_update_two (g : ℝ → ℝ) (w : Fin 4 → ℝ) {i j : Fin 4} (hij : i ≠ j) (a b : ℝ) :
    ∑ k, g (Function.update (Function.update w i a) j b k) =
      ∑ k, g (w k) - g (w i) - g (w j) + g a + g b := by
  fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_four, Function.update_apply] <;> ring

/-- 本模块内部：最大点处两个内点坐标沿保和方向微调，$\varepsilon\mapsto\Lambda(w_i+\varepsilon)+\Lambda(w_j-\varepsilon)$ 在 $0$ 处局部极大。 -/
private theorem s6b1_isLocalMax_pair {S : ℝ} {w : Fin 4 → ℝ} (hw : w ∈ gSlice S)
    (hmax : IsMaxOn (fun v : Fin 4 → ℝ => ∑ i, lobachevsky (v i)) (gSlice S) w) {i j : Fin 4}
    (hij : i ≠ j) (hi : w i ∈ Set.Ioo 0 π) (hj : w j ∈ Set.Ioo 0 π) :
    IsLocalMax (fun ε => lobachevsky (w i + ε) + lobachevsky (w j - ε)) 0 := by
  have hA : Set.Ioo (-w i) (π - w i) ∈ nhds (0 : ℝ) :=
    Ioo_mem_nhds (by linarith [hi.1]) (by linarith [hi.2])
  have hB : Set.Ioo (w j - π) (w j) ∈ nhds (0 : ℝ) :=
    Ioo_mem_nhds (by linarith [hj.2]) (by linarith [hj.1])
  unfold IsLocalMax IsMaxFilter
  filter_upwards [hA, hB] with ε hε1 hε2
  have hpt : Function.update (Function.update w i (w i + ε)) j (w j - ε) ∈ gSlice S := by
    refine ⟨fun k => ?_, ?_⟩
    · by_cases hkj : k = j
      · rw [hkj, Function.update_self]
        exact ⟨by linarith [hε2.2], by linarith [hε2.1]⟩
      · rw [Function.update_of_ne hkj]
        by_cases hki : k = i
        · rw [hki, Function.update_self]
          exact ⟨by linarith [hε1.1], by linarith [hε1.2]⟩
        · rw [Function.update_of_ne hki]
          exact hw.1 k
    · have hs := s6b1_sum_update_two (fun x => x) w hij (w i + ε) (w j - ε)
      linarith [hw.2]
  have hle : ∑ k, lobachevsky (Function.update (Function.update w i (w i + ε)) j (w j - ε) k) ≤
      ∑ k, lobachevsky (w k) := isMaxOn_iff.mp hmax _ hpt
  have hgs := s6b1_sum_update_two lobachevsky w hij (w i + ε) (w j - ε)
  show lobachevsky (w i + ε) + lobachevsky (w j - ε) ≤ lobachevsky (w i + 0) + lobachevsky (w j - 0)
  rw [add_zero, sub_zero]
  linarith

/-- 第 466 行「非端点坐标必有相同的导数 $-\log(2\sin w)$，故只能取某 $\theta$ 或 $\pi-\theta$」：最大点处任意两个落在 $(0,\pi)$
内的坐标正弦相等。 -/
theorem sin_eq_of_isMaxOn_slice {c : ℝ} {w : Fin 4 → ℝ} (hw : w ∈ gSlice c)
    (hmax : IsMaxOn (fun v : Fin 4 → ℝ => ∑ i, lobachevsky (v i)) (gSlice c) w) {i j : Fin 4}
    (hi : w i ∈ Ioo 0 π) (hj : w j ∈ Ioo 0 π) : Real.sin (w i) = Real.sin (w j) := by
  by_cases hij : i = j
  · rw [hij]
  have hloc := s6b1_isLocalMax_pair hw hmax hij hi hj
  have hpi : 0 < Real.sin (w i) := Real.sin_pos_of_pos_of_lt_pi hi.1 hi.2
  have hpj : 0 < Real.sin (w j) := Real.sin_pos_of_pos_of_lt_pi hj.1 hj.2
  have hfi : HasDerivAt lobachevsky (-Real.log |2 * Real.sin (w i)|) (w i + 0) := by
    rw [add_zero]
    exact hasDerivAt_lobachevsky hpi.ne'
  have hfj : HasDerivAt lobachevsky (-Real.log |2 * Real.sin (w j)|) (w j - 0) := by
    rw [sub_zero]
    exact hasDerivAt_lobachevsky hpj.ne'
  have hd := (hfi.comp_const_add (w i) 0).add (hfj.comp_const_sub (w j) 0)
  have h0 := hloc.hasDerivAt_eq_zero hd
  rw [abs_of_pos (mul_pos two_pos hpi), abs_of_pos (mul_pos two_pos hpj)] at h0
  have hlog : Real.log (2 * Real.sin (w i)) = Real.log (2 * Real.sin (w j)) := by linarith
  have h2 : 2 * Real.sin (w i) = 2 * Real.sin (w j) :=
    Real.log_injOn_pos (Set.mem_Ioi.2 (mul_pos two_pos hpi)) (Set.mem_Ioi.2 (mul_pos two_pos hpj)) hlog
  linarith

/-- 本模块内部：闭区间 $[0,\pi]$ 上不在开区间内的点只能是端点 $0$ 或 $\pi$。 -/
private theorem s6b1_endpoint {x : ℝ} (hx : x ∈ Icc 0 π) (hn : x ∉ Ioo 0 π) : x = 0 ∨ x = π := by
  rcases eq_or_lt_of_le hx.1 with h0 | h0
  · exact Or.inl h0.symm
  rcases eq_or_lt_of_le hx.2 with h1 | h1
  · exact Or.inr h1
  exact absurd ⟨h0, h1⟩ hn

/-- 本模块内部：$x,y\in(0,\pi)$ 且 $\sin x=\sin y$ 时 $x=y$ 或 $x=\pi-y$。 -/
private theorem s6b1_eq_or_eq_pi_sub {x y : ℝ} (hx : x ∈ Ioo 0 π) (hy : y ∈ Ioo 0 π)
    (h : Real.sin x = Real.sin y) : x = y ∨ x = π - y := by
  have hpi := Real.pi_pos
  obtain ⟨k, hk | hk⟩ := Real.sin_eq_sin_iff.mp h
  · have h1 : (k : ℝ) < 1 := by nlinarith [hx.1, hx.2, hy.1, hy.2, hpi, hk]
    have h2 : (-1 : ℝ) < k := by nlinarith [hx.1, hx.2, hy.1, hy.2, hpi, hk]
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    have hk0 : k = 0 := by omega
    left
    rw [hk0] at hk
    norm_num at hk
    linarith
  · have h1 : (k : ℝ) < 1 := by nlinarith [hx.1, hx.2, hy.1, hy.2, hpi, hk]
    have h2 : (-1 : ℝ) < k := by nlinarith [hx.1, hx.2, hy.1, hy.2, hpi, hk]
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    have hk0 : k = 0 := by omega
    right
    rw [hk0] at hk
    norm_num at hk
    linarith

/-- 第 466 行「逐对删去互补角……余下 $k\in\{2,3,4\}$ 个相等角 $m\pi/k$，逐一核验」：坐标在 $[0,\pi]$ 内、总和是 $\pi$ 的整数倍、
内点坐标正弦两两相等时，$\sum_i\Lambda(w_i)\le\max\{4\Lambda(\pi/4),3U\}$。 -/
theorem sum_lob_le_of_sin_eq {w : Fin 4 → ℝ} (hw : ∀ i, w i ∈ Icc 0 π) (hsum : ∃ n : ℤ, ∑ i, w i = n * π)
    (hsin : ∀ i j, w i ∈ Ioo 0 π → w j ∈ Ioo 0 π → Real.sin (w i) = Real.sin (w j)) :
    ∑ i, lobachevsky (w i) ≤ max (4 * lobachevsky (π / 4)) (3 * lobachevsky (π / 6)) := by
  obtain ⟨n, hn⟩ := hsum
  have hM0 : 0 ≤ max (4 * lobachevsky (π / 4)) (3 * lobachevsky (π / 6)) :=
    le_max_of_le_left (by linarith [zero_lt_lobachevsky_pi_div_four])
  by_cases hI : ∃ i0, w i0 ∈ Ioo 0 π
  swap
  · push_neg at hI
    have h0 : ∀ i, lobachevsky (w i) = 0 := by
      intro i
      rcases s6b1_endpoint (hw i) (hI i) with h | h <;> rw [h] <;> simp [lobachevsky_zero, lobachevsky_pi]
    simp only [h0, Finset.sum_const_zero]
    exact hM0
  obtain ⟨i0, hi0⟩ := hI
  -- 取 θ ∈ (0, π/2]，使 sin θ = sin w_{i0}（θ 与 π-θ 同正弦，取较小者）
  obtain ⟨θ, hθI, hθs⟩ : ∃ θ : ℝ, θ ∈ Ioc 0 (π / 2) ∧ Real.sin θ = Real.sin (w i0) := by
    by_cases h : w i0 ≤ π / 2
    · exact ⟨w i0, ⟨hi0.1, h⟩, rfl⟩
    · push_neg at h
      exact ⟨π - w i0, ⟨by linarith [hi0.2], by linarith [hi0.1]⟩, Real.sin_pi_sub _⟩
  have hθ0 : 0 < θ := hθI.1
  have hθπ : θ ≤ π / 2 := hθI.2
  have hθO : θ ∈ Ioo 0 π := ⟨hθ0, by linarith [Real.pi_pos]⟩
  have hLθ : 0 ≤ lobachevsky θ := lobachevsky_nonneg hθ0.le hθπ
  -- 每个坐标 w_i = a_i θ + b_i π，且 Λ(w_i) = a_i Λ(θ)，a_i ≤ 1
  have hclaim : ∀ i, ∃ a b : ℤ, a ≤ 1 ∧ w i = (a : ℝ) * θ + (b : ℝ) * π ∧
      lobachevsky (w i) = (a : ℝ) * lobachevsky θ := by
    intro i
    by_cases hi : w i ∈ Ioo 0 π
    · have hs : Real.sin (w i) = Real.sin θ := (hsin i i0 hi hi0).trans hθs.symm
      rcases s6b1_eq_or_eq_pi_sub hi hθO hs with h | h
      · exact ⟨1, 0, by norm_num, by rw [h]; norm_num, by rw [h]; norm_num⟩
      · refine ⟨-1, 1, by norm_num, ?_, ?_⟩
        · rw [h]; push_cast; ring
        · rw [h, show π - θ = -θ + π by ring, lobachevsky_add_pi, lobachevsky_neg]
          norm_num
    · rcases s6b1_endpoint (hw i) hi with h | h
      · refine ⟨0, 0, by norm_num, ?_, ?_⟩
        · rw [h]; norm_num
        · rw [h, lobachevsky_zero]; norm_num
      · refine ⟨0, 1, by norm_num, ?_, ?_⟩
        · rw [h]; norm_num
        · rw [h, lobachevsky_pi]; norm_num
  choose a b ha hwab hΛ using hclaim
  obtain ⟨D, hD⟩ : ∃ D : ℤ, D = ∑ i, a i := ⟨_, rfl⟩
  have hDθ : (D : ℝ) * θ = ((n - ∑ i, b i : ℤ) : ℝ) * π := by
    have h1 : ∑ i, w i = ∑ i, ((a i : ℝ) * θ + (b i : ℝ) * π) :=
      Finset.sum_congr rfl fun i _ => hwab i
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hn] at h1
    have hD' : (D : ℝ) = ∑ i, (a i : ℝ) := by rw [hD, Int.cast_sum]
    rw [hD']
    push_cast
    linarith
  have hΛsum : ∑ i, lobachevsky (w i) = (D : ℝ) * lobachevsky θ := by
    rw [Finset.sum_congr rfl fun i _ => hΛ i, ← Finset.sum_mul, hD, Int.cast_sum]
  rw [hΛsum]
  have hDle : D ≤ 4 := by
    rw [hD]
    simp only [Fin.sum_univ_four]
    linarith [ha 0, ha 1, ha 2, ha 3]
  by_cases hD0 : D ≤ 0
  · have hD0' : (D : ℝ) ≤ 0 := by exact_mod_cast hD0
    nlinarith [hLθ, hD0', hM0]
  have hD1 : 1 ≤ D := by omega
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (show (0 : ℤ) < D by omega)
  have hDnn : (0 : ℝ) ≤ D := hDpos.le
  obtain ⟨m, hm⟩ : ∃ m : ℤ, n - ∑ i, b i = m := ⟨_, rfl⟩
  rw [hm] at hDθ
  have hmpos : (0 : ℝ) < m := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_pos hDpos hθ0, Real.pi_pos]
  have hm2 : 2 * (m : ℝ) ≤ D := by
    nlinarith [mul_nonneg hDnn (sub_nonneg.2 hθπ), Real.pi_pos]
  have hmZ : 0 < m := by exact_mod_cast hmpos
  have hm2Z : 2 * m ≤ D := by exact_mod_cast hm2
  interval_cases D
  · omega
  · have hm1 : m = 1 := by omega
    subst hm1
    have hθv : θ = π / 2 := by push_cast at hDθ; linarith
    rw [hθv, lobachevsky_pi_div_two]
    push_cast
    linarith
  · have hm1 : m = 1 := by omega
    subst hm1
    have hθv : θ = π / 3 := by push_cast at hDθ; linarith
    rw [hθv, lobachevsky_pi_div_three]
    have := le_max_right (4 * lobachevsky (π / 4)) (3 * lobachevsky (π / 6))
    push_cast
    linarith [lobachevsky_pi_div_six_pos]
  · rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl
    · have hθv : θ = π / 4 := by push_cast at hDθ; linarith
      rw [hθv]
      have := le_max_left (4 * lobachevsky (π / 4)) (3 * lobachevsky (π / 6))
      push_cast
      linarith
    · have hθv : θ = π / 2 := by push_cast at hDθ; linarith
      rw [hθv, lobachevsky_pi_div_two]
      push_cast
      linarith

/-- 本模块内部：$\Lambda$ 对整数倍 $\pi$ 的平移不变。 -/
private theorem s6b1_lob_periodic_int (k : ℤ) (t : ℝ) : lobachevsky (t + k * π) = lobachevsky t :=
  (Function.Periodic.int_mul (show Function.Periodic lobachevsky π from fun s => lobachevsky_add_pi s) k) t

/-- 本模块内部：$[0,\pi]^4$ 内、和为 $\pi$ 的整数倍时的上界。取切片上的最大点，再由候选核验（`sum_lob_le_of_sin_eq`）。 -/
private theorem s6b1_sum_lob_le_box {w : Fin 4 → ℝ} (hw : ∀ i, w i ∈ Icc 0 π)
    (hsum : ∃ n : ℤ, ∑ i, w i = n * π) :
    ∑ i, lobachevsky (w i) ≤ max (4 * lobachevsky (π / 4)) (3 * lobachevsky (π / 6)) := by
  obtain ⟨n, hn⟩ := hsum
  have hc : ∑ i, w i ∈ Icc (0 : ℝ) (4 * π) := by
    have h0 := hw 0
    have h1 := hw 1
    have h2 := hw 2
    have h3 := hw 3
    simp only [Fin.sum_univ_four]
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  obtain ⟨v, hv, hmax⟩ := exists_isMaxOn_sum_lob_slice hc
  have hvsum : ∃ m : ℤ, ∑ i, v i = m * π := ⟨n, hv.2.trans hn⟩
  have hle := sum_lob_le_of_sin_eq hv.1 hvsum
    (fun i j hi hj => sin_eq_of_isMaxOn_slice hv hmax hi hj)
  have hwmem : w ∈ gSlice (∑ i, w i) := ⟨hw, rfl⟩
  have hcmp : ∑ i, lobachevsky (w i) ≤ ∑ i, lobachevsky (v i) := isMaxOn_iff.mp hmax w hwmem
  exact hcmp.trans hle

/-- 第 466 行：四个实数之和是 $\pi$ 的整数倍时 $\sum_i\Lambda(w_i)\le\max\{4\Lambda(\pi/4),3U\}$（先模 $\pi$ 归约到 $[0,\pi)$）。
随机取样的最大值约 $1.83091$，$4\Lambda(\pi/4)\approx1.83193$。 -/
theorem sum_lob_le_of_sum_mem {w : Fin 4 → ℝ} (hsum : ∃ n : ℤ, ∑ i, w i = n * π) :
    ∑ i, lobachevsky (w i) ≤ max (4 * lobachevsky (π / 4)) (3 * lobachevsky (π / 6)) := by
  obtain ⟨n, hn⟩ := hsum
  have hpi := Real.pi_pos
  have hfl : ∀ i, ((⌊w i / π⌋ : ℤ) : ℝ) * π ≤ w i ∧ w i < (((⌊w i / π⌋ : ℤ) : ℝ) + 1) * π := by
    intro i
    exact ⟨(le_div_iff₀ hpi).mp (Int.floor_le _), (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one _)⟩
  have hu_mem : ∀ i, w i - ((⌊w i / π⌋ : ℤ) : ℝ) * π ∈ Icc 0 π := by
    intro i
    obtain ⟨h1, h2⟩ := hfl i
    exact ⟨by linarith, by linarith⟩
  have hu_lob : ∀ i, lobachevsky (w i - ((⌊w i / π⌋ : ℤ) : ℝ) * π) = lobachevsky (w i) := by
    intro i
    have h := s6b1_lob_periodic_int (-⌊w i / π⌋) (w i)
    have e : w i - ((⌊w i / π⌋ : ℤ) : ℝ) * π = w i + (((-⌊w i / π⌋ : ℤ)) : ℝ) * π := by
      push_cast
      ring
    rw [e]
    exact h
  have hsu : ∑ i, (w i - ((⌊w i / π⌋ : ℤ) : ℝ) * π) = ((n - ∑ i, ⌊w i / π⌋ : ℤ) : ℝ) * π := by
    rw [Finset.sum_sub_distrib, hn, ← Finset.sum_mul]
    push_cast
    ring
  have hbox : ∑ i, lobachevsky (w i - ((⌊w i / π⌋ : ℤ) : ℝ) * π) ≤
      max (4 * lobachevsky (π / 4)) (3 * lobachevsky (π / 6)) :=
    s6b1_sum_lob_le_box (w := fun i => w i - ((⌊w i / π⌋ : ℤ) : ℝ) * π) hu_mem
      ⟨n - ∑ i, ⌊w i / π⌋, hsu⟩
  calc ∑ i, lobachevsky (w i) = ∑ i, lobachevsky (w i - ((⌊w i / π⌋ : ℤ) : ℝ) * π) :=
        Finset.sum_congr rfl fun i _ => (hu_lob i).symm
    _ ≤ _ := hbox

/-- 第 466 行「取补角得负和亦受此界控制」：$\Lambda(\pi-w)=-\Lambda(w)$，$\sum(\pi-w_i)$ 仍是 $\pi$ 的整数倍。 -/
theorem neg_sum_lob_le_of_sum_mem {w : Fin 4 → ℝ} (hsum : ∃ n : ℤ, ∑ i, w i = n * π) :
    -∑ i, lobachevsky (w i) ≤ max (4 * lobachevsky (π / 4)) (3 * lobachevsky (π / 6)) := by
  obtain ⟨n, hn⟩ := hsum
  have hrefl : ∀ t, lobachevsky (π - t) = -lobachevsky t := fun t => by
    rw [show π - t = -t + π by ring, lobachevsky_add_pi, lobachevsky_neg]
  have hs : ∃ m : ℤ, ∑ i, (π - w i) = m * π := by
    refine ⟨4 - n, ?_⟩
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hn]
    push_cast
    ring
  have h : ∑ i, lobachevsky (π - w i) ≤ max (4 * lobachevsky (π / 4)) (3 * lobachevsky (π / 6)) :=
    sum_lob_le_of_sum_mem (w := fun i => π - w i) hs
  have e : ∑ i, lobachevsky (π - w i) = -∑ i, lobachevsky (w i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => hrefl (w i)
  rw [e] at h
  exact h

/-- 第 466 行：$\Lambda(\pi/4)<(1-1/9+1/25)/2$（交错级数截在正项 $1/25$ 处）。 -/
theorem lobachevsky_pi_div_four_lt_three_terms : lobachevsky (π / 4) < (1 - 1 / 9 + 1 / 25) / 2 := by
  exact lt_of_lt_of_le lobachevsky_pi_div_four_lt (by norm_num)

/-- 第 466 行：总角为 $3\pi$ 时 $E_0<93/25$（$\max\{8C,6U\}\approx3.6639$）。 -/
theorem eRho_zero_lt {x y : Fin 4 → ℝ} (hS : totalAngle x y = 3 * π) : eRho 0 x y < 93 / 25 := by
  have hk : ∀ k : Fin 4,
      -(max (4 * lobachevsky (π / 4)) (3 * lobachevsky (π / 6))) ≤ ∑ i, lobachevsky (x i + y (i + k)) ∧
      ∑ i, lobachevsky (x i + y (i + k)) ≤ max (4 * lobachevsky (π / 4)) (3 * lobachevsky (π / 6)) := by
    intro k
    have hsum : ∃ n : ℤ, ∑ i, (x i + y (i + k)) = n * π :=
      ⟨3, by rw [(sum_lob_eq_sum_matchings x y).2 k, hS]; push_cast; ring⟩
    have h1 : -∑ i, lobachevsky (x i + y (i + k)) ≤
        max (4 * lobachevsky (π / 4)) (3 * lobachevsky (π / 6)) :=
      neg_sum_lob_le_of_sum_mem (w := fun i => x i + y (i + k)) hsum
    have h2 : ∑ i, lobachevsky (x i + y (i + k)) ≤
        max (4 * lobachevsky (π / 4)) (3 * lobachevsky (π / 6)) :=
      sum_lob_le_of_sum_mem (w := fun i => x i + y (i + k)) hsum
    exact ⟨by linarith, h2⟩
  have hE : eRho 0 x y = -(1 / 2) * ∑ k : Fin 4, ∑ i, lobachevsky (x i + y (i + k)) := by
    rw [eRho_zero_eq, (sum_lob_eq_sum_matchings x y).1]
  have hM2 : 2 * max (4 * lobachevsky (π / 4)) (3 * lobachevsky (π / 6)) < 93 / 25 := by
    have hC := lobachevsky_pi_div_four_lt_three_terms
    have hU := lobachevsky_pi_div_six_lt
    rcases le_total (4 * lobachevsky (π / 4)) (3 * lobachevsky (π / 6)) with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      linarith
  rw [hE, Fin.sum_univ_four]
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  linarith [h0.1, h1.1, h2.1, h3.1]

/-! ### 第 468 至 471 行：$\mathrm{Li}_2$ 插值

原文：「令 $\rho=3v/4$（$0\le v\le 1$）。对七个自由角的 Fourier 级数逐项减去端点线性插值，因 $v-v^n\ge 0$，以二重对数函数控制得
$E_{3v/4}\le(1-v)E_0+vE_{3/4}+\frac72[v\operatorname{Li}_2(3/4)-\operatorname{Li}_2(3v/4)]$。」 -/

/-- 本模块内部：$\Lambda_\rho(0)=0$（$\sin0=0$）。 -/
private theorem s6b1_lobRho_zero_angle (ρ : ℝ) : lobachevskyRho ρ 0 = 0 := by
  unfold lobachevskyRho
  simp

/-- 本模块内部：$\Lambda_0(t)=0$（径向级数的每项含 $\rho^{n+1}$）。 -/
private theorem s6b1_lobRho_zero_rad (t : ℝ) : lobachevskyRho 0 t = 0 := by
  unfold lobachevskyRho
  simp

/-- 本模块内部：$|a^{n+1}\sin(\cdot)/(n+1)^2|\le a^{n+1}/(n+1)^2$（$0\le a$）。 -/
private theorem s6b1_norm_sin_bound {a : ℝ} (ha : 0 ≤ a) (n : ℕ) (θ : ℝ) :
    ‖a ^ (n + 1) * Real.sin (2 * ((n : ℝ) + 1) * θ) / ((n : ℝ) + 1) ^ 2‖ ≤
      a ^ (n + 1) / ((n : ℝ) + 1) ^ 2 := by
  have h3 : (0 : ℝ) ≤ a ^ (n + 1) := pow_nonneg ha _
  have hd : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg h3, abs_of_pos hd]
  have hs : |Real.sin (2 * ((n : ℝ) + 1) * θ)| ≤ 1 := Real.abs_sin_le_one _
  have hm : a ^ (n + 1) * |Real.sin (2 * ((n : ℝ) + 1) * θ)| ≤ a ^ (n + 1) := by
    nlinarith
  exact div_le_div_of_nonneg_right hm hd.le

/-- 第 468 行：单个角的插值误差。$\Lambda_{3v/4}(\theta)-v\Lambda_{3/4}(\theta)=\frac12\sum_n(3/4)^n(v^n-v)\sin(2n\theta)/n^2$，
用 $v-v^n\ge0$、$\lvert\sin\rvert\le1$ 控制。 -/
theorem lobachevskyRho_interp_le {v : ℝ} (hv : v ∈ Icc 0 1) (θ : ℝ) :
    lobachevskyRho (3 * v / 4) θ - v * lobachevskyRho (3 / 4) θ ≤
      1 / 2 * (v * dilog (3 / 4) - dilog (3 * v / 4)) := by
  obtain ⟨hv0, hv1⟩ := hv
  have h34 : (0 : ℝ) ≤ 3 * v / 4 := by linarith
  have h34' : 3 * v / 4 < 1 := by linarith
  have hK : Summable (fun n : ℕ => (3 / 4 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2) :=
    s6b1_dilog_summable (by norm_num) (by norm_num)
  have hH : Summable (fun n : ℕ => (3 * v / 4) ^ (n + 1) / ((n : ℝ) + 1) ^ 2) :=
    s6b1_dilog_summable h34 h34'
  have hF : Summable (fun n : ℕ =>
      (3 * v / 4) ^ (n + 1) * Real.sin (2 * ((n : ℝ) + 1) * θ) / ((n : ℝ) + 1) ^ 2) :=
    Summable.of_norm_bounded hH (fun n => s6b1_norm_sin_bound h34 n θ)
  have hG : Summable (fun n : ℕ =>
      (3 / 4 : ℝ) ^ (n + 1) * Real.sin (2 * ((n : ℝ) + 1) * θ) / ((n : ℝ) + 1) ^ 2) :=
    Summable.of_norm_bounded hK (fun n => s6b1_norm_sin_bound (by norm_num) n θ)
  have key : ∀ n : ℕ,
      (3 * v / 4) ^ (n + 1) * Real.sin (2 * ((n : ℝ) + 1) * θ) / ((n : ℝ) + 1) ^ 2 -
          v * ((3 / 4 : ℝ) ^ (n + 1) * Real.sin (2 * ((n : ℝ) + 1) * θ) / ((n : ℝ) + 1) ^ 2) ≤
        v * ((3 / 4 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2) -
          (3 * v / 4) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 := by
    intro n
    have hu : (3 * v / 4) ^ (n + 1) = (3 / 4 : ℝ) ^ (n + 1) * v ^ (n + 1) := by ring
    have hP : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ (n + 1) := by positivity
    have hDi : (0 : ℝ) ≤ (((n : ℝ) + 1) ^ 2)⁻¹ := by positivity
    have hs1 : (0 : ℝ) ≤ Real.sin (2 * ((n : ℝ) + 1) * θ) + 1 := by
      linarith [Real.neg_one_le_sin (2 * ((n : ℝ) + 1) * θ)]
    have huv : v ^ (n + 1) ≤ v := pow_le_of_le_one hv0 hv1 (Nat.succ_ne_zero n)
    have hw : (0 : ℝ) ≤ v - v ^ (n + 1) := by linarith
    rw [hu]
    generalize (3 / 4 : ℝ) ^ (n + 1) = P at hP ⊢
    generalize v ^ (n + 1) = u at hw ⊢
    generalize Real.sin (2 * ((n : ℝ) + 1) * θ) = s at hs1 ⊢
    generalize ((n : ℝ) + 1) ^ 2 = D at hDi ⊢
    simp only [div_eq_mul_inv]
    nlinarith [mul_nonneg (mul_nonneg hP hDi) (mul_nonneg hw hs1)]
  have hsum_le := Summable.tsum_le_tsum key (hF.sub (hG.mul_left v)) ((hK.mul_left v).sub hH)
  have eL : lobachevskyRho (3 * v / 4) θ - v * lobachevskyRho (3 / 4) θ =
      1 / 2 * ∑' n : ℕ, ((3 * v / 4) ^ (n + 1) * Real.sin (2 * ((n : ℝ) + 1) * θ) / ((n : ℝ) + 1) ^ 2 -
          v * ((3 / 4 : ℝ) ^ (n + 1) * Real.sin (2 * ((n : ℝ) + 1) * θ) / ((n : ℝ) + 1) ^ 2)) := by
    rw [Summable.tsum_sub hF (hG.mul_left v), tsum_mul_left]
    unfold lobachevskyRho
    ring
  have eR : 1 / 2 * (v * dilog (3 / 4) - dilog (3 * v / 4)) =
      1 / 2 * ∑' n : ℕ, (v * ((3 / 4 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2) -
        (3 * v / 4) ^ (n + 1) / ((n : ℝ) + 1) ^ 2) := by
    rw [Summable.tsum_sub (hK.mul_left v) hH, tsum_mul_left]
    unfold dilog
    ring
  rw [eL, eR]
  exact mul_le_mul_of_nonneg_left hsum_le (by norm_num)

/-- 第 471 行：第四行角为 $0$ 时（$\Lambda_\rho(0)=0$，自由角七个）的插值不等式。 -/
theorem eRho_interp_le {v : ℝ} (hv : v ∈ Icc 0 1) {x y : Fin 4 → ℝ} (hx3 : x 3 = 0) :
    eRho (3 * v / 4) x y ≤
      (1 - v) * eRho 0 x y + v * eRho (3 / 4) x y + 7 / 2 * (v * dilog (3 / 4) - dilog (3 * v / 4)) := by
  have hpt := lobachevskyRho_interp_le hv
  unfold eRho
  simp only [Fin.sum_univ_four, hx3, s6b1_lobRho_zero_angle, s6b1_lobRho_zero_rad, zero_add,
    mul_zero, add_zero]
  linarith [hpt (x 0), hpt (x 1), hpt (x 2), hpt (y 0), hpt (y 1), hpt (y 2), hpt (y 3)]

/-! ### 第 474 至 477 行：切线与仿射端点

原文：「因 $\operatorname{Li}_2$ 在 $[0,3/4]$ 上凸，以 $1/2$ 处切线（斜率 $2\log 2$）作为 $-\operatorname{Li}_2(3v/4)$ 的上界，右端化为 $v$ 的
仿射函数，其最大值仅需检视两个端点」。 -/

/-- $\operatorname{Li}_2'(x)=-\log(1-x)/x$，$0<x<1$。 -/
theorem hasDerivAt_dilog {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt dilog (-Real.log (1 - x) / x) x := by
  set r : ℝ := (1 + x) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hr1 : r < 1 := by rw [hr]; linarith
  have hxr : x ∈ Set.Ioo (-r) r := ⟨by linarith, by rw [hr]; linarith⟩
  have hu : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0.le hr1
  have hderiv : HasDerivAt (fun z => ∑' n : ℕ, z ^ (n + 1) / ((n : ℝ) + 1) ^ 2)
      (∑' n : ℕ, x ^ n / ((n : ℝ) + 1)) x := by
    refine hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (-r) r)
      (g := fun (n : ℕ) (z : ℝ) => z ^ (n + 1) / ((n : ℝ) + 1) ^ 2)
      (g' := fun (n : ℕ) (z : ℝ) => z ^ n / ((n : ℝ) + 1))
      (u := fun n : ℕ => r ^ n) hu isOpen_Ioo isPreconnected_Ioo
      (fun n z _ => ?_) (fun n z hz => ?_) (y₀ := 0) ⟨by linarith, hr0⟩ ?_ hxr
    · have hd := (hasDerivAt_pow (n + 1) z).div_const (((n : ℝ) + 1) ^ 2)
      convert hd using 1
      simp only [Nat.add_sub_cancel]
      push_cast
      field_simp
    · have hz' : |z| ≤ r := abs_le.2 ⟨hz.1.le, hz.2.le⟩
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have hpow : |z| ^ n ≤ r ^ n := by gcongr
      exact (div_le_self (pow_nonneg (abs_nonneg z) n) hn1).trans hpow
    · simp
  have hval : ∑' n : ℕ, x ^ n / ((n : ℝ) + 1) = -Real.log (1 - x) / x := by
    have hS := (Real.hasSum_pow_div_log_of_abs_lt_one (x := x)
      (by rw [abs_of_pos h0]; exact h1)).div_const x
    rw [← hS.tsum_eq]
    congr 1
    funext n
    have hx0 : x ≠ 0 := h0.ne'
    field_simp
    ring
  rw [← hval]
  exact hderiv

/-- 第 474 行：$\operatorname{Li}_2$ 在 $[0,3/4]$ 上凸。 -/
theorem convexOn_dilog : ConvexOn ℝ (Icc 0 (3 / 4)) dilog := by
  refine ⟨convex_Icc 0 (3 / 4), fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hxy : a * x + b * y ∈ Icc (0 : ℝ) (3 / 4) := (convex_Icc 0 (3 / 4)) hx hy ha hb hab
  unfold dilog
  have hL := s6b1_dilog_summable hxy.1 (by linarith [hxy.2])
  have hX := s6b1_dilog_summable hx.1 (by linarith [hx.2])
  have hY := s6b1_dilog_summable hy.1 (by linarith [hy.2])
  have hterm : ∀ n : ℕ, (a * x + b * y) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 ≤
      a * (x ^ (n + 1) / ((n : ℝ) + 1) ^ 2) + b * (y ^ (n + 1) / ((n : ℝ) + 1) ^ 2) := by
    intro n
    have hc := (convexOn_pow (n + 1)).2 (Set.mem_Ici.2 hx.1) (Set.mem_Ici.2 hy.1) ha hb hab
    simp only [smul_eq_mul] at hc
    have hd : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
    have e : a * (x ^ (n + 1) / ((n : ℝ) + 1) ^ 2) + b * (y ^ (n + 1) / ((n : ℝ) + 1) ^ 2) =
        (a * x ^ (n + 1) + b * y ^ (n + 1)) / ((n : ℝ) + 1) ^ 2 := by
      ring
    rw [e]
    exact div_le_div_of_nonneg_right hc hd.le
  calc ∑' n : ℕ, (a * x + b * y) ^ (n + 1) / ((n : ℝ) + 1) ^ 2
      ≤ ∑' n : ℕ, (a * (x ^ (n + 1) / ((n : ℝ) + 1) ^ 2) + b * (y ^ (n + 1) / ((n : ℝ) + 1) ^ 2)) :=
        Summable.tsum_le_tsum hterm hL ((hX.mul_left a).add (hY.mul_left b))
    _ = a * ∑' n : ℕ, x ^ (n + 1) / ((n : ℝ) + 1) ^ 2 + b * ∑' n : ℕ, y ^ (n + 1) / ((n : ℝ) + 1) ^ 2 := by
        rw [Summable.tsum_add (hX.mul_left a) (hY.mul_left b), tsum_mul_left, tsum_mul_left]

/-- 第 474 行：$1/2$ 处切线的斜率 $-\log(1/2)/(1/2)=2\log2$。 -/
theorem dilog_slope_half : -Real.log (1 - 1 / 2) / (1 / 2) = 2 * Real.log 2 := by
  have h : (1 : ℝ) - 1 / 2 = 2⁻¹ := by norm_num
  rw [h, Real.log_inv]
  ring

/-- 第 474 行：$[0,3/4]$ 上 $\operatorname{Li}_2(x)\ge\operatorname{Li}_2(1/2)+2\log2\,(x-1/2)$。 -/
theorem dilog_tangent_le {x : ℝ} (hx : x ∈ Icc 0 (3 / 4)) :
    dilog (1 / 2) + 2 * Real.log 2 * (x - 1 / 2) ≤ dilog x := by
  have hd : HasDerivAt dilog (2 * Real.log 2) (1 / 2) := by
    rw [← dilog_slope_half]
    exact hasDerivAt_dilog (by norm_num) (by norm_num)
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (3 / 4) := ⟨by norm_num, by norm_num⟩
  rcases lt_trichotomy x (1 / 2) with h | h | h
  · have hs := convexOn_dilog.slope_le_of_hasDerivAt hx hm h hd
    rw [slope_def_field] at hs
    have hpos : (0 : ℝ) < 1 / 2 - x := by linarith
    rw [div_le_iff₀ hpos] at hs
    nlinarith
  · rw [h]
    linarith
  · have hs := convexOn_dilog.le_slope_of_hasDerivAt hm hx h hd
    rw [slope_def_field] at hs
    have hpos : (0 : ℝ) < x - 1 / 2 := by linarith
    rw [le_div_iff₀ hpos] at hs
    nlinarith

/-- 第 477 行：右端化为仿射函数后，在 $v\in[0,1]$ 上不超过两个端点值的较大者。 -/
theorem eRho_low_le_max {v : ℝ} (hv : v ∈ Icc 0 1) {x y : Fin 4 → ℝ} (hx3 : x 3 = 0) :
    eRho (3 * v / 4) x y ≤
      max (eRho 0 x y + 7 / 2 * (Real.log 2 - dilog (1 / 2)))
        (eRho (3 / 4) x y + 7 / 2 * (dilog (3 / 4) - dilog (1 / 2) - 1 / 2 * Real.log 2)) := by
  obtain ⟨hv0, hv1⟩ := hv
  have hI := eRho_interp_le (y := y) ⟨hv0, hv1⟩ hx3
  have hT : dilog (1 / 2) + 2 * Real.log 2 * (3 * v / 4 - 1 / 2) ≤ dilog (3 * v / 4) :=
    dilog_tangent_le ⟨by linarith, by linarith⟩
  have hm0 := le_max_left (eRho 0 x y + 7 / 2 * (Real.log 2 - dilog (1 / 2)))
    (eRho (3 / 4) x y + 7 / 2 * (dilog (3 / 4) - dilog (1 / 2) - 1 / 2 * Real.log 2))
  have hm1 := le_max_right (eRho 0 x y + 7 / 2 * (Real.log 2 - dilog (1 / 2)))
    (eRho (3 / 4) x y + 7 / 2 * (dilog (3 / 4) - dilog (1 / 2) - 1 / 2 * Real.log 2))
  nlinarith [mul_le_mul_of_nonneg_left hm0 (sub_nonneg.2 hv1), mul_le_mul_of_nonneg_left hm1 hv0]

/-! ### 第 480 行：$E_{3/4}$ 与三个有理界

原文：「由第 7 节引理 7.1 按列展开知 $E_{3/4}<79/20$。再取有限级数：$\operatorname{Li}_2(1/2)$ 取前七项得 $>582/1000$；
$\operatorname{Li}_2(3/4)$ 取前十项加尾项界 $(3/4)^{11}/[11^2(1-3/4)]$ 得 $<979/1000$；由 $\log 2=2\sum_{j\ge 0}3^{-2j-1}/(2j+1)$ 取前四项加
几何余项得 $693/1000<\log 2<694/1000$。两仿射端点依次小于 $93/25+7(694-582)/2000$ 与 $79/20+7(2\cdot 979-2\cdot 582-693)/4000$，均严格小于
$413/100<C_*$。」 -/

/-- 第 480 行「按列展开」：第四行角为 $0$ 时 $E_\rho=\frac1{12}\sum_{i\le3,j\le4}F_\rho(x_i,y_j)$（不用总角）。 -/
theorem eRho_eq_avg_fRho (ρ : ℝ) {x y : Fin 4 → ℝ} (hx3 : x 3 = 0) :
    eRho ρ x y = 1 / 12 * ∑ i : Fin 3, ∑ j : Fin 4, fRho ρ (x i.castSucc) (y j) := by
  have e0 : Fin.castSucc (0 : Fin 3) = (0 : Fin 4) := rfl
  have e1 : Fin.castSucc (1 : Fin 3) = (1 : Fin 4) := rfl
  have e2 : Fin.castSucc (2 : Fin 3) = (2 : Fin 4) := rfl
  unfold eRho fRho
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, e0, e1, e2, hx3, s6b1_lobRho_zero_angle, zero_add]
  ring

/-- 第 480 行：$E_{3/4}<79/20$（由引理 7.1）。 -/
theorem eRho_three_quarters_lt {x y : Fin 4 → ℝ} (hxy : AnglesIcc x y) (hx3 : x 3 = 0) :
    eRho (3 / 4) x y < 79 / 20 := by
  have hb : ∀ i : Fin 3, ∀ j : Fin 4, fRho (3 / 4) (x i.castSucc) (y j) < 79 / 20 := fun i j =>
    (le_abs_self _).trans_lt (lemma_7_1 (hxy.1 i.castSucc) (hxy.2 j))
  rw [eRho_eq_avg_fRho (3 / 4) hx3]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four]
  linarith [hb 0 0, hb 0 1, hb 0 2, hb 0 3, hb 1 0, hb 1 1, hb 1 2, hb 1 3,
    hb 2 0, hb 2 1, hb 2 2, hb 2 3]

/-- 第 480 行：$\operatorname{Li}_2(1/2)$ 不小于前七项之和（各项为正）。 -/
theorem dilog_half_ge_partial :
    ∑ n ∈ Finset.range 7, (1 / 2 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 ≤ dilog (1 / 2) := by
  exact Summable.sum_le_tsum _ (fun n _ => div_nonneg (pow_nonneg (by norm_num) _) (by positivity))
    (s6b1_dilog_summable (by norm_num) (by norm_num))

/-- 第 480 行：$\operatorname{Li}_2(1/2)>582/1000$（前七项之和约 $0.582139$，真值约 $0.582241$）。 -/
theorem dilog_half_gt : 582 / 1000 < dilog (1 / 2) := by
  have h := dilog_half_ge_partial
  have hfin : (582 / 1000 : ℝ) < ∑ n ∈ Finset.range 7, (1 / 2 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 := by
    norm_num [Finset.sum_range_succ]
  linarith

/-- 第 480 行：$\operatorname{Li}_2(3/4)$ 不超过前十项加尾项界 $(3/4)^{11}/[11^2(1-3/4)]$。 -/
theorem dilog_three_quarters_le_partial :
    dilog (3 / 4) ≤ ∑ n ∈ Finset.range 10, (3 / 4 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 +
      (3 / 4 : ℝ) ^ 11 / (11 ^ 2 * (1 - 3 / 4)) := by
  have hs := s6b1_dilog_summable (x := (3 / 4 : ℝ)) (by norm_num) (by norm_num)
  have hsplit : ∑ n ∈ Finset.range 10, (3 / 4 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 +
      ∑' i : ℕ, (3 / 4 : ℝ) ^ (i + 10 + 1) / (((i + 10 : ℕ) : ℝ) + 1) ^ 2 = dilog (3 / 4) :=
    hs.sum_add_tsum_nat_add 10
  have htail := s6b1_dilog_tail (x := (3 / 4 : ℝ)) (by norm_num) (by norm_num) 10
  have htb : (3 / 4 : ℝ) ^ (10 + 1) / (((10 : ℕ) : ℝ) + 1) ^ 2 * (1 - 3 / 4)⁻¹ =
      (3 / 4 : ℝ) ^ 11 / (11 ^ 2 * (1 - 3 / 4)) := by
    norm_num
  linarith

/-- 第 480 行：$\operatorname{Li}_2(3/4)<979/1000$（前十项加尾项约 $0.978886$，真值约 $0.978469$）。 -/
theorem dilog_three_quarters_lt : dilog (3 / 4) < 979 / 1000 := by
  have h := dilog_three_quarters_le_partial
  have hfin : ∑ n ∈ Finset.range 10, (3 / 4 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 +
      (3 / 4 : ℝ) ^ 11 / (11 ^ 2 * (1 - 3 / 4)) < 979 / 1000 := by
    norm_num [Finset.sum_range_succ]
  linarith

/-- 第 480 行：$\log2=2\sum_{j\ge0}3^{-2j-1}/(2j+1)$。 -/
theorem hasSum_log_two :
    HasSum (fun j : ℕ => 2 * ((1 / 3 : ℝ) ^ (2 * j + 1) / (2 * (j : ℝ) + 1))) (Real.log 2) := by
  have h := Real.hasSum_log_one_add_inv (a := (1 : ℝ)) one_pos
  have e1 : (1 : ℝ) + (1 : ℝ)⁻¹ = 2 := by norm_num
  rw [e1] at h
  convert h using 1
  funext j
  ring

/-- 第 480 行：取前四项加几何余项。余项 $2\sum_{j\ge4}3^{-2j-1}/(2j+1)\le2\cdot\frac{3^{-9}}{9}\cdot\frac{1}{1-1/9}$。 -/
theorem log_two_partial_bounds :
    2 * ∑ j ∈ Finset.range 4, (1 / 3 : ℝ) ^ (2 * j + 1) / (2 * (j : ℝ) + 1) ≤ Real.log 2 ∧
      Real.log 2 ≤ 2 * ∑ j ∈ Finset.range 4, (1 / 3 : ℝ) ^ (2 * j + 1) / (2 * (j : ℝ) + 1) +
        2 * ((1 / 3 : ℝ) ^ 9 / 9 / (1 - 1 / 9)) := by
  have hfac : 2 * ∑ j ∈ Finset.range 4, (1 / 3 : ℝ) ^ (2 * j + 1) / (2 * (j : ℝ) + 1) =
      ∑ j ∈ Finset.range 4, 2 * ((1 / 3 : ℝ) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) := by
    rw [Finset.mul_sum]
  have hnn : ∀ j : ℕ, 0 ≤ 2 * ((1 / 3 : ℝ) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) :=
    fun j => by positivity
  have hL := sum_le_hasSum (Finset.range 4) (fun j _ => hnn j) hasSum_log_two
  have ht := (hasSum_nat_add_iff' 4).mpr hasSum_log_two
  have hgeo := (hasSum_geometric_of_lt_one (r := (1 / 9 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (2 * ((1 / 3 : ℝ) ^ 9 / 9))
  have hle : ∀ n : ℕ, 2 * ((1 / 3 : ℝ) ^ (2 * (n + 4) + 1) / (2 * ((n + 4 : ℕ) : ℝ) + 1)) ≤
      2 * ((1 / 3 : ℝ) ^ 9 / 9) * (1 / 9 : ℝ) ^ n := by
    intro n
    have hp : (1 / 3 : ℝ) ^ (2 * (n + 4) + 1) = (1 / 3 : ℝ) ^ 9 * (1 / 9 : ℝ) ^ n := by
      rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, ← pow_mul, ← pow_add]
      congr 1
      ring
    have hden : (9 : ℝ) ≤ 2 * ((n + 4 : ℕ) : ℝ) + 1 := by
      push_cast
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hpos : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ 9 * (1 / 9 : ℝ) ^ n := by positivity
    have key : (1 / 3 : ℝ) ^ 9 * (1 / 9 : ℝ) ^ n / (2 * ((n + 4 : ℕ) : ℝ) + 1) ≤
        (1 / 3 : ℝ) ^ 9 * (1 / 9 : ℝ) ^ n / 9 :=
      div_le_div_of_nonneg_left hpos (by norm_num) hden
    rw [hp]
    linarith [key]
  have hT := hasSum_le hle ht hgeo
  have hval : 2 * ((1 / 3 : ℝ) ^ 9 / 9) * (1 - 1 / 9)⁻¹ = 2 * ((1 / 3 : ℝ) ^ 9 / 9 / (1 - 1 / 9)) := by
    ring
  rw [hfac]
  constructor
  · linarith [hL]
  · linarith [hT, hval]

/-- 第 480 行：$693/1000<\log2<694/1000$。 -/
theorem log_two_bounds_series : 693 / 1000 < Real.log 2 ∧ Real.log 2 < 694 / 1000 := by
  obtain ⟨hl, hu⟩ := log_two_partial_bounds
  have hfin : (693 / 1000 : ℝ) < 2 * ∑ j ∈ Finset.range 4, (1 / 3 : ℝ) ^ (2 * j + 1) / (2 * (j : ℝ) + 1) ∧
      2 * ∑ j ∈ Finset.range 4, (1 / 3 : ℝ) ^ (2 * j + 1) / (2 * (j : ℝ) + 1) +
        2 * ((1 / 3 : ℝ) ^ 9 / 9 / (1 - 1 / 9)) < 694 / 1000 := by
    norm_num [Finset.sum_range_succ]
  constructor
  · linarith [hfin.1]
  · linarith [hfin.2]

/-- 第 480 行：两个仿射端点的数值上界 $4.112$ 与 $4.12675$ 都小于 $413/100$。 -/
theorem low_endpoint_nums :
    (93 / 25 : ℝ) + 7 * (694 - 582) / 2000 < 413 / 100 ∧
      (79 / 20 : ℝ) + 7 * (2 * 979 - 2 * 582 - 693) / 4000 < 413 / 100 := by
  constructor <;> norm_num

/-- 第 480 行的结论：低径向段 $\rho\in[0,3/4]$ 上 $E_\rho<413/100$。 -/
theorem eRho_low_lt {ρ : ℝ} (hρ : ρ ∈ Icc 0 (3 / 4)) {x y : Fin 4 → ℝ} (hxy : AnglesIcc x y) (hx3 : x 3 = 0)
    (hS : totalAngle x y = 3 * π) : eRho ρ x y < 413 / 100 := by
  obtain ⟨hρ0, hρ1⟩ := hρ
  have hv01 : (4 * ρ / 3) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hmain := eRho_low_le_max (y := y) hv01 hx3
  have e : 3 * (4 * ρ / 3) / 4 = ρ := by ring
  rw [e] at hmain
  have h0 := eRho_zero_lt hS
  have h34 := eRho_three_quarters_lt hxy hx3
  have hb := log_two_bounds_series
  have hL12 := dilog_half_gt
  have hL34 := dilog_three_quarters_lt
  have hnum := low_endpoint_nums
  have hA0 : eRho 0 x y + 7 / 2 * (Real.log 2 - dilog (1 / 2)) < 413 / 100 := by
    linarith [hb.2, hL12, hnum.1]
  have hA1 : eRho (3 / 4) x y + 7 / 2 * (dilog (3 / 4) - dilog (1 / 2) - 1 / 2 * Real.log 2) < 413 / 100 := by
    linarith [hb.1, hL34, hL12, hnum.2, h34]
  exact lt_of_le_of_lt hmain (max_lt hA0 hA1)

/-! ### 第 482 至 498 行：高径向段的改写

原文：「令 $D=-\log\rho\in[0,\log(4/3))\subset[0,29/100)$，取倾斜系数 $\lambda=-u+D/2<0$。由总角为 $3\pi$，可将 $E_\rho$ 精确表为十二项平均
$E_\rho=\frac{1}{12}\sum_{i=1}^3\sum_{j=1}^4 G_\rho(x_i,y_j)$……特别地 $G_1=G$。对 $0<\theta<\pi$ 置 $A_x(\theta)=\arctan(\tanh(x/2)\cot\theta)$。将径向
导数恒等式 $2w\partial_w\Lambda_w(\theta)=\pi/2-\theta-A_{-\log w}(\theta)$ 从 $\rho$ 积分至 $1$，并代入 $\lambda=-u+D/2$ 消去 $s,t$ 的线性项，得
$G_\rho(s,t)-G(s,t)=-\frac{\pi D}{4}+\frac12\int_0^D[3A_x(s)+4A_x(t)]\,dx$。」

原稿写 $D\in[0,\log(4/3))$，但 $\rho=3/4$ 时 $D=\log(4/3)$；下面写成闭区间，不影响 $D<29/100$。 -/

/-- 第 482 行：$\log(4/3)<29/100$（约 $0.287682$）。 -/
theorem log_four_thirds_lt_29 : Real.log (4 / 3) < 29 / 100 := by
  sorry

/-- 第 482 行：$\rho\in[3/4,1]$ 时 $0\le D\le\log(4/3)$。 -/
theorem neg_log_mem {ρ : ℝ} (hρ : ρ ∈ Icc (3 / 4 : ℝ) 1) : -Real.log ρ ∈ Icc 0 (Real.log (4 / 3)) := by
  sorry

/-- 第 482 行：$\lambda=-u+D/2<0$。 -/
theorem highTilt_neg {ρ : ℝ} (hρ : ρ ∈ Icc (3 / 4 : ℝ) 1) : highTilt ρ < 0 := by
  sorry

/-- 第 485 行：第四行角为 $0$、总角 $3\pi$ 时 $E_\rho=\frac1{12}\sum_{i\le3,j\le4}G_\rho(x_i,y_j)$（倾斜项的平均为 $0$）。 -/
theorem eRho_eq_avg_gRho (ρ : ℝ) {x y : Fin 4 → ℝ} (hx3 : x 3 = 0) (hS : totalAngle x y = 3 * π) :
    eRho ρ x y = 1 / 12 * ∑ i : Fin 3, ∑ j : Fin 4, gRho ρ (x i.castSucc) (y j) := by
  sorry

/-- 第 494 行「径向导数恒等式」：$0<w<1$、$0<\theta<\pi$ 时 $2w\,\partial_w\Lambda_w(\theta)=\pi/2-\theta-A_{-\log w}(\theta)$
（导数见 `hasDerivAt_lobachevskyRho_radial`）。原稿没有给推导。 -/
theorem two_mul_lobRhoRadial_eq {w θ : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hθ : θ ∈ Ioo 0 π) :
    2 * w * lobRhoRadial w θ = π / 2 - θ - aX (-Real.log w) θ := by
  sorry

/-- 第 497 行：$\rho\in[3/4,1]$、$s,t\in(0,\pi)$ 时 $G_\rho(s,t)-G(s,t)=-\pi D/4+\frac12\int_0^D[3A_x(s)+4A_x(t)]\,dx$。 -/
theorem gRho_sub_GFn {ρ s t : ℝ} (hρ : ρ ∈ Icc (3 / 4 : ℝ) 1) (hs : s ∈ Ioo 0 π) (ht : t ∈ Ioo 0 π) :
    gRho ρ s t - GFn s t =
      -(π * -Real.log ρ) / 4 + 1 / 2 * ∫ x in (0 : ℝ)..(-Real.log ρ), (3 * aX x s + 4 * aX x t) := by
  sorry

/-! ### 第 500 至 504 行：四个区域

原文：「利用 $A_x(\theta)\le\min(\pi/2,(\cot\theta)_+ x/2)$ 分区域估计（端点由连续性覆盖）」。四个区域覆盖 $[0,\pi]^2$：
$s,t\le\pi/4$；$s,t\ge\pi/12$ 且至少一角不小于 $\pi/4$；$s\le\pi/12$ 且 $t\ge\pi/4$；$t\le\pi/12$ 且 $s\ge\pi/4$。 -/

/-- 第 500 行：$x\ge0$、$0<\theta<\pi$ 时 $A_x(\theta)\le\min(\pi/2,(\cot\theta)_+x/2)$。 -/
theorem aX_le {x θ : ℝ} (hx : 0 ≤ x) (hθ : θ ∈ Ioo 0 π) :
    aX x θ ≤ min (π / 2) (max (Real.cot θ) 0 * x / 2) := by
  sorry

/-- 第 500 行「端点由连续性覆盖」：$G_\rho$ 对 $(s,t)$ 连续。 -/
theorem continuous_gRho_pair {ρ : ℝ} (hρ : ρ ∈ Icc (3 / 4 : ℝ) 1) :
    Continuous (fun p : ℝ × ℝ => gRho ρ p.1 p.2) := by
  sorry

/-- 第 501 行：$s,t\le\pi/4$ 时倾斜项非正（$\lambda<0$、$3s+4t-3\pi<0$）。 -/
theorem highTilt_term_nonpos {ρ s t : ℝ} (hρ : ρ ∈ Icc (3 / 4 : ℝ) 1) (hs : s ∈ Icc 0 (π / 4))
    (ht : t ∈ Icc 0 (π / 4)) : -(highTilt ρ * (3 * s + 4 * t - 3 * π)) ≤ 0 := by
  sorry

/-- 第 501 行：$s,t\le\pi/4$ 时 $G_\rho\le7U$（$\Lambda(t),\Lambda(s+t)\ge0$，$\Lambda_\rho\le\Lambda_+\le U$）。 -/
theorem gRho_le_case_low {ρ s t : ℝ} (hρ : ρ ∈ Icc (3 / 4 : ℝ) 1) (hs : s ∈ Icc 0 (π / 4))
    (ht : t ∈ Icc 0 (π / 4)) : gRho ρ s t ≤ 7 * lobachevsky (π / 6) := by
  sorry

/-- 第 501 行：$7U<4.13$（约 $3.5523$）。 -/
theorem seven_U_lt : 7 * lobachevsky (π / 6) < 413 / 100 := by
  sorry

/-- 第 502 行：$\cot(\pi/12)=2+\sqrt3$。 -/
theorem cot_pi_div_twelve : Real.cot (π / 12) = 2 + Real.sqrt 3 := by
  sorry

/-- 第 502 行：$s,t\ge\pi/12$ 且至少一角不小于 $\pi/4$ 时，积分项除以 $D$ 至多 $[4(2+\sqrt3)+3]D/4$（$D>0$）。 -/
theorem integral_aX_div_le {ρ s t : ℝ} (hρ : ρ ∈ Ico (3 / 4 : ℝ) 1) (hs : s ∈ Icc (π / 12) π)
    (ht : t ∈ Icc (π / 12) π) (hmax : π / 4 ≤ s ∨ π / 4 ≤ t) :
    (∫ x in (0 : ℝ)..(-Real.log ρ), (3 * aX x s + 4 * aX x t)) / -Real.log ρ ≤
      (4 * (2 + Real.sqrt 3) + 3) * -Real.log ρ / 4 := by
  sorry

/-- 第 502 行：$D<29/100$ 时 $[4(2+\sqrt3)+3]D/4<\pi/2$（$D=29/100$ 时约 $1.2998$）。 -/
theorem case_mid_const_lt {D : ℝ} (hD0 : 0 ≤ D) (hD : D < 29 / 100) : (4 * (2 + Real.sqrt 3) + 3) * D / 4 < π / 2 := by
  sorry

/-- 第 502 行「故 $G_\rho\le G$」。 -/
theorem gRho_le_GFn_case_mid {ρ s t : ℝ} (hρ : ρ ∈ Icc (3 / 4 : ℝ) 1) (hs : s ∈ Icc (π / 12) π)
    (ht : t ∈ Icc (π / 12) π) (hmax : π / 4 ≤ s ∨ π / 4 ≤ t) : gRho ρ s t ≤ GFn s t := by
  sorry

/-- 第 502 行「且 $D>0$ 时严格小于 $G$」。端点上的严格号要用一致的负上界 $-\pi D/4+[4(2+\sqrt3)+3]D^2/8<0$ 取极限，
单靠连续性只得非严格号。 -/
theorem gRho_lt_GFn_case_mid {ρ s t : ℝ} (hρ : ρ ∈ Ico (3 / 4 : ℝ) 1) (hs : s ∈ Icc (π / 12) π)
    (ht : t ∈ Icc (π / 12) π) (hmax : π / 4 ≤ s ∨ π / 4 ≤ t) : gRho ρ s t < GFn s t := by
  sorry

/-- 第 503 行：$s\le\pi/12$、$t\ge\pi/4$ 时 $G_\rho\le G+\pi D/2+D^2/2$（$A_x(s)\le\pi/2$、$A_x(t)\le x/2$）。 -/
theorem gRho_le_case_s_small {ρ s t : ℝ} (hρ : ρ ∈ Icc (3 / 4 : ℝ) 1) (hs : s ∈ Icc 0 (π / 12))
    (ht : t ∈ Icc (π / 4) π) :
    gRho ρ s t ≤ GFn s t + π * -Real.log ρ / 2 + (-Real.log ρ) ^ 2 / 2 := by
  sorry

/-- 第 503 行：$18/5+(22/7)(29/100)/2+(29/100)^2/2<4.11$（约 $4.09776$）。 -/
theorem case_s_small_num : (18 / 5 : ℝ) + 22 / 7 * (29 / 100) / 2 + (29 / 100) ^ 2 / 2 < 411 / 100 := by
  sorry

/-- 第 503 行的结论：$G_\rho<4.11$（用命题 5.1(2)）。 -/
theorem gRho_lt_case_s_small {ρ s t : ℝ} (hρ : ρ ∈ Icc (3 / 4 : ℝ) 1) (hs : s ∈ Icc 0 (π / 12))
    (ht : t ∈ Icc (π / 4) π) : gRho ρ s t < 411 / 100 := by
  sorry

/-- 第 504 行：$3\Lambda(s)-6\Lambda(s+t)=-3\Lambda(s+t)+3[\Lambda(s)-\Lambda(s+t)]$。 -/
theorem three_lob_sub_six_lob (s t : ℝ) :
    3 * lobachevsky s - 6 * lobachevsky (s + t) =
      -3 * lobachevsky (s + t) + 3 * (lobachevsky s - lobachevsky (s + t)) := by
  sorry

/-- 第 504 行「由 $\Lambda'\ge-\ell_2$」：$t\ge0$ 时 $\Lambda(s)-\Lambda(s+t)\le\ell_2t$。 -/
theorem lob_sub_lob_add_le (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    lobachevsky s - lobachevsky (s + t) ≤ Real.log 2 * t := by
  sorry

/-- 第 504 行：$t\le\pi/12$、$s\ge\pi/4$ 时 $G\le5U+(3\ell_2+4u)t$。 -/
theorem GFn_le_case_t_small {s t : ℝ} (hs : s ∈ Icc (π / 4) π) (ht : t ∈ Icc 0 (π / 12)) :
    GFn s t ≤ 5 * lobachevsky (π / 6) + (3 * Real.log 2 + 4 * uConst) * t := by
  sorry

/-- 第 504 行：上式 $<3.31$（$t=\pi/12$ 时约 $3.2985$，用 $U<51/100$、$\ell_2<694/1000$、$\pi<22/7$）。 -/
theorem GFn_lt_case_t_small {s t : ℝ} (hs : s ∈ Icc (π / 4) π) (ht : t ∈ Icc 0 (π / 12)) :
    GFn s t < 331 / 100 := by
  sorry

/-- 第 504 行：$G_\rho\le G+3\pi D/4+3D^2/8$（$A_x(s)\le x/2$、$A_x(t)\le\pi/2$）。 -/
theorem gRho_le_case_t_small {ρ s t : ℝ} (hρ : ρ ∈ Icc (3 / 4 : ℝ) 1) (hs : s ∈ Icc (π / 4) π)
    (ht : t ∈ Icc 0 (π / 12)) :
    gRho ρ s t ≤ GFn s t + 3 * π * -Real.log ρ / 4 + 3 * (-Real.log ρ) ^ 2 / 8 := by
  sorry

/-- 第 504 行：$3.31+3(22/7)(29/100)/4+3(29/100)^2/8<4.03$（约 $4.02511$）。 -/
theorem case_t_small_num : (331 / 100 : ℝ) + 3 * (22 / 7) * (29 / 100) / 4 + 3 * (29 / 100) ^ 2 / 8 < 403 / 100 := by
  sorry

/-- 第 504 行的结论：$G_\rho<4.03$。 -/
theorem gRho_lt_case_t_small {ρ s t : ℝ} (hρ : ρ ∈ Icc (3 / 4 : ℝ) 1) (hs : s ∈ Icc (π / 4) π)
    (ht : t ∈ Icc 0 (π / 12)) : gRho ρ s t < 403 / 100 := by
  sorry

/-! ### 第 506 行：结论

原文：「于是当 $D>0$ 时恒有 $G_\rho<C_*$；当 $D=0$ 时 $G_1=G\le C_*$。若 $E_1=C_*$，则十二项均须取到 $G$ 的唯一全局极大点
$(s_*,t_*)$（第 5 节），即三行角全为 $s_*<0.831$、四列角全为 $t_*<1.729$，此时总角 $3s_*+4t_*<9.409<3\pi$，矛盾。因此对全体容许参数均有
$E_\rho<C_*$，由紧集上连续函数取最大值即得 $\sup E_\rho<C_*$。」 -/

/-- 第 506 行：$D>0$（$3/4\le\rho<1$）时 $[0,\pi]^2$ 上 $G_\rho<C_*$（四个区域合起来，用 $C_*>4.13$）。 -/
theorem gRho_lt_cStar {ρ s t : ℝ} (hρ : ρ ∈ Ico (3 / 4 : ℝ) 1) (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π) :
    gRho ρ s t < cStar := by
  sorry

/-- 第 506 行：$D=0$ 时 $G_1=G\le C_*$。 -/
theorem gRho_one_le_cStar {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π) : gRho 1 s t ≤ cStar := by
  sorry

/-- 第 506 行：$3s_*+4t_*<9.409<3\pi$。 -/
theorem three_sStar_add_four_tStar_lt : 3 * sStar + 4 * tStar < 9409 / 1000 ∧ (9409 / 1000 : ℝ) < 3 * π := by
  sorry

/-- 第 506 行：$\rho=1$ 时 $E_1<C_*$（等号要求三行角全为 $s_*$、四列角全为 $t_*$，与总角 $3\pi$ 矛盾）。 -/
theorem eRho_one_lt_cStar {x y : Fin 4 → ℝ} (hxy : AnglesIcc x y) (hx3 : x 3 = 0) (hS : totalAngle x y = 3 * π) :
    eRho 1 x y < cStar := by
  sorry

/-- 第 506 行：高径向段 $\rho\in[3/4,1]$ 上 $E_\rho<C_*$。 -/
theorem eRho_high_lt_cStar {ρ : ℝ} (hρ : ρ ∈ Icc (3 / 4 : ℝ) 1) {x y : Fin 4 → ℝ} (hxy : AnglesIcc x y)
    (hx3 : x 3 = 0) (hS : totalAngle x y = 3 * π) : eRho ρ x y < cStar := by
  sorry

/-- 第 506 行「对全体容许参数均有 $E_\rho<C_*$」：第四行角为 $0$ 时，低径向段（`eRho_low_lt` 与 `cStar_gt`）与高径向段合起来。 -/
theorem eRho_lt_cStar_of_row_zero {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) {x y : Fin 4 → ℝ} (hxy : AnglesIcc x y)
    (hx3 : x 3 = 0) (hS : totalAngle x y = 3 * π) : eRho ρ x y < cStar := by
  sorry

/-- 常规补全：任一角为 $0$ 时由置换与行列互换（`eRho_perm`、`eRho_swap`）归到第四行角为 $0$。 -/
theorem eRho_lt_cStar_of_zero_end {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) {x y : Fin 4 → ℝ} (hxy : AnglesIcc x y)
    (hzero : (∃ i, x i = 0) ∨ (∃ j, y j = 0)) (hS : totalAngle x y = 3 * π) : eRho ρ x y < cStar := by
  sorry

/-- 第 506 行与第 575 行所用的联合连续性：$(\rho,x,y)\mapsto E_\rho(x,y)$ 在 $[0,1]\times\mathbb R^4\times\mathbb R^4$ 上连续
（第 575 行「因 $\Lambda_\rho$ 的级数一致受控于 $1/(2n^2)$」）。 -/
theorem continuousOn_eRho :
    ContinuousOn (fun p : ℝ × (Fin 4 → ℝ) × (Fin 4 → ℝ) => eRho p.1 p.2.1 p.2.2) (Icc 0 1 ×ˢ univ) := by
  sorry

/-- 第 506 行「紧集」：$\rho\in[0,1]$、八角在 $[0,\pi]$ 内、总角 $3\pi$、至少一角为 $0$ 的参数集是紧集。 -/
theorem isCompact_zero_end_set :
    IsCompact {p : ℝ × (Fin 4 → ℝ) × (Fin 4 → ℝ) | p.1 ∈ Icc 0 1 ∧ AnglesIcc p.2.1 p.2.2 ∧
      totalAngle p.2.1 p.2.2 = 3 * π ∧ ((∃ i, p.2.1 i = 0) ∨ (∃ j, p.2.2 j = 0))} := by
  sorry

/-- **引理 6.1**（第 462 行）：在 $S=3\pi$ 且至少一角为 $0$ 的全体配置与 $0\le\rho\le1$ 上，$\sup E_\rho<C_*$。
写成「存在小于 $C_*$ 的一致上界」。 -/
theorem lemma_6_1 :
    ∃ c < cStar, ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ x y : Fin 4 → ℝ, AnglesIcc x y → totalAngle x y = 3 * π →
      ((∃ i, x i = 0) ∨ (∃ j, y j = 0)) → eRho ρ x y ≤ c := by
  sorry

end LinearVolumeBound
