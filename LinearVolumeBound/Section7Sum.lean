module

public import LinearVolumeBound.Section3Strong
public import LinearVolumeBound.Section6Lemma

/-!
# 第 7 节末：完成命题 3.1 向 $C_*$ 的加强（原稿第 573 至 581 行）

把第 4 至 7 节的结论汇总成第 3 节加强分支的三类实函数上界（`ThreeRealBounds ε cStar`，第 259 至 262 行），
再由 `sixjAbs_le_of_three_bounds` 得到加强后的命题 3.1：$|\{6j\}_q|\le C_ar^{b_a}e^{C_*/h}$。

陈述按原稿顺序：

1. 第 575 行：紧参数空间；$E_\rho$ 连续（`continuousOn_eRho`）；精确 $0$-端角（`lemma_6_1`）与精确 $\pi$-端角的界；
   由紧性与连续性得到与 $r$ 无关的 $\epsilon$。
2. 第 577 行：$Z_*$、$s_*$、$t_*$、$C_*=G(s_*,t_*)$ 与 $4.13<C_*<4.130682$；三类估计逐一对上 $C_*$。
3. 第 579 至 581 行：加强后的命题 3.1。

第 583 行（代入命题 2.1）要用纽结数据，放在 `MainTheorem.lean`。

## 三类估计与原稿出处

`ThreeRealBounds ε cc` 的三个分量（`Section3Strong.lean`）：

1. $S\ne3\pi$ 时 $\Phi\le c$：命题 4.1 前半（$S/\pi\in\{0,1,2,5,6,7,8\}$，或 $S=4\pi$ 且八角都不超过 $5\pi/6$）给出
   $<41/10$；$S=4\pi$ 含大角分支由命题 5.1(3) 的证明加强到 $\le C_*$（第 577 行「中央区间由 $G\le C_*$ 控制，外侧三界
   均小于 $4.13$」），再照第 439 行逐列平均。
2. $S=3\pi$ 时 $E_{e^{-6}}\le c$：命题 4.1 后半给出 $<41/10$。
3. $S=3\pi$、某角距 $0$ 或 $\pi$ 不超过 $2\epsilon$、$0\le\rho\le1$ 时 $E_\rho\le c$：第 575 行的 $\epsilon$。

## Lean 的约定值

- `tsum` 对不可和级数取 $0$：`eRho` 里的 $\Lambda_\rho$ 只在 $\rho\in[0,1]$ 上使用，级数由 $\sum1/(2n^2)$ 控制。
- `NearEdge (2 * ε)` 在 $\epsilon$ 很大时对一切配置成立；第 575 行的陈述是「存在 $\epsilon>0$」，取小的 $\epsilon$ 时
  条件不是空的（见证 `nearEdge_threePi_witness`）。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Set

/-! ### 第 575 行：端角邻域的 $\epsilon$

原文：「八个角与 $\rho\in[0,1]$ 在约束 $S=3\pi$ 下构成紧参数空间，因 $\Lambda_\rho$ 的级数一致受控于 $1/(2n^2)$，
$E_\rho$ 在其上连续。第 6 节已证精确的 $0$-端角配置满足 $\sup E_\rho<C_*$，精确的 $\pi$-端角配置满足
$E_\rho<41/10<C_*$。由紧性与连续性，存在与 $r$ 无关的 $\epsilon>0$，使得任一角距 $0$ 或 $\pi$ 不超过 $2\epsilon$ 的全部
$S=3\pi$ 配置均满足 $E_\rho<C_*$。在第 3 节先固定此 $\epsilon$ 再令 $r\to\infty$，不改变 $O_a(h\log r)$ 的误差阶。」

「$E_\rho$ 在其上连续」是 `continuousOn_eRho`（`Section6Lemma.lean`），「精确的 $0$-端角配置满足 $\sup E_\rho<C_*$」是
`lemma_6_1`。「先固定此 $\epsilon$ 再令 $r\to\infty$」体现在 `sixjAbs_le_of_three_bounds` 的量词次序：$\epsilon$ 在
$C_a$、$b_a$ 之前给定，$r$ 在其后。 -/

/-- 第 575 行「八个角与 $\rho\in[0,1]$ 在约束 $S=3\pi$ 下构成紧参数空间」。角取闭区间 $[0,\pi]$（`AnglesIcc`），
与第 6 节的端角配置同一范围。 -/
theorem isCompact_threePi_params :
    IsCompact {p : ℝ × (Fin 4 → ℝ) × (Fin 4 → ℝ) |
      p.1 ∈ Icc 0 1 ∧ AnglesIcc p.2.1 p.2.2 ∧ totalAngle p.2.1 p.2.2 = 3 * π} := by
  sorry

/-- 第 575 行「$41/10<C_*$」。 -/
theorem forty_one_tenths_lt_cStar : (41 / 10 : ℝ) < cStar := by
  sorry

/-- 第 575 行「精确的 $\pi$-端角配置满足 $E_\rho<41/10<C_*$」。 -/
theorem eRho_lt_cStar_of_pi_end {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) {x y : Fin 4 → ℝ} (hxy : AnglesIcc x y)
    (hpi : (∃ i, x i = π) ∨ (∃ j, y j = π)) (hS : totalAngle x y = 3 * π) : eRho ρ x y < cStar := by
  sorry

/-- 第 575 行「由紧性与连续性，存在与 $r$ 无关的 $\epsilon>0$，使得任一角距 $0$ 或 $\pi$ 不超过 $2\epsilon$ 的全部
$S=3\pi$ 配置均满足 $E_\rho<C_*$」。陈述里没有 $r$，$\epsilon$ 自然与 $r$ 无关。 -/
theorem exists_eps_nearEdge_lt_cStar :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ x y : Fin 4 → ℝ, AnglesIcc x y → totalAngle x y = 3 * π →
      NearEdge (2 * ε) x y → eRho ρ x y < cStar := by
  sorry

/-- 见证：对任意 $\epsilon\ge0$，$x\equiv3\pi/4$、$y\equiv0$ 是 $S=3\pi$、某角距 $0$ 不超过 $2\epsilon$ 的约化配置，
`exists_eps_nearEdge_lt_cStar` 与 `eRho_le_cStar_of_nearEdge` 的前提可满足。 -/
theorem nearEdge_threePi_witness (ε : ℝ) (hε : 0 ≤ ε) :
    Reduced (fun _ => 3 * π / 4) (fun _ => 0) ∧ AnglesIcc (fun _ => 3 * π / 4) (fun _ => 0) ∧
      totalAngle (fun _ => 3 * π / 4) (fun _ => 0) = 3 * π ∧
      NearEdge (2 * ε) (fun _ => 3 * π / 4) (fun _ => 0) := by
  sorry

/-! ### 第 577 行：$C_*$ 与三类估计的汇总

原文：「记 $Z_*$ 为四次方程 $(1+e^{-2u})Z^4-2Z^3-Z^2-2Z+1=0$（$u=97/500$）的较大正根，
$s_*=\arccos((Z_*^2+1-Z_*)/(2Z_*))$，$t_*=\arccos((Z_*+1-Z_*^2)/(2\sqrt{Z_*}))$，则第 5 节已证 $C_*=G(s_*,t_*)$ 且
$4.13<C_*<4.130682$。逐一汇总第 3 节的三类估计：命题 4.1 给出 $<4.10$；$S=4\pi$ 含大角分支中，中央区间由
$G\le C_*$ 控制，外侧三界均小于 $4.13$；$S=3\pi$ 的端角邻域与高、低径向分支均严格低于 $C_*$。」 -/

/-- 第 577 行「记 $Z_*$ 为……较大正根，$s_*=\ldots$，$t_*=\ldots$，则第 5 节已证 $C_*=G(s_*,t_*)$ 且
$4.13<C_*<4.130682$」。$Z_*$、$s_*$、$t_*$ 的定义见 `zStar`、`sStar`、`tStar`（`Section5Boundary.lean`）；
四次式里的 $1+e^{-2u}$ 在 `quarticZ` 中写作 $1+a^{-2}$，$a=e^u$。 -/
theorem cStar_recap :
    quarticZ zStar = 0 ∧ 0 < zStar ∧
      sStar = Real.arccos ((zStar ^ 2 + 1 - zStar) / (2 * zStar)) ∧
      tStar = Real.arccos ((zStar + 1 - zStar ^ 2) / (2 * Real.sqrt zStar)) ∧
      cStar = GFn sStar tStar ∧ 413 / 100 < cStar ∧ cStar < 4130682 / 1000000 := by
  sorry

/-- $C_*\ge0$（由 $C_*>4.13$），`sixjAbs_le_of_three_bounds` 的前提 `0 ≤ cc`。 -/
theorem cStar_nonneg : 0 ≤ cStar := by
  sorry

/-- 第 577 行「命题 4.1 给出 $<4.10$」，第一类的前半：命题 4.1 的条件下 $\Phi<C_*$。 -/
theorem octaPhi_lt_cStar_of_prop41 {x y : Fin 4 → ℝ} (hxy : Reduced x y) {n : ℕ}
    (hS : totalAngle x y = n * π)
    (hcase : n ∈ ({0, 1, 2, 5, 6, 7, 8} : Finset ℕ) ∨
      (n = 4 ∧ (∀ i, x i ≤ 5 * π / 6) ∧ (∀ j, y j ≤ 5 * π / 6))) :
    octaPhi x y < cStar := by
  sorry

/-- 第 577 行「命题 4.1 给出 $<4.10$」，第二类：水平边上 $E_{e^{-6}}<C_*$（对任意实角）。 -/
theorem eRho_exp_neg_six_lt_cStar (x y : Fin 4 → ℝ) : eRho (Real.exp (-6)) x y < cStar := by
  sorry

/-- 第 577 行「外侧三界均小于 $4.13$」：命题 5.1(3) 证明里的三个数值界（第 432、437 行）
$4(1.64)-4\pi u$、$3(1.72)+1.19-4\pi u$、$3(1.91)+0.62-4\pi u$ 都小于 $4.13$。 -/
theorem outer_three_lt_413 :
    4 * (164 / 100 : ℝ) - 4 * π * uConst < 413 / 100 ∧
      3 * (172 / 100 : ℝ) + 119 / 100 - 4 * π * uConst < 413 / 100 ∧
      3 * (191 / 100 : ℝ) + 62 / 100 - 4 * π * uConst < 413 / 100 := by
  sorry

/-- 第 577 行「$S=4\pi$ 含大角分支中，中央区间由 $G\le C_*$ 控制，外侧三界均小于 $4.13$」：命题 5.1(3) 的左端不超过
$C_*$。中央区间 $\pi/3\le t\le5\pi/6$ 用第 435 行的 $3b(s,t)+b(\pi,t)-4\pi u=G(s,t)\le C_*$；其余情形用
`outer_three_lt_413` 与 $4.13<C_*$。 -/
theorem prop51_three_le_cStar {s t z : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π) (hz : z ∈ Icc zConst π) :
    3 * bFn s t + bFn z t - 4 * π * uConst ≤ cStar := by
  sorry

/-- 第 577 行接第 439 行：归约配置总角为 $4\pi$、有一角不小于 $z_0$ 时 $\Phi\le C_*$（逐列应用
`prop51_three_le_cStar` 并对四列取平均）。前提可满足见 `octaPhi_lt_gStar_of_large_witness`。 -/
theorem octaPhi_le_cStar_of_large {x y : Fin 4 → ℝ} (hxy : Reduced x y) (hS : totalAngle x y = 4 * π)
    (hlarge : (∃ i, zConst ≤ x i) ∨ (∃ j, zConst ≤ y j)) :
    octaPhi x y ≤ cStar := by
  sorry

/-- 第 577 行汇总的第一类（第 260 行「$S\ne3\pi$ 时的 $\Phi=E_1$」）：归约配置总角为 $N\pi$、$N\ne3$ 时 $\Phi\le C_*$。
前提可满足见 `prop41_witness_zero`（$N=0$）。 -/
theorem octaPhi_le_cStar_of_ne_three {x y : Fin 4 → ℝ} (hxy : Reduced x y) {N : ℕ}
    (hS : totalAngle x y = N * π) (hN : N ≠ 3) :
    octaPhi x y ≤ cStar := by
  sorry

/-- 第 577 行汇总的第三类（第 262 行）：「$S=3\pi$ 的端角邻域……严格低于 $C_*$」。取第 575 行的 $\epsilon$，约化配置
$S=3\pi$、某角距 $0$ 或 $\pi$ 不超过 $2\epsilon$ 时，$0\le\rho\le1$ 上 $E_\rho<C_*$。 -/
theorem eRho_lt_cStar_of_nearEdge :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y : Fin 4 → ℝ, Reduced x y → totalAngle x y = 3 * π → NearEdge (2 * ε) x y →
      ∀ ρ ∈ Icc (0 : ℝ) 1, eRho ρ x y < cStar := by
  sorry

/-- 第 577 行「逐一汇总第 3 节的三类估计」：存在 $\epsilon>0$，使三类实函数上界（第 259 至 262 行）都以 $C_*$ 为上界。 -/
theorem threeRealBounds_cStar : ∃ ε : ℝ, 0 < ε ∧ ThreeRealBounds ε cStar := by
  sorry

/-! ### 第 579 至 581 行：加强后的命题 3.1

原文：「因此命题 3.1 可加强为 $|\{6j\}_q|\le C_ar^{b_a}e^{C_*/h}$。」 -/

/-- 第 579 至 581 行：加强后的命题 3.1。对每个 $a\ge1$，存在 $C_a$、$b_a$，对一切与 $a$ 互素的奇数 $r\ge3$ 与容许着色，
$|\{6j\}|\le C_ar^{b_a}e^{C_*/h}$，$h=2\pi a/r$。形状与 `sixjAbs_le`（第 4' 节，常数 $c_{\mathrm{abs}}$）相同。 -/
theorem sixjAbs_le_cStar (a : ℕ) (ha : 1 ≤ a) :
    ∃ Ca ba : ℝ, ∀ r : ℕ, Odd r → 3 ≤ r → Nat.Coprime a r → ∀ c : Fin 6 → ℕ, Admissible r c →
      sixjAbs a r c ≤ Ca * (r : ℝ) ^ ba * Real.exp (cStar / stepH a r) := by
  sorry

end LinearVolumeBound
