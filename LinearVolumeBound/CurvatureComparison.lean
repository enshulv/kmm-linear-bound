module

public import LinearVolumeBound.Pairing
public import Mathlib.Topology.Order.Compact

/-!
# 曲率比较：固定总和时 $\sum_{i=1}^4 g(w_i)$ 的最大值（原稿第 296 至 312 行）

原文（第 296 行）：「先考虑 $S\in\{0,\pi,2\pi\}$ 且匹配中四个角和均不超过 $\pi$ 的情形。考察固定总和的紧切片上
$\sum_{i=1}^4 g(w_i)$ 的最大点，落于开区间 $(0,\pi)$ 内的所有坐标（内点坐标）必具相同的一阶导数。设
$0<s<t<\pi$ 且 $g'(s)=g'(t)$，令 $u_1=\sin(s/2)$、$v_1=\sin(t/2)$，则 $u_1(1-u_1^2)=v_1(1-v_1^2)$，约去
$v_1-u_1>0$ 得 $u_1^2+u_1v_1+v_1^2=1$。此时 $g''(s)>0$、$g''(t)<0$，且
$$\frac{g''(s)}{-g''(t)}=\sqrt{\frac{v_1}{u_1}}\frac{v_1+2u_1}{u_1+2v_1}>1$$
（令 $b=v_1/u_1>1$ 平方即化为 $(b-1)(b^2-b+1)>0$）。沿保和方向同时微调 $s,t$，二阶变分为
$g''(s)+g''(t)>0$，与局部极大性矛盾。因此所有内点坐标必彼此相等。」

第 304 至 312 行：「若恰有 $m$ 个内点坐标，因总角为 $\pi$ 的整数倍，只可能 $2\le m\le 4$，其公共值为
$l\pi/m$（$1\le l<m$ 且 $l\le 2$）。全部候选值 $mg(l\pi/m)$ 列于下表（无内点时和为 $0$）……由全局界
$|\Lambda|\le A$ 与前述有理界，表中每项均严格小于 $41/10$。」

第 4' 节（第 344 行）对总和 $3\pi$ 也「套用第 4 节的曲率比较」，所以本文件的一般结论不限 $l\le 2$，
只要求 $l\le n$（总和 $n\pi$），$l\le 2$ 的表留给命题 4.1。

**检验发现（待登记）**：括号里的因式分解有笔误。平方后 $b(b+2)^2-(1+2b)^2=b^3-1=(b-1)(b^2+b+1)$，
不是 $(b-1)(b^2-b+1)$（取 $b=2$：前者 $7$，后者 $3$）。两个因式在 $b>1$ 时都为正，结论不受影响。
本文件照正确的因式陈述（`ratio_sq_sub_one_eq`）。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Finset

/-! ### 记号 -/

/-- $g''(w) = \frac12\cot\frac w2 - \tan\frac w2$（原稿第 287 行；`hasDerivAt_gDeriv` 已证它是 `gDeriv` 的导数）。
只在 $0 < w < \pi$ 内使用。 -/
noncomputable def gDeriv2 (w : ℝ) : ℝ :=
  1 / 2 * Real.cot (w / 2) - Real.tan (w / 2)

/-- 「固定总和的紧切片」：$[0,\pi]^4$ 中坐标和为 $S$ 的点（原稿第 296 行）。 -/
def gSlice (S : ℝ) : Set (Fin 4 → ℝ) :=
  {w | (∀ i, w i ∈ Set.Icc 0 π) ∧ ∑ i, w i = S}

/-- 目标函数 $\sum_{i=1}^4 g(w_i)$。 -/
noncomputable def gSum (w : Fin 4 → ℝ) : ℝ :=
  ∑ i, gFun (w i)

/-- 候选指标：`m = 0`（无内点，和为 0），或 $2\le m\le 4$、$1\le l<m$、$l\le n$（总和 $n\pi$）。 -/
def IsCandidate (n m l : ℕ) : Prop :=
  m = 0 ∨ (2 ≤ m ∧ m ≤ 4 ∧ 1 ≤ l ∧ l < m ∧ l ≤ n)

/-! ### 第 296 行：一阶导数相等推出 $u_1^2+u_1v_1+v_1^2=1$ -/

/-- 「则 $u_1(1-u_1^2)=v_1(1-v_1^2)$」：$g'(w)=\log(8\sin\frac w2\cos^2\frac w2) = \log(8u(1-u^2))$，$u=\sin\frac w2$，
对数在正数上单射。 -/
theorem sin_half_cubic_eq_of_gDeriv_eq {s t : ℝ} (hs0 : 0 < s) (hst : s < t) (ht1 : t < π)
    (h : gDeriv s = gDeriv t) :
    Real.sin (s / 2) * (1 - Real.sin (s / 2) ^ 2) = Real.sin (t / 2) * (1 - Real.sin (t / 2) ^ 2) := by
  sorry

/-- 「约去 $v_1-u_1>0$ 得 $u_1^2+u_1v_1+v_1^2=1$」。 -/
theorem sq_add_mul_add_sq_eq_one {u v : ℝ} (huv : u < v) (h : u * (1 - u ^ 2) = v * (1 - v ^ 2)) :
    u ^ 2 + u * v + v ^ 2 = 1 := by
  sorry

/-- `sin (w/2)` 在 $(0,\pi)$ 上严格增，所以 $0<s<t<\pi$ 时 $0<u_1<v_1<1$（原稿默认，用来「约去 $v_1-u_1>0$」）。 -/
theorem sin_half_lt_sin_half {s t : ℝ} (hs0 : 0 < s) (hst : s < t) (ht1 : t < π) :
    0 < Real.sin (s / 2) ∧ Real.sin (s / 2) < Real.sin (t / 2) ∧ Real.sin (t / 2) < 1 := by
  sorry

/-! ### 第 296 至 302 行：二阶导数的比较 -/

/-- 用 $u=\sin\frac w2$ 表示 $g''$：$g''(w) = \dfrac{1-3u^2}{2u\sqrt{1-u^2}}$（$0<w<\pi$）。
原稿没写这一步，下面几条（「此时 $g''(s)>0$、$g''(t)<0$」与比值公式）都从它代入得到。 -/
theorem gDeriv2_eq_sin_half {w : ℝ} (h0 : 0 < w) (h1 : w < π) :
    gDeriv2 w = (1 - 3 * Real.sin (w / 2) ^ 2) /
      (2 * Real.sin (w / 2) * Real.sqrt (1 - Real.sin (w / 2) ^ 2)) := by
  sorry

/-- 「此时 $g''(s)>0$、$g''(t)<0$」：在 $u^2+uv+v^2=1$、$0<u<v$ 下，$1-3u^2=(v-u)(v+2u)>0$，
$1-3v^2=(u-v)(u+2v)<0$。 -/
theorem gDeriv2_signs {s t : ℝ} (hs0 : 0 < s) (hst : s < t) (ht1 : t < π) (h : gDeriv s = gDeriv t) :
    0 < gDeriv2 s ∧ gDeriv2 t < 0 := by
  sorry

/-- 比值公式：$\dfrac{g''(s)}{-g''(t)}=\sqrt{\dfrac{v_1}{u_1}}\dfrac{v_1+2u_1}{u_1+2v_1}$（原稿第 299 行）。 -/
theorem gDeriv2_ratio_eq {s t : ℝ} (hs0 : 0 < s) (hst : s < t) (ht1 : t < π) (h : gDeriv s = gDeriv t) :
    gDeriv2 s / (-gDeriv2 t) =
      Real.sqrt (Real.sin (t / 2) / Real.sin (s / 2)) *
        ((Real.sin (t / 2) + 2 * Real.sin (s / 2)) / (Real.sin (s / 2) + 2 * Real.sin (t / 2))) := by
  sorry

/-- 「令 $b=v_1/u_1>1$ 平方」：比值平方减 1 的分子。原稿写成 $(b-1)(b^2-b+1)$，是笔误，正确的是
$(b-1)(b^2+b+1)$，见文件头〈检验发现〉。 -/
theorem ratio_sq_sub_one_eq (b : ℝ) :
    b * (b + 2) ^ 2 - (1 + 2 * b) ^ 2 = (b - 1) * (b ^ 2 + b + 1) := by
  sorry

/-- 「$>1$」：$b>1$ 时 $\sqrt b\,\dfrac{b+2}{1+2b}>1$（由上一条，平方后分子为正）。 -/
theorem one_lt_ratio {b : ℝ} (hb : 1 < b) : 1 < Real.sqrt b * ((b + 2) / (1 + 2 * b)) := by
  sorry

/-- 「二阶变分为 $g''(s)+g''(t)>0$」：由比值 $>1$ 与 $-g''(t)>0$。 -/
theorem gDeriv2_add_pos {s t : ℝ} (hs0 : 0 < s) (hst : s < t) (ht1 : t < π) (h : gDeriv s = gDeriv t) :
    0 < gDeriv2 s + gDeriv2 t := by
  sorry

/-- 「沿保和方向同时微调 $s,t$……与局部极大性矛盾」：$\varphi(\varepsilon)=g(s+\varepsilon)+g(t-\varepsilon)$
在 $0$ 处一阶导数 $g'(s)-g'(t)=0$、二阶导数 $g''(s)+g''(t)>0$，所以 $0$ 不是 $\varphi$ 的局部极大点。 -/
theorem not_isLocalMax_pair {s t : ℝ} (hs0 : 0 < s) (hst : s < t) (ht1 : t < π) (h : gDeriv s = gDeriv t) :
    ¬ IsLocalMax (fun ε => gFun (s + ε) + gFun (t - ε)) 0 := by
  sorry

/-! ### 第 296 行：紧切片上的最大点及其一阶条件 -/

/-- 「紧切片」：`gSlice S` 是紧集。 -/
theorem isCompact_gSlice (S : ℝ) : IsCompact (gSlice S) := by
  sorry

/-- 「紧切片上……的最大点」：$0\le S\le 4\pi$ 时切片非空，连续函数 `gSum` 在其上取到最大值。 -/
theorem exists_isMaxOn_gSlice {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 4 * π) :
    ∃ w ∈ gSlice S, IsMaxOn gSum (gSlice S) w := by
  sorry

/-- 「落于开区间 $(0,\pi)$ 内的所有坐标（内点坐标）必具相同的一阶导数」。 -/
theorem gDeriv_eq_of_isMaxOn {S : ℝ} {w : Fin 4 → ℝ} (hw : w ∈ gSlice S)
    (hmax : IsMaxOn gSum (gSlice S) w) {i j : Fin 4}
    (hi : w i ∈ Set.Ioo 0 π) (hj : w j ∈ Set.Ioo 0 π) :
    gDeriv (w i) = gDeriv (w j) := by
  sorry

/-- 「因此所有内点坐标必彼此相等」。 -/
theorem eq_of_isMaxOn {S : ℝ} {w : Fin 4 → ℝ} (hw : w ∈ gSlice S)
    (hmax : IsMaxOn gSum (gSlice S) w) {i j : Fin 4}
    (hi : w i ∈ Set.Ioo 0 π) (hj : w j ∈ Set.Ioo 0 π) :
    w i = w j := by
  sorry

/-! ### 第 304 行：候选值 -/

/-- 「若恰有 $m$ 个内点坐标……只可能 $2\le m\le 4$，其公共值为 $l\pi/m$」（无内点时和为 $0$）：
总和 $n\pi$ 的切片上，最大点处的 `gSum` 等于某个候选值 $m\,g(l\pi/m)$。非内点坐标是 $0$ 或 $\pi$，
那里 $g=0$；$m=1$ 时公共值是 $\pi$ 的整数倍，落不进 $(0,\pi)$。 -/
theorem exists_candidate_of_isMaxOn {n : ℕ} {w : Fin 4 → ℝ} (hw : w ∈ gSlice (n * π))
    (hmax : IsMaxOn gSum (gSlice (n * π)) w) :
    ∃ m l : ℕ, IsCandidate n m l ∧ gSum w = m * gFun (l * π / m) := by
  sorry

/-- 曲率比较的结论：总和为 $n\pi$ 的任一点，`gSum` 不超过某个候选值。命题 4.1（$n\le 2$）与第 4' 节
（$n\le 3$）都用这一条。 -/
theorem gSum_le_candidate {n : ℕ} {w : Fin 4 → ℝ} (hw : w ∈ gSlice (n * π)) :
    ∃ m l : ℕ, IsCandidate n m l ∧ gSum w ≤ m * gFun (l * π / m) := by
  sorry

/-! ### 第 306 至 312 行：候选值表 -/

/-- 表中 $m=2$：$2g(\pi/2)=4C$。 -/
theorem candidate_two_one : 2 * gFun (π / 2) = 4 * lobachevsky (π / 4) := by
  sorry

/-- 表中 $m=3,l=1$：$3g(\pi/3)=3B$。 -/
theorem candidate_three_one : 3 * gFun (π / 3) = 3 * lobachevsky (π / 3) := by
  sorry

/-- 表中 $m=3,l=2$：$3g(2\pi/3)=12B=8A$。 -/
theorem candidate_three_two :
    3 * gFun (2 * π / 3) = 12 * lobachevsky (π / 3) ∧
      12 * lobachevsky (π / 3) = 8 * lobachevsky (π / 6) := by
  sorry

/-- 表中 $m=4,l=1$：$4g(\pi/4)=8(\Lambda(\pi/8)-C)$。 -/
theorem candidate_four_one : 4 * gFun (π / 4) = 8 * (lobachevsky (π / 8) - lobachevsky (π / 4)) := by
  sorry

/-- 表中 $m=4,l=2$：$4g(\pi/2)=8C$。 -/
theorem candidate_four_two : 4 * gFun (π / 2) = 8 * lobachevsky (π / 4) := by
  sorry

/-- 「由全局界 $|\Lambda|\le A$ 与前述有理界，表中每项均严格小于 $41/10$」：五个候选逐项。 -/
theorem candidate_table_lt :
    4 * lobachevsky (π / 4) < 41 / 10 ∧
    3 * lobachevsky (π / 3) < 41 / 10 ∧
    8 * lobachevsky (π / 6) < 41 / 10 ∧
    8 * (lobachevsky (π / 8) - lobachevsky (π / 4)) < 41 / 10 ∧
    8 * lobachevsky (π / 4) < 41 / 10 := by
  sorry

/-- 汇总：总和 $n\pi$、$n\le 2$ 时，每个候选值严格小于 $41/10$（`m = 0` 时候选值为 $0$）。 -/
theorem candidate_lt {n m l : ℕ} (hn : n ≤ 2) (h : IsCandidate n m l) :
    (m : ℝ) * gFun (l * π / m) < 41 / 10 := by
  sorry

/-- 曲率比较给出的界：总和 $n\pi$（$n\le 2$）且四个角和都在 $[0,\pi]$ 时，$\sum g(w_i) < 41/10$
（原稿第 296 至 312 行的结论）。 -/
theorem gSum_lt_of_le_two {n : ℕ} (hn : n ≤ 2) {w : Fin 4 → ℝ} (hw : w ∈ gSlice (n * π)) :
    gSum w < 41 / 10 := by
  sorry

end LinearVolumeBound
