module

public import LinearVolumeBound.Section5Interior

/-!
# 第 5 节：命题 5.1(2)，窄条、新边与驻点（原稿第 394 至 411 行）
-/

@[expose] public section

namespace LinearVolumeBound

open Real Set Polynomial

/-! ### 命题 5.1(2) 的证明（第 394 至 411 行） -/

/-- 第 394 行：「在窄条 $s\le\tau$ 或 $t\le\tau$ 上，原边界由 $J$ 控制（且在 $s=\pi$ 或 $t=\pi$ 而另一角在 $[0,\tau]$ 时
可直接利用 $\Lambda\ge0$）」。窄条并集在正方形边界上的四段都小于 $18/5$。 -/
theorem strip_boundary_lt :
    (∀ t ∈ Icc 0 π, GFn 0 t < 18 / 5) ∧ (∀ s ∈ Icc 0 π, GFn s 0 < 18 / 5) ∧
      (∀ t ∈ Icc 0 tauConst, GFn π t < 18 / 5) ∧ (∀ s ∈ Icc 0 tauConst, GFn s π < 18 / 5) := by
  sorry

/-- 第 394 行：「前文内部驻点中仅较小正根的非补角点落入窄条且显然满足上界」。 -/
theorem stationary_in_strip {s t : ℝ} (h : IsInteriorStationaryG s t) (hmin : min s t ≤ tauConst) :
    ∃ Z ∈ Ioo (38637 / 100000 : ℝ) (38639 / 100000), quarticZ Z = 0 ∧ s = s0Of Z ∧ t = t0Of Z := by
  sorry

/-- 命题 5.1(2) 证明的存在部分：截口 $\{\min(s,t)\le\tau\}\cap[0,\pi]^2$ 是紧集，$G$ 在其上取到最大值（常规补全，与 `exists_isMaxOn_GFn` 同理）。 -/
theorem exists_isMaxOn_GFn_strip :
    ∃ s ∈ Icc 0 π, ∃ t ∈ Icc 0 π, min s t ≤ tauConst ∧
      ∀ s' ∈ Icc 0 π, ∀ t' ∈ Icc 0 π, min s' t' ≤ tauConst → GFn s' t' ≤ GFn s t := by
  sorry

/-- 命题 5.1(2) 证明的骨架：该截口上的最大点在正方形外边界、新边 $s=\tau$ 或 $t=\tau$ 上，或是内部驻点（直线 $s+t=\pi$ 由第 362 行排除）。 -/
theorem isMaxOn_GFn_strip_cases {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π)
    (hmin : min s t ≤ tauConst)
    (hmax : ∀ s' ∈ Icc 0 π, ∀ t' ∈ Icc 0 π, min s' t' ≤ tauConst → GFn s' t' ≤ GFn s t) :
    s = 0 ∨ s = π ∨ t = 0 ∨ t = π ∨ s = tauConst ∨ t = tauConst ∨ IsInteriorStationaryG s t := by
  sorry

/-- 第 396 至 398 行的分式 $\lvert c+dy\rvert^m/(1+y^2)^{(m-1)/2}$，$c=\cos\tau$、$d=\sin\tau$；
$(1+y^2)^{(m-1)/2}$ 写成 $\sqrt{1+y^2}^{\,m-1}$。 -/
noncomputable def edgeRatio (m : ℕ) (y : ℝ) : ℝ :=
  |Real.cos tauConst + Real.sin tauConst * y| ^ m / Real.sqrt (1 + y ^ 2) ^ (m - 1)

/-- 锚点：$\mathrm{edgeRatio}_2(0)=\cos^2\tau=(2+\sqrt3)/4\approx0.9330$。 -/
theorem edgeRatio_two_zero : 93 / 100 < edgeRatio 2 0 ∧ edgeRatio 2 0 < 94 / 100 := by
  sorry

/-- 锚点：$\mathrm{edgeRatio}_2(1)=(c+d)^2/\sqrt2=\frac32/\sqrt2\approx1.06066$（钉住 $\sqrt{1+y^2}$ 因子）。 -/
theorem edgeRatio_two_one : 106 / 100 < edgeRatio 2 1 ∧ edgeRatio 2 1 < 1061 / 1000 := by
  sorry

/-- 第 396 至 400 行，$t=\tau$ 的新边：「沿 $v$ 的导数符号与 $A\frac{\lvert c+dy\rvert^m}{(1+y^2)^{(m-1)/2}}-1$ 相同」，
$(m,A)=(2,2a)$、$y=\cot v$。写成导数等于 $3\log(2a\cdot\mathrm{edgeRatio}_2(\cot v))$。 -/
theorem hasDerivAt_GFn_edge_t {v : ℝ} (hv : v ∈ Ioo 0 π) (hvt : v + tauConst ≠ π) :
    HasDerivAt (fun v' => GFn v' tauConst)
      (3 * Real.log (2 * aConst * edgeRatio 2 (Real.cot v))) v := by
  sorry

/-- 同上，$s=\tau$ 的新边：$(m,A)=(3,4a^2)$，导数等于 $2\log(4a^2\cdot\mathrm{edgeRatio}_3(\cot v))$。 -/
theorem hasDerivAt_GFn_edge_s {v : ℝ} (hv : v ∈ Ioo 0 π) (hvt : tauConst + v ≠ π) :
    HasDerivAt (fun v' => GFn tauConst v')
      (2 * Real.log (4 * aConst ^ 2 * edgeRatio 3 (Real.cot v))) v := by
  sorry

/-- 第 402 行：「除去零点 $y=-X$，该分式的对数导数为 $[y^2-(m-1)Xy+m]/[(X+y)(1+y^2)]$」，$X=\cot\tau$。 -/
theorem hasDerivAt_log_edgeRatio {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : y ≠ -Real.cot tauConst) :
    HasDerivAt (fun y' => Real.log (edgeRatio m y'))
      ((y ^ 2 - ((m : ℝ) - 1) * Real.cot tauConst * y + m) /
        ((Real.cot tauConst + y) * (1 + y ^ 2))) y := by
  sorry

/-- 第 402 行：「故分式在 $y<-X$ 上递减、在 $-X<y<0$ 上递增」。 -/
theorem edgeRatio_mono {m : ℕ} (hm : 1 ≤ m) :
    StrictAntiOn (edgeRatio m) (Iio (-Real.cot tauConst)) ∧
      StrictMonoOn (edgeRatio m) (Ioo (-Real.cot tauConst) 0) := by
  sorry

/-- 第 402 行的数值：$c>24/25$、$d>1/4$、$a>1$。 -/
theorem cos_sin_tau_a_bounds : 24 / 25 < Real.cos tauConst ∧ 1 / 4 < Real.sin tauConst ∧ 1 < aConst := by
  sorry

/-- 第 402 行：「分子二次式的较大根（$m=2,3$ 时分别落在 $[3,13/4]$ 与 $[7,29/4]$）」。二次式
$y^2-(m-1)Xy+m$ 的较大根是 $\bigl((m-1)X+\sqrt{(m-1)^2X^2-4m}\bigr)/2$。 -/
theorem edge_quadratic_larger_root :
    (Real.cot tauConst + Real.sqrt (Real.cot tauConst ^ 2 - 8)) / 2 ∈ Icc (3 : ℝ) (13 / 4) ∧
      (2 * Real.cot tauConst + Real.sqrt ((2 * Real.cot tauConst) ^ 2 - 12)) / 2 ∈ Icc (7 : ℝ) (29 / 4) := by
  sorry

/-- 第 402 行：「在 $y\ge0$ 上，分式乘以 $A$ 恒大于 $1$」。 -/
theorem one_lt_edgeRatio_of_nonneg {y : ℝ} (hy : 0 ≤ y) :
    1 < 2 * aConst * edgeRatio 2 y ∧ 1 < 4 * aConst ^ 2 * edgeRatio 3 y := by
  sorry

/-- 第 404 行：「每条新边至多有一个内部极大点且落于 $-X<y<0$」，$t=\tau$ 的新边。 -/
theorem edge_t_localMax {v w : ℝ} (hv : v ∈ Ioo 0 π) (hw : w ∈ Ioo 0 π)
    (hmv : IsLocalMax (fun v' => GFn v' tauConst) v) (hmw : IsLocalMax (fun v' => GFn v' tauConst) w) :
    -Real.cot tauConst < Real.cot v ∧ Real.cot v < 0 ∧ v = w := by
  sorry

/-- 同上，$s=\tau$ 的新边。 -/
theorem edge_s_localMax {v w : ℝ} (hv : v ∈ Ioo 0 π) (hw : w ∈ Ioo 0 π)
    (hmv : IsLocalMax (fun v' => GFn tauConst v') v) (hmw : IsLocalMax (fun v' => GFn tauConst v') w) :
    -Real.cot tauConst < Real.cot v ∧ Real.cot v < 0 ∧ v = w := by
  sorry

/-- 第 404 至 409 行表第一行：「代入驻点方程定位」，$t=\tau$ 时内部极大点 $v\in(2.289,2.290)$（真值约 $2.289258$）。 -/
theorem edge_t_stationary_mem {v : ℝ} (hv : v ∈ Ioo 0 π) (hX : -Real.cot tauConst < Real.cot v)
    (h0 : Real.cot v < 0) (heq : 2 * aConst * edgeRatio 2 (Real.cot v) = 1) :
    v ∈ Ioo (2289 / 1000 : ℝ) (2290 / 1000) := by
  sorry

/-- 表第一行的值：「内部极大值上界 $23/10+1/100$」（真值约 $2.29623$）。 -/
theorem edge_t_stationary_le {v : ℝ} (hv : v ∈ Ioo (2289 / 1000 : ℝ) (2290 / 1000))
    (heq : 2 * aConst * edgeRatio 2 (Real.cot v) = 1) :
    GFn v tauConst ≤ 23 / 10 + 1 / 100 := by
  sorry

/-- 表第二行：$s=\tau$ 时内部极大点 $v\in(2.365,2.367)$（真值约 $2.365952$）。 -/
theorem edge_s_stationary_mem {v : ℝ} (hv : v ∈ Ioo 0 π) (hX : -Real.cot tauConst < Real.cot v)
    (h0 : Real.cot v < 0) (heq : 4 * aConst ^ 2 * edgeRatio 3 (Real.cot v) = 1) :
    v ∈ Ioo (2365 / 1000 : ℝ) (2367 / 1000) := by
  sorry

/-- 表第二行的值：「内部极大值上界 $18/5$」（真值约 $3.57820$）。这里写严格不等号：第 411 行的结论 $G<18/5$ 需要它。 -/
theorem edge_s_stationary_lt {v : ℝ} (hv : v ∈ Ioo (2365 / 1000 : ℝ) (2367 / 1000))
    (heq : 4 * aConst ^ 2 * edgeRatio 3 (Real.cot v) = 1) :
    GFn tauConst v < 18 / 5 := by
  sorry

/-- 见证：两条新边的驻点方程在表中区间内有解（`edge_t_stationary_le` 等的前提可满足）。 -/
theorem edge_stationary_witness :
    (∃ v ∈ Ioo (2289 / 1000 : ℝ) (2290 / 1000), 2 * aConst * edgeRatio 2 (Real.cot v) = 1) ∧
      (∃ v ∈ Ioo (2365 / 1000 : ℝ) (2367 / 1000), 4 * aConst ^ 2 * edgeRatio 3 (Real.cot v) = 1) := by
  sorry

end LinearVolumeBound
