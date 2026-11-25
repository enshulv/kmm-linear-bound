module

public import LinearVolumeBound.CurvatureComparison

/-!
# 命题 4.1：分情况讨论与水平积分边（原稿第 270、296 至 332 行）

命题 4.1（第 270 行）：「若 $S/\pi\in\{0,1,2,5,6,7,8\}$，或 $S=4\pi$ 且八个角均不超过 $5\pi/6$，则
$\Phi<41/10$。第 3 节交替分支中高度为 $3$ 的水平积分边上亦满足 $E_{e^{-6}}<41/10$。」

八个角已模 $\pi$ 归约到 $[0,\pi)$（第 3 节第 191 行），总角 $S$ 是 $\pi$ 的整数倍。由第 280 行，只需对单个
匹配 $k$ 证明匹配和小于 $41/10$；记第 $i$ 个配对角和 $w_i = x_i + y_{i+k}$。

分情况（原稿顺序）：
1. 第 296 至 312 行：$S\le 2\pi$、四个 $w_i\le\pi$，用曲率比较（`CurvatureComparison.lean`）。
2. 第 314 行：$S\le 2\pi$、有一个 $w_i>\pi$。
3. 第 316 行：$S\ge 5\pi$。
4. 第 318 至 330 行：$S=4\pi$、八个角都不超过 $5\pi/6$。
5. 第 332 行：水平积分边 $E_{e^{-6}}$。

**注**：第 316 行提到的「唯一边界例外（$S=5\pi$ 且四个配对均取极端端点）」要求某个配对角和等于 $2\pi$，
即两个角都等于 $\pi$。角在 $[0,\pi)$ 内时 $w_i<2\pi$，这个例外不会出现；本文件照 $[0,\pi)$ 陈述。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Finset

/-! ### 记号 -/

/-- 八个角都已模 $\pi$ 归约到 $[0,\pi)$（原稿第 191 行）。 -/
def Reduced (x y : Fin 4 → ℝ) : Prop :=
  (∀ i, x i ∈ Set.Ico 0 π) ∧ (∀ j, y j ∈ Set.Ico 0 π)

/-- 总角 $S=\sum x_i+\sum y_j$。 -/
noncomputable def totalAngle (x y : Fin 4 → ℝ) : ℝ :=
  ∑ i, x i + ∑ j, y j

/-- 第 $k$ 个匹配的第 $i$ 个配对角和 $w_i = x_i + y_{i+k}$。 -/
def pairSum (x y : Fin 4 → ℝ) (k i : Fin 4) : ℝ :=
  x i + y (i + k)

/-! ### 本模块内部的辅助引理：归约、求和、$\Lambda$ 的奇性 -/

/-- 本模块内部：归约后每个配对角和非负。 -/
private theorem pairSum_nonneg {x y : Fin 4 → ℝ} (hxy : Reduced x y) (k i : Fin 4) :
    0 ≤ pairSum x y k i := by
  have h1 := (hxy.1 i).1
  have h2 := (hxy.2 (i + k)).1
  unfold pairSum
  linarith

/-- 本模块内部：归约后每个配对角和小于 $2\pi$。 -/
private theorem pairSum_lt_two_pi {x y : Fin 4 → ℝ} (hxy : Reduced x y) (k i : Fin 4) :
    pairSum x y k i < 2 * π := by
  have h1 := (hxy.1 i).2
  have h2 := (hxy.2 (i + k)).2
  unfold pairSum
  linarith

/-- 本模块内部：配对角和之和等于总角。 -/
private theorem sum_pairSum (x y : Fin 4 → ℝ) (k : Fin 4) :
    ∑ i, pairSum x y k i = totalAngle x y := by
  unfold pairSum totalAngle
  exact matching_angle_sum x y k

/-- 本模块内部：$\Lambda(\pi-z)=-\Lambda(z)$。 -/
private theorem lobachevsky_pi_sub_neg (z : ℝ) : lobachevsky (π - z) = -lobachevsky z := by
  have h := lobachevsky_add_pi (-z)
  rw [show -z + π = π - z by ring, lobachevsky_neg] at h
  exact h

/-! ### 情形 1（第 296 至 312 行）：$S\le 2\pi$、四个角和都不超过 $\pi$ -/

/-- 每个配对 $f\le g(w_i)$（第 282 行），再用曲率比较的结论 `gSum_lt_of_le_two`。 -/
theorem matchingSum_lt_of_all_le_pi {x y : Fin 4 → ℝ} (hxy : Reduced x y) {n : ℕ} (hn : n ≤ 2)
    (hS : totalAngle x y = n * π) (k : Fin 4) (hle : ∀ i, pairSum x y k i ≤ π) :
    matchingSum x y k < 41 / 10 := by
  have hw : pairSum x y k ∈ gSlice (n * π) := by
    refine ⟨fun i => ⟨pairSum_nonneg hxy k i, hle i⟩, ?_⟩
    rw [sum_pairSum, hS]
  have hg := gSum_lt_of_le_two hn hw
  unfold gSum at hg
  unfold matchingSum
  refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ?_) hg
  exact pairF_le_gFun (hxy.1 i).1 (hxy.2 (i + k)).1 (hle i)

/-! ### 情形 2（第 314 行）：$S\le 2\pi$、有一个角和大于 $\pi$ -/

/-- 「则余下三配对角和之和至多为 $\pi$」（实际严格小于 $\pi$：$S - w_i < 2\pi - \pi$）。 -/
theorem sum_erase_pairSum_lt_pi {x y : Fin 4 → ℝ} (hxy : Reduced x y) {n : ℕ} (hn : n ≤ 2)
    (hS : totalAngle x y = n * π) (k i : Fin 4) (hi : π < pairSum x y k i) :
    ∑ j ∈ univ.erase i, pairSum x y k j < π := by
  have hsum := sum_pairSum x y k
  rw [hS] at hsum
  have hsplit : pairSum x y k i + ∑ j ∈ univ.erase i, pairSum x y k j = ∑ j, pairSum x y k j :=
    Finset.add_sum_erase univ (pairSum x y k) (mem_univ i)
  have hn' : (n : ℝ) ≤ 2 := by exact_mod_cast hn
  have h2 : (n : ℝ) * π ≤ 2 * π := mul_le_mul_of_nonneg_right hn' Real.pi_pos.le
  linarith

/-- 「于是整个匹配和小于 $A+17\pi/15$」：大于 $\pi$ 的那一对 $f\le A$（第 282 行），其余三对
$f\le g(w)\le\frac{17}{15}w$（`gFun_le_mul`）。 -/
theorem matchingSum_lt_of_one_gt_pi {x y : Fin 4 → ℝ} (hxy : Reduced x y) {n : ℕ} (hn : n ≤ 2)
    (hS : totalAngle x y = n * π) (k i : Fin 4) (hi : π < pairSum x y k i) :
    matchingSum x y k < lobachevsky (π / 6) + 17 * π / 15 := by
  have hE := sum_erase_pairSum_lt_pi hxy hn hS k i hi
  have hle_j : ∀ j ∈ univ.erase i, pairF (x j) (y (j + k)) ≤ 17 / 15 * pairSum x y k j := by
    intro j hj
    have hpj : pairSum x y k j ≤ π := by
      have hsingle : pairSum x y k j ≤ ∑ l ∈ univ.erase i, pairSum x y k l :=
        Finset.single_le_sum (fun l _ => pairSum_nonneg hxy k l) hj
      linarith
    have h1 := pairF_le_gFun (hxy.1 j).1 (hxy.2 (j + k)).1 hpj
    have h2 := gFun_le_mul (pairSum_nonneg hxy k j) hpj
    exact h1.trans h2
  have hA : pairF (x i) (y (i + k)) ≤ lobachevsky (π / 6) :=
    pairF_le_lobachevsky_pi_div_six (t := pairSum x y k i - π) (hxy.1 i).1 (hxy.1 i).2.le
      (hxy.2 (i + k)).1 (hxy.2 (i + k)).2.le (by linarith) (by unfold pairSum; ring)
  have hdec : matchingSum x y k = pairF (x i) (y (i + k)) +
      ∑ j ∈ univ.erase i, pairF (x j) (y (j + k)) := by
    unfold matchingSum
    exact (Finset.add_sum_erase univ (fun j => pairF (x j) (y (j + k))) (mem_univ i)).symm
  have hsum := Finset.sum_le_sum hle_j
  rw [← Finset.mul_sum] at hsum
  rw [hdec]
  linarith

/-- 「$A+17\pi/15<51/100+17\pi/15<41/10$」。 -/
theorem lobachevsky_pi_div_six_add_lt : lobachevsky (π / 6) + 17 * π / 15 < 41 / 10 := by
  have h1 := lobachevsky_pi_div_six_lt
  have h2 := pi_bounds_manuscript.2
  linarith

/-! ### 情形 3（第 316 行）：$S\ge 5\pi$ -/

/-- 「若 $S\ge 5\pi$，则至少有两个配对角和大于 $\pi$」：每个 $w_i<2\pi$，若至多一个大于 $\pi$，总和
$<2\pi+3\pi$。 -/
theorem exists_two_pairSum_gt_pi {x y : Fin 4 → ℝ} (hxy : Reduced x y) (hS : 5 * π ≤ totalAngle x y)
    (k : Fin 4) :
    ∃ i j, i ≠ j ∧ π < pairSum x y k i ∧ π < pairSum x y k j := by
  by_contra hcon
  push Not at hcon
  have hpi := Real.pi_pos
  have hsum := sum_pairSum x y k
  by_cases h1 : ∃ i, π < pairSum x y k i
  · obtain ⟨i, hi⟩ := h1
    have hsplit : pairSum x y k i + ∑ j ∈ univ.erase i, pairSum x y k j = ∑ j, pairSum x y k j :=
      Finset.add_sum_erase univ (pairSum x y k) (mem_univ i)
    have hrest : ∑ j ∈ univ.erase i, pairSum x y k j ≤ ∑ _j ∈ univ.erase i, π :=
      Finset.sum_le_sum fun j hj => hcon i j (Finset.ne_of_mem_erase hj).symm hi
    have hcard : ∑ _j ∈ univ.erase i, π = 3 * π := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      norm_num
    have hlt := pairSum_lt_two_pi hxy k i
    linarith
  · push Not at h1
    have hle : ∑ j, pairSum x y k j ≤ ∑ _j : Fin 4, π := Finset.sum_le_sum fun j _ => h1 j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
    norm_num at hle
    linarith

/-- 「故匹配和不超过 $2(147/100)+2(51/100)$」：两个大于 $\pi$ 的配对各 $f\le A<51/100$，其余每对
$f<147/100$（$w\le\pi$ 时 $f\le g<147/100$，$w>\pi$ 时 $f\le A$）。第 318 行「同上一段即得界」也用它。 -/
theorem matchingSum_lt_of_two_gt_pi {x y : Fin 4 → ℝ} (hxy : Reduced x y) (k i j : Fin 4) (hij : i ≠ j)
    (hi : π < pairSum x y k i) (hj : π < pairSum x y k j) :
    matchingSum x y k < 2 * (147 / 100) + 2 * (51 / 100) := by
  have hbig : ∀ m, π < pairSum x y k m → pairF (x m) (y (m + k)) < 51 / 100 := by
    intro m hm
    have h := pairF_le_lobachevsky_pi_div_six (t := pairSum x y k m - π) (hxy.1 m).1 (hxy.1 m).2.le
      (hxy.2 (m + k)).1 (hxy.2 (m + k)).2.le (by linarith) (by unfold pairSum; ring)
    linarith [lobachevsky_pi_div_six_lt]
  have hsmall : ∀ m, pairF (x m) (y (m + k)) < 147 / 100 := by
    intro m
    by_cases hm : π < pairSum x y k m
    · linarith [hbig m hm]
    · push Not at hm
      have h1 := pairF_le_gFun (hxy.1 m).1 (hxy.2 (m + k)).1 hm
      have h2 := gFun_lt (pairSum_nonneg hxy k m) hm
      exact lt_of_le_of_lt h1 h2
  have hj' : j ∈ univ.erase i := Finset.mem_erase.2 ⟨hij.symm, mem_univ j⟩
  have e1 : ∑ m, pairF (x m) (y (m + k)) =
      pairF (x i) (y (i + k)) + ∑ m ∈ univ.erase i, pairF (x m) (y (m + k)) :=
    (Finset.add_sum_erase univ (fun m => pairF (x m) (y (m + k))) (mem_univ i)).symm
  have e2 : ∑ m ∈ univ.erase i, pairF (x m) (y (m + k)) =
      pairF (x j) (y (j + k)) + ∑ m ∈ (univ.erase i).erase j, pairF (x m) (y (m + k)) :=
    (Finset.add_sum_erase (univ.erase i) (fun m => pairF (x m) (y (m + k))) hj').symm
  have hcard : ((univ.erase i).erase j).card = 2 := by
    rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem (mem_univ i), Finset.card_univ,
      Fintype.card_fin]
  have hrest : ∑ m ∈ (univ.erase i).erase j, pairF (x m) (y (m + k)) ≤
      ∑ _m ∈ (univ.erase i).erase j, (147 / 100 : ℝ) :=
    Finset.sum_le_sum fun m _ => (hsmall m).le
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at hrest
  unfold matchingSum
  rw [e1, e2]
  norm_num at hrest
  linarith [hbig i hi, hbig j hj]

/-- 「$2(147/100)+2(51/100)<41/10$」。 -/
theorem two_mul_add_two_mul_lt : 2 * (147 / 100 : ℝ) + 2 * (51 / 100) < 41 / 10 := by
  norm_num

/-! ### 情形 4（第 318 至 330 行）：$S=4\pi$、八个角都不超过 $5\pi/6$ -/

/-- 「若所有配对角和不超过 $\pi$，则它们全为 $\pi$，和为 $0$」。 -/
theorem matchingSum_eq_zero_of_all_le_pi {x y : Fin 4 → ℝ} (hxy : Reduced x y)
    (hS : totalAngle x y = 4 * π) (k : Fin 4) (hle : ∀ i, pairSum x y k i ≤ π) :
    (∀ i, pairSum x y k i = π) ∧ matchingSum x y k = 0 := by
  have hsum : ∑ i, pairSum x y k i = ∑ _i : Fin 4, π := by
    rw [sum_pairSum, hS]
    simp
  have hall := (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).1 hsum
  have hpf : ∀ i, pairF (x i) (y (i + k)) = 0 := by
    intro i
    have hp : x i + y (i + k) = π := hall i (mem_univ i)
    have hy : y (i + k) = π - x i := by linarith
    unfold pairF
    rw [hy, show x i + (π - x i) = π by ring, lobachevsky_pi, lobachevsky_pi_sub_neg]
    ring
  refine ⟨fun i => hall i (mem_univ i), ?_⟩
  unfold matchingSum
  simp [hpf]

/-- 上界函数 $H(t)=-A+\Lambda(\pi/6+t)-2\Lambda(t)$（原稿第 321 行）。 -/
noncomputable def hFun (t : ℝ) : ℝ :=
  -lobachevsky (π / 6) + lobachevsky (π / 6 + t) - 2 * lobachevsky t

/-- 「余下情形恰有一对等于 $\pi+t$（$0<t\le 2\pi/3$）」：两个角都不超过 $5\pi/6$，所以 $t\le 2\pi/3$。 -/
theorem le_two_pi_div_three_of_le {x y t : ℝ} (hx : x ≤ 5 * π / 6) (hy : y ≤ 5 * π / 6)
    (ht : x + y = π + t) : t ≤ 2 * π / 3 := by
  linarith

/-! ### 辅助引理：$\varphi(s)=\Lambda(s)+\Lambda(w-s)$ 的导数与单调性（本模块内部） -/

/-- 本模块内部：$0<\sin a\le\sin b$ 时，$\log\lvert 2\sin a\rvert\le\log\lvert 2\sin b\rvert$。 -/
private theorem pairLog_le_of_sin_le {a b : ℝ} (ha : 0 < Real.sin a)
    (hab : Real.sin a ≤ Real.sin b) :
    Real.log |2 * Real.sin a| ≤ Real.log |2 * Real.sin b| := by
  rw [abs_of_pos (show (0 : ℝ) < 2 * Real.sin a by linarith),
    abs_of_pos (show (0 : ℝ) < 2 * Real.sin b by linarith)]
  exact Real.log_le_log (by linarith) (by linarith)

/-- 本模块内部：$\sin(w-x)-\sin x = 2\sin(w/2-x)\cos(w/2)$。 -/
private theorem sin_sub_sin_half (w x : ℝ) :
    Real.sin (w - x) - Real.sin x = 2 * Real.sin (w / 2 - x) * Real.cos (w / 2) := by
  have h1 : (w - x - x) / 2 = w / 2 - x := by ring
  have h2 : (w - x + x) / 2 = w / 2 := by ring
  rw [Real.sin_sub_sin, h1, h2]

/-- 本模块内部：$\sin(w/2-x)\cos(w/2)\ge 0$ 时，$\sin x\le\sin(w-x)$。 -/
private theorem sin_le_sin_of_half_mul_nonneg {w x : ℝ}
    (h : 0 ≤ Real.sin (w / 2 - x) * Real.cos (w / 2)) :
    Real.sin x ≤ Real.sin (w - x) := by
  have := sin_sub_sin_half w x
  linarith

/-- 本模块内部：$\sin(w/2-x)\cos(w/2)\le 0$ 时，$\sin(w-x)\le\sin x$。 -/
private theorem sin_sub_le_sin_of_half_mul_nonpos {w x : ℝ}
    (h : Real.sin (w / 2 - x) * Real.cos (w / 2) ≤ 0) :
    Real.sin (w - x) ≤ Real.sin x := by
  have := sin_sub_sin_half w x
  linarith

/-- 本模块内部：$\varphi(s)=\Lambda(s)+\Lambda(w-s)$ 在 $\sin s\ne 0$、$\sin(w-s)\ne 0$ 处的导数。 -/
private theorem phi_hasDerivAt {w x : ℝ} (hx : Real.sin x ≠ 0) (hwx : Real.sin (w - x) ≠ 0) :
    HasDerivAt (fun t => lobachevsky t + lobachevsky (w - t))
      (-Real.log |2 * Real.sin x| + Real.log |2 * Real.sin (w - x)|) x := by
  have h2 : HasDerivAt (fun t => lobachevsky (w - t)) (Real.log |2 * Real.sin (w - x)|) x := by
    exact ((hasDerivAt_lobachevsky hwx).comp x ((hasDerivAt_id x).const_sub w)).congr_deriv
      (by ring)
  exact (hasDerivAt_lobachevsky hx).add h2

/-- 本模块内部：$\varphi$ 连续。 -/
private theorem phi_continuous (w : ℝ) :
    Continuous (fun t => lobachevsky t + lobachevsky (w - t)) :=
  continuous_lobachevsky.add (continuous_lobachevsky.comp (continuous_const.sub continuous_id))

/-- 本模块内部：区间内每点 $0<\sin s$、$0<\sin(w-s)$，且 $\sin s\le\sin(w-s)$ 时，$\varphi$ 单调不减。 -/
private theorem phi_monotoneOn {w : ℝ} {D : Set ℝ} (hD : Convex ℝ D)
    (hpos : ∀ s ∈ interior D, 0 < Real.sin s ∧ 0 < Real.sin (w - s))
    (hsign : ∀ s ∈ interior D, Real.sin s ≤ Real.sin (w - s)) :
    MonotoneOn (fun t => lobachevsky t + lobachevsky (w - t)) D := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg hD (phi_continuous w).continuousOn
    (f' := fun s => -Real.log |2 * Real.sin s| + Real.log |2 * Real.sin (w - s)|) ?_ ?_
  · intro s hs
    obtain ⟨h1, h2⟩ := hpos s hs
    exact (phi_hasDerivAt h1.ne' h2.ne').hasDerivWithinAt
  · intro s hs
    obtain ⟨h1, _⟩ := hpos s hs
    have := pairLog_le_of_sin_le h1 (hsign s hs)
    show 0 ≤ -Real.log |2 * Real.sin s| + Real.log |2 * Real.sin (w - s)|
    linarith

/-- 本模块内部：区间内每点 $0<\sin s$、$0<\sin(w-s)$，且 $\sin(w-s)\le\sin s$ 时，$\varphi$ 单调不增。 -/
private theorem phi_antitoneOn {w : ℝ} {D : Set ℝ} (hD : Convex ℝ D)
    (hpos : ∀ s ∈ interior D, 0 < Real.sin s ∧ 0 < Real.sin (w - s))
    (hsign : ∀ s ∈ interior D, Real.sin (w - s) ≤ Real.sin s) :
    AntitoneOn (fun t => lobachevsky t + lobachevsky (w - t)) D := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos hD (phi_continuous w).continuousOn
    (f' := fun s => -Real.log |2 * Real.sin s| + Real.log |2 * Real.sin (w - s)|) ?_ ?_
  · intro s hs
    obtain ⟨h1, h2⟩ := hpos s hs
    exact (phi_hasDerivAt h1.ne' h2.ne').hasDerivWithinAt
  · intro s hs
    obtain ⟨_, h2⟩ := hpos s hs
    have := pairLog_le_of_sin_le h2 (hsign s hs)
    show -Real.log |2 * Real.sin s| + Real.log |2 * Real.sin (w - s)| ≤ 0
    linarith

/-- 「其最大值在容许端点 $(5\pi/6,\pi/6+t)$ 处取得，上界为 $H(t)$」：角和 $\pi+t$、两角都在
$[0,5\pi/6]$ 时 $f(x,y)\le H(t)$。容许区间是 $x\in[\pi/6+t,5\pi/6]$；$\Lambda(x)+\Lambda(w-x)$ 在 $x<w/2$
递减、$x>w/2$ 递增（第 282 行的同一导数），最大值在端点。 -/
theorem pairF_le_hFun {x y t : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 5 * π / 6) (hy0 : 0 ≤ y) (hy1 : y ≤ 5 * π / 6)
    (ht0 : 0 < t) (ht : x + y = π + t) : pairF x y ≤ hFun t := by
  have hpi := Real.pi_pos
  have ht2 : t ≤ 2 * π / 3 := by linarith
  have hxa : π / 6 + t ≤ x := by linarith
  have hA : AntitoneOn (fun s => lobachevsky s + lobachevsky (π + t - s))
      (Set.Icc (π / 6 + t) ((π + t) / 2)) := by
    refine phi_antitoneOn (convex_Icc _ _) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨h0, h1⟩ := hs
      exact ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨h0, h1⟩ := hs
      apply sin_sub_le_sin_of_half_mul_nonpos
      have hs' : 0 < Real.sin ((π + t) / 2 - s) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hc : Real.cos ((π + t) / 2) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
      nlinarith
  have hM : MonotoneOn (fun s => lobachevsky s + lobachevsky (π + t - s))
      (Set.Icc ((π + t) / 2) (5 * π / 6)) := by
    refine phi_monotoneOn (convex_Icc _ _) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨h0, h1⟩ := hs
      exact ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨h0, h1⟩ := hs
      apply sin_le_sin_of_half_mul_nonneg
      have hs' : Real.sin ((π + t) / 2 - s) < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
      have hc : Real.cos ((π + t) / 2) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
      nlinarith
  have hend1 : lobachevsky (π / 6 + t) + lobachevsky (π + t - (π / 6 + t)) =
      lobachevsky (π / 6 + t) - lobachevsky (π / 6) := by
    rw [show π + t - (π / 6 + t) = 5 * π / 6 by ring, lobachevsky_five_pi_div_six]
    ring
  have hend2 : lobachevsky (5 * π / 6) + lobachevsky (π + t - 5 * π / 6) =
      lobachevsky (π / 6 + t) - lobachevsky (π / 6) := by
    rw [show π + t - 5 * π / 6 = π / 6 + t by ring, lobachevsky_five_pi_div_six]
    ring
  have key : lobachevsky x + lobachevsky (π + t - x) ≤
      lobachevsky (π / 6 + t) - lobachevsky (π / 6) := by
    rcases le_total x ((π + t) / 2) with hxm | hxm
    · have h : lobachevsky x + lobachevsky (π + t - x) ≤
          lobachevsky (π / 6 + t) + lobachevsky (π + t - (π / 6 + t)) :=
        hA ⟨le_rfl, by linarith⟩ ⟨hxa, hxm⟩ hxa
      linarith
    · have h : lobachevsky x + lobachevsky (π + t - x) ≤
          lobachevsky (5 * π / 6) + lobachevsky (π + t - 5 * π / 6) :=
        hM ⟨hxm, hx1⟩ ⟨by linarith, le_rfl⟩ hx1
      linarith
  have e : pairF x y = lobachevsky x + lobachevsky y - 2 * lobachevsky t := by
    unfold pairF
    rw [show x + y = t + π by linarith, lobachevsky_add_pi]
  have ey : π + t - x = y := by linarith
  rw [ey] at key
  rw [e]
  unfold hFun
  linarith

/-- 「当 $\pi/3\le t\le\pi/2$ 时明显有 $H(t)\le -A$」：$\Lambda(\pi/6+t)\le 0$（$\pi/6+t\in[\pi/2,2\pi/3]$），
$\Lambda(t)\ge 0$。 -/
theorem hFun_le_neg_of_mem {t : ℝ} (h0 : π / 3 ≤ t) (h1 : t ≤ π / 2) : hFun t ≤ -lobachevsky (π / 6) := by
  have hpi := Real.pi_pos
  have hU : lobachevsky (π / 6 + t) ≤ 0 := by
    have hmem1 : π / 2 ∈ Set.Icc (π / 6) (5 * π / 6) := Set.mem_Icc.2 ⟨by linarith, by linarith⟩
    have hmem2 : π / 6 + t ∈ Set.Icc (π / 6) (5 * π / 6) := Set.mem_Icc.2 ⟨by linarith, by linarith⟩
    have h := lobachevsky_antitoneOn hmem1 hmem2 (by linarith)
    rw [lobachevsky_pi_div_two] at h
    exact h
  have hL : 0 ≤ lobachevsky t := lobachevsky_nonneg (by linarith) h1
  unfold hFun
  linarith

/-- 「$H'(t)=\log(2\sin^2 t/\sin(\pi/6+t))$」，在 $\pi/2\le t\le 2\pi/3$ 内陈述（那里 $\sin t$、$\sin(\pi/6+t)$
都为正）。 -/
theorem hasDerivAt_hFun {t : ℝ} (h0 : π / 2 ≤ t) (h1 : t ≤ 2 * π / 3) :
    HasDerivAt hFun (Real.log (2 * Real.sin t ^ 2 / Real.sin (π / 6 + t))) t := by
  have hpi := Real.pi_pos
  have hb : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have ha : 0 < Real.sin (π / 6 + t) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have d1 : HasDerivAt (fun s => lobachevsky (π / 6 + s)) (-Real.log |2 * Real.sin (π / 6 + t)|) t := by
    have h := (hasDerivAt_lobachevsky ha.ne').comp t ((hasDerivAt_id t).const_add (π / 6))
    rw [mul_one] at h
    exact h
  have d2 : HasDerivAt lobachevsky (-Real.log |2 * Real.sin t|) t := hasDerivAt_lobachevsky hb.ne'
  have d3 := (d1.const_add (-lobachevsky (π / 6))).sub (d2.const_mul 2)
  have e : -Real.log |2 * Real.sin (π / 6 + t)| - 2 * (-Real.log |2 * Real.sin t|) =
      Real.log (2 * Real.sin t ^ 2 / Real.sin (π / 6 + t)) := by
    rw [abs_of_pos (mul_pos two_pos ha), abs_of_pos (mul_pos two_pos hb),
      Real.log_div (mul_pos two_pos (pow_pos hb 2)).ne' ha.ne',
      Real.log_mul two_ne_zero (pow_pos hb 2).ne', Real.log_pow,
      Real.log_mul two_ne_zero ha.ne', Real.log_mul two_ne_zero hb.ne']
    push_cast
    ring
  rw [← e]
  exact d3

/-- 「$>0$」：$\pi/2\le t\le 2\pi/3$ 时 $2\sin^2 t>\sin(\pi/6+t)$。 -/
theorem hFun_deriv_pos {t : ℝ} (h0 : π / 2 ≤ t) (h1 : t ≤ 2 * π / 3) :
    0 < Real.log (2 * Real.sin t ^ 2 / Real.sin (π / 6 + t)) := by
  have hpi := Real.pi_pos
  have ha : 0 < Real.sin (π / 6 + t) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs : Real.sqrt 3 / 2 ≤ Real.sin t := by
    have hsin : Real.sin (π / 3) ≤ Real.sin (π - t) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    rw [Real.sin_pi_sub, Real.sin_pi_div_three] at hsin
    exact hsin
  have h3 := sqrt_three_bounds.1
  have hs2 : 0.865 < Real.sin t := by linarith
  have hle1 := Real.sin_le_one (π / 6 + t)
  have hgt : 1 < 2 * Real.sin t ^ 2 / Real.sin (π / 6 + t) := by
    rw [one_lt_div ha]
    nlinarith
  exact Real.log_pos hgt

/-- 「$H(2\pi/3)=-B$」。 -/
theorem hFun_two_pi_div_three : hFun (2 * π / 3) = -lobachevsky (π / 3) := by
  unfold hFun
  rw [show π / 6 + 2 * π / 3 = 5 * π / 6 by ring, lobachevsky_five_pi_div_six,
    show 2 * π / 3 = π - π / 3 by ring, lobachevsky_pi_sub_neg, lobachevsky_pi_div_three]
  ring

/-- 「故 $H(t)\le H(2\pi/3)=-B$」（$\pi/2\le t\le 2\pi/3$）。 -/
theorem hFun_le_neg_B {t : ℝ} (h0 : π / 2 ≤ t) (h1 : t ≤ 2 * π / 3) : hFun t ≤ -lobachevsky (π / 3) := by
  have hpi := Real.pi_pos
  have hmono : MonotoneOn hFun (Set.Icc (π / 2) (2 * π / 3)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => Real.log (2 * Real.sin s ^ 2 / Real.sin (π / 6 + s)))
      (convex_Icc _ _) ?_ ?_ ?_
    · intro s hs
      exact (hasDerivAt_hFun hs.1 hs.2).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact (hasDerivAt_hFun hs.1.le hs.2.le).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact (hFun_deriv_pos hs.1.le hs.2.le).le
  have := hmono (Set.mem_Icc.2 ⟨h0, h1⟩) (Set.mem_Icc.2 ⟨by linarith, le_rfl⟩) h1
  rw [hFun_two_pi_div_three] at this
  exact this

/-- 「这两段中匹配和均小于 $3(147/100)-1/3<41/10$」：$\pi/3\le t\le 2\pi/3$ 时。 -/
theorem matchingSum_lt_of_one_eq_mid {x y : Fin 4 → ℝ} (hxy : Reduced x y)
    (h56 : (∀ i, x i ≤ 5 * π / 6) ∧ (∀ j, y j ≤ 5 * π / 6))
    (k i : Fin 4) {t : ℝ} (hi : pairSum x y k i = π + t) (ht0 : π / 3 ≤ t) (ht1 : t ≤ 2 * π / 3)
    (hrest : ∀ j, j ≠ i → pairSum x y k j ≤ π) :
    matchingSum x y k < 3 * (147 / 100) - 1 / 3 := by
  have hpi := Real.pi_pos
  have hi' : x i + y (i + k) = π + t := hi
  have hI : pairF (x i) (y (i + k)) ≤ hFun t :=
    pairF_le_hFun (hxy.1 i).1 (h56.1 i) (hxy.2 (i + k)).1 (h56.2 (i + k)) (by linarith) hi'
  have hR : ∀ m : Fin 3, pairF (x (i.succAbove m)) (y (i.succAbove m + k)) < 147 / 100 := by
    intro m
    have hp := hrest (i.succAbove m) (Fin.succAbove_ne i m)
    have h1 := pairF_le_gFun (hxy.1 (i.succAbove m)).1 (hxy.2 (i.succAbove m + k)).1 hp
    have h2 := gFun_lt (pairSum_nonneg hxy k (i.succAbove m)) hp
    exact lt_of_le_of_lt h1 h2
  have hRs : ∑ m : Fin 3, pairF (x (i.succAbove m)) (y (i.succAbove m + k)) < 3 * (147 / 100) := by
    have hs := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun m (_ : m ∈ (univ : Finset (Fin 3))) => hR m)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hs
    linarith
  have hdec : matchingSum x y k = pairF (x i) (y (i + k)) +
      ∑ m : Fin 3, pairF (x (i.succAbove m)) (y (i.succAbove m + k)) := by
    unfold matchingSum
    exact Fin.sum_univ_succAbove _ i
  rcases le_total t (π / 2) with htm | htm
  · have hHn := hFun_le_neg_of_mem ht0 htm
    have hA := one_half_lt_lobachevsky_pi_div_six
    linarith
  · have hHB := hFun_le_neg_B htm ht1
    have hB := one_third_lt_lobachevsky_pi_div_three
    linarith

/-- 「$3(147/100)-1/3<41/10$」。 -/
theorem three_mul_sub_lt : 3 * (147 / 100 : ℝ) - 1 / 3 < 41 / 10 := by
  norm_num

/-- 「当 $0\le t\le\pi/3$ 时 $H(t)\le 0$」：$\Lambda(\pi/6+t)\le A$，$\Lambda(t)\ge 0$。 -/
theorem hFun_nonpos {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π / 3) : hFun t ≤ 0 := by
  have hpi := Real.pi_pos
  have hU : lobachevsky (π / 6 + t) ≤ lobachevsky (π / 6) := (le_abs_self _).trans (abs_lobachevsky_le _)
  have hL : 0 ≤ lobachevsky t := lobachevsky_nonneg h0 (by linarith)
  unfold hFun
  linarith

/-- 「$g(\pi-z)=2\Lambda((\pi-z)/2)+2\Lambda(z)$」。 -/
theorem gFun_pi_sub (z : ℝ) : gFun (π - z) = 2 * lobachevsky ((π - z) / 2) + 2 * lobachevsky z := by
  unfold gFun
  rw [lobachevsky_pi_sub_neg]
  ring

/-- 「在 $[0,t]$ 上凹」：$t\le\pi/3$ 时 $z\mapsto g(\pi-z)$ 在 $[0,t]$ 上凹（$\pi-z\in[2\pi/3,\pi]$，
落在 `concaveOn_gFun` 的区间里）。 -/
theorem concaveOn_gFun_pi_sub {t : ℝ} (ht : t ≤ π / 3) :
    ConcaveOn ℝ (Set.Icc 0 t) (fun z => gFun (π - z)) := by
  have hpi := Real.pi_pos
  refine ⟨convex_Icc 0 t, fun x hx y hy a b ha hb hab => ?_⟩
  have hx' : π - x ∈ Set.Icc (π / 2) π := ⟨by linarith [hx.1, hx.2], by linarith [hx.1]⟩
  have hy' : π - y ∈ Set.Icc (π / 2) π := ⟨by linarith [hy.1, hy.2], by linarith [hy.1]⟩
  have hc := concaveOn_gFun.2 hx' hy' ha hb hab
  have e : a • (π - x) + b • (π - y) = π - (a • x + b • y) := by
    simp only [smul_eq_mul]
    linear_combination π * hab
  rw [e] at hc
  simp only [smul_eq_mul] at hc ⊢
  exact hc

/-- 「由 Jensen 不等式，记 $z=t/3$」：三个 $z_j\ge 0$、$\sum z_j=t\le\pi/3$ 时
$\sum g(\pi-z_j)\le 3g(\pi-t/3)$。 -/
theorem sum_gFun_pi_sub_le {t : ℝ} (ht : t ≤ π / 3) (z : Fin 3 → ℝ) (hz : ∀ j, 0 ≤ z j)
    (hsum : ∑ j, z j = t) :
    ∑ j, gFun (π - z j) ≤ 3 * gFun (π - t / 3) := by
  have hmem : ∀ j ∈ (univ : Finset (Fin 3)), z j ∈ Set.Icc 0 t := by
    intro j _
    refine ⟨hz j, ?_⟩
    rw [← hsum]
    exact Finset.single_le_sum (fun l _ => hz l) (mem_univ j)
  have hJ := (concaveOn_gFun_pi_sub ht).le_map_sum (t := (univ : Finset (Fin 3)))
    (w := fun _ => (1 / 3 : ℝ)) (p := z) (fun _ _ => by norm_num) (by norm_num) hmem
  simp only [smul_eq_mul, ← Finset.mul_sum, hsum] at hJ
  have e : π - 1 / 3 * t = π - t / 3 := by ring
  rw [e] at hJ
  linarith

/-- 「$\Lambda((\pi-z)/2)\le(z/2)\log 2$」：$\Lambda((\pi-z)/2)=\int_{(\pi-z)/2}^{\pi/2}\log(2\sin w)\,dw$，
被积函数不超过 $\log 2$。在 $0\le z\le\pi$ 陈述。 -/
theorem lobachevsky_pi_sub_div_two_le {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ π) :
    lobachevsky ((π - z) / 2) ≤ z / 2 * Real.log 2 := by
  have hsub := lobachevsky_sub ((π - z) / 2) (π / 2)
  rw [lobachevsky_pi_div_two] at hsub
  have hint : ∫ w in ((π - z) / 2)..(π / 2), Real.log |2 * Real.sin w| ≤
      ∫ _w in ((π - z) / 2)..(π / 2), Real.log 2 := by
    apply intervalIntegral.integral_mono_on (by linarith)
      (intervalIntegrable_log_abs_two_sin _ _) intervalIntegrable_const
    intro w _
    show Real.log |2 * Real.sin w| ≤ Real.log 2
    rcases eq_or_ne (Real.sin w) 0 with hs | hs
    · rw [hs, mul_zero, abs_zero, Real.log_zero]
      exact Real.log_nonneg (by norm_num)
    · have hpos : 0 < |2 * Real.sin w| := abs_pos.2 (mul_ne_zero two_ne_zero hs)
      have hle2 : |2 * Real.sin w| ≤ 2 := by
        rw [abs_le]
        constructor <;> nlinarith [Real.neg_one_le_sin w, Real.sin_le_one w]
      exact Real.log_le_log hpos hle2
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  have e : π / 2 - (π - z) / 2 = z / 2 := by ring
  rw [e] at hint
  linarith

/-- 「$3g(\pi-z)\le 3z\log 2+6A\le\frac\pi3\log 2+6\cdot\frac{51}{100}<\frac{41}{10}$」（$0\le z\le\pi/9$）。 -/
theorem three_gFun_pi_sub_le {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ π / 9) :
    3 * gFun (π - z) ≤ 3 * z * Real.log 2 + 6 * lobachevsky (π / 6) ∧
      3 * z * Real.log 2 + 6 * lobachevsky (π / 6) ≤ π / 3 * Real.log 2 + 6 * (51 / 100) ∧
      π / 3 * Real.log 2 + 6 * (51 / 100) < 41 / 10 := by
  have hpi := Real.pi_pos
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hA := lobachevsky_pi_div_six_lt
  have hpi_b := pi_bounds_manuscript.2
  have hlog := log_two_lt_manuscript
  have hzpi : z ≤ π := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have h1' := gFun_pi_sub z
    have h2 := lobachevsky_pi_sub_div_two_le h0 hzpi
    have h3 := (le_abs_self _).trans (abs_lobachevsky_le z)
    rw [h1']
    linarith
  · have h4 : 3 * z ≤ π / 3 := by linarith
    have h5 : 3 * z * Real.log 2 ≤ π / 3 * Real.log 2 := mul_le_mul_of_nonneg_right h4 hl.le
    linarith
  · have h6 : π / 3 < 22 / 7 / 3 := by linarith
    have h7 : π / 3 * Real.log 2 < 22 / 7 / 3 * Real.log 2 := mul_lt_mul_of_pos_right h6 hl
    have h8 : 22 / 7 / 3 * Real.log 2 < 22 / 7 / 3 * (347 / 500) :=
      mul_lt_mul_of_pos_left hlog (by norm_num)
    linarith

/-- 情形 4 最后一段的结论：$0<t\le\pi/3$ 时匹配和小于 $41/10$（余下三配对角和记为 $\pi-z_j$，
$z_j\ge 0$、$\sum z_j=t$）。 -/
theorem matchingSum_lt_of_one_eq_low {x y : Fin 4 → ℝ} (hxy : Reduced x y)
    (h56 : (∀ i, x i ≤ 5 * π / 6) ∧ (∀ j, y j ≤ 5 * π / 6)) (hS : totalAngle x y = 4 * π)
    (k i : Fin 4) {t : ℝ} (hi : pairSum x y k i = π + t) (ht0 : 0 < t) (ht1 : t ≤ π / 3)
    (hrest : ∀ j, j ≠ i → pairSum x y k j ≤ π) :
    matchingSum x y k < 41 / 10 := by
  have hpi := Real.pi_pos
  have hi' : x i + y (i + k) = π + t := hi
  have hI : pairF (x i) (y (i + k)) ≤ hFun t :=
    pairF_le_hFun (hxy.1 i).1 (h56.1 i) (hxy.2 (i + k)).1 (h56.2 (i + k)) ht0 hi'
  have hH : hFun t ≤ 0 := hFun_nonpos ht0.le ht1
  have hz : ∀ m : Fin 3, 0 ≤ π - pairSum x y k (i.succAbove m) := fun m => by
    have := hrest (i.succAbove m) (Fin.succAbove_ne i m)
    linarith
  have hsum_t : ∑ m : Fin 3, (π - pairSum x y k (i.succAbove m)) = t := by
    have hfull : ∑ j, pairSum x y k j = 4 * π := by
      rw [sum_pairSum, hS]
    rw [Fin.sum_univ_succAbove _ i] at hfull
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  have hsum_le : ∑ m : Fin 3, pairF (x (i.succAbove m)) (y (i.succAbove m + k)) ≤
      ∑ m : Fin 3, gFun (π - (π - pairSum x y k (i.succAbove m))) := by
    refine Finset.sum_le_sum fun m _ => ?_
    have hp := hrest (i.succAbove m) (Fin.succAbove_ne i m)
    have h1 := pairF_le_gFun (hxy.1 (i.succAbove m)).1 (hxy.2 (i.succAbove m + k)).1 hp
    rw [sub_sub_cancel]
    exact h1
  have ht3 : t ≤ π / 3 := ht1
  have hsum_g : ∑ m : Fin 3, gFun (π - (π - pairSum x y k (i.succAbove m))) ≤
      3 * gFun (π - t / 3) :=
    sum_gFun_pi_sub_le ht3 (fun m => π - pairSum x y k (i.succAbove m)) hz hsum_t
  have hthree := three_gFun_pi_sub_le (z := t / 3) (by linarith) (by linarith)
  obtain ⟨h3a, h3b, h3c⟩ := hthree
  have hdec : matchingSum x y k = pairF (x i) (y (i + k)) +
      ∑ m : Fin 3, pairF (x (i.succAbove m)) (y (i.succAbove m + k)) := by
    unfold matchingSum
    exact Fin.sum_univ_succAbove _ i
  linarith

/-! ### 命题 4.1 的前半 -/

/-- 单个匹配：命题 4.1 的条件下匹配和小于 $41/10$（汇总情形 1 至 4）。$S=8\pi$ 在 $[0,\pi)$ 内取不到，
照原稿列入条件，前提自相矛盾时结论平凡成立。 -/
theorem matchingSum_lt_prop41 {x y : Fin 4 → ℝ} (hxy : Reduced x y) {n : ℕ}
    (hS : totalAngle x y = n * π)
    (hcase : n ∈ ({0, 1, 2, 5, 6, 7, 8} : Finset ℕ) ∨
      (n = 4 ∧ (∀ i, x i ≤ 5 * π / 6) ∧ (∀ j, y j ≤ 5 * π / 6)))
    (k : Fin 4) :
    matchingSum x y k < 41 / 10 := by
  have hpi := Real.pi_pos
  by_cases h2 : ∃ i j, i ≠ j ∧ π < pairSum x y k i ∧ π < pairSum x y k j
  · obtain ⟨i, j, hij, hi, hj⟩ := h2
    exact (matchingSum_lt_of_two_gt_pi hxy k i j hij hi hj).trans two_mul_add_two_mul_lt
  · push Not at h2
    have hn4 : n ≤ 4 := by
      by_contra hc
      push Not at hc
      have hn5 : 5 ≤ n := hc
      have hn5r : (5 : ℝ) ≤ n := by exact_mod_cast hn5
      obtain ⟨a, b, hab, ha, hb⟩ := exists_two_pairSum_gt_pi hxy
        (by rw [hS]; exact mul_le_mul_of_nonneg_right hn5r hpi.le) k
      exact absurd (h2 a b hab ha) (not_le.2 hb)
    have hcase' : n ≤ 2 ∨ (n = 4 ∧ (∀ i, x i ≤ 5 * π / 6) ∧ (∀ j, y j ≤ 5 * π / 6)) := by
      rcases hcase with hn | h4
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hn
        left
        omega
      · exact Or.inr h4
    by_cases h1 : ∃ i, π < pairSum x y k i
    · obtain ⟨i, hi⟩ := h1
      have hrest : ∀ j, j ≠ i → pairSum x y k j ≤ π := fun j hj => h2 i j (Ne.symm hj) hi
      rcases hcase' with hn2 | ⟨hn4', hx56, hy56⟩
      · exact (matchingSum_lt_of_one_gt_pi hxy hn2 hS k i hi).trans lobachevsky_pi_div_six_add_lt
      · obtain ⟨t, ht⟩ : ∃ t, pairSum x y k i = π + t := ⟨pairSum x y k i - π, by ring⟩
        have hS4 : totalAngle x y = 4 * π := by rw [hS, hn4']; norm_num
        have ht0 : 0 < t := by linarith
        by_cases ht3 : t ≤ π / 3
        · exact matchingSum_lt_of_one_eq_low hxy ⟨hx56, hy56⟩ hS4 k i ht ht0 ht3 hrest
        · have hx' : x i + y (i + k) = π + t := ht
          have ht2 : t ≤ 2 * π / 3 :=
            le_two_pi_div_three_of_le (hx56 i) (hy56 (i + k)) hx'
          exact (matchingSum_lt_of_one_eq_mid hxy ⟨hx56, hy56⟩ k i ht
            (le_of_lt (not_le.1 ht3)) ht2 hrest).trans three_mul_sub_lt
    · push Not at h1
      rcases hcase' with hn2 | ⟨hn4', _, _⟩
      · exact matchingSum_lt_of_all_le_pi hxy hn2 hS k h1
      · have hS4 : totalAngle x y = 4 * π := by rw [hS, hn4']; norm_num
        linarith [(matchingSum_eq_zero_of_all_le_pi hxy hS4 k h1).2]

/-- 命题 4.1（前半，原稿第 270 行）：「若 $S/\pi\in\{0,1,2,5,6,7,8\}$，或 $S=4\pi$ 且八个角均不超过
$5\pi/6$，则 $\Phi<41/10$」。 -/
theorem octaPhi_lt_prop41 {x y : Fin 4 → ℝ} (hxy : Reduced x y) {n : ℕ}
    (hS : totalAngle x y = n * π)
    (hcase : n ∈ ({0, 1, 2, 5, 6, 7, 8} : Finset ℕ) ∨
      (n = 4 ∧ (∀ i, x i ≤ 5 * π / 6) ∧ (∀ j, y j ≤ 5 * π / 6))) :
    octaPhi x y < 41 / 10 := by
  exact octaPhi_lt_of_matchingSum_lt x y (41 / 10) fun k => matchingSum_lt_prop41 hxy hS hcase k

/-! ### 情形 5（第 332 行）：水平积分边 $E_{e^{-6}}$

原文：「最后，水平积分边上 $\rho=e^{-6}<1/300$，由级数立得 $|\Lambda_\rho|\le\rho/(2(1-\rho))<1/598$。
式 (3.3) 中十六个交叉项总贡献至多 $8A$，八个径向项总贡献至多 $4/299$，于是
$E_{e^{-6}}\le 8A+4/299<41/10$。」 -/

/-- 径向正则化 Lobachevsky 函数 $\Lambda_\rho(t)=\frac12\sum_{n\ge 1}\rho^n\sin(2nt)/n^2$（原稿第 230 行）。
求和下标从 0 起，第 $n$ 项对应原稿的 $n+1$。$|\rho|\le1$ 时级数绝对收敛；$|\rho|>1$ 时级数一般发散，`tsum` 对不可和的级数按
Lean 的约定取 $0$（原稿的定义域是 $0\le\rho\le1$；本文件的用例 $\rho=1$、$\rho=1/2$、$\rho=e^{-6}$ 都在可和范围内）。 -/
noncomputable def lobachevskyRho (ρ t : ℝ) : ℝ :=
  1 / 2 * ∑' n : ℕ, ρ ^ (n + 1) * Real.sin (2 * (n + 1) * t) / ((n : ℝ) + 1) ^ 2

/-- 锚点：「显然 $\Lambda_1=\Lambda$」（原稿第 233 行）对本文件的定义成立。由 `hasSum_lobachevsky`。 -/
theorem lobachevskyRho_one (t : ℝ) : lobachevskyRho 1 t = lobachevsky t := by
  unfold lobachevskyRho
  rw [← (hasSum_lobachevsky t).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [one_pow, one_mul, div_eq_mul_inv, mul_inv]
  ring

/-- 锚点：$\Lambda_{1/2}(\pi/4)=\frac12\left(\frac12-\frac{1}{9\cdot8}+\frac{1}{25\cdot32}-\cdots\right)\approx0.2436$，
钉住 $\Lambda_\rho$ 对 $\rho$ 的依赖（把 $\rho^n$ 写成 $\rho^{2n}$ 时这里约为 $0.124$）。 -/
theorem lobachevskyRho_half_pi_div_four :
    6 / 25 < lobachevskyRho (1 / 2) (π / 4) ∧ lobachevskyRho (1 / 2) (π / 4) < 1 / 4 := by
  set f : ℕ → ℝ := fun n =>
    (1 / 2 : ℝ) ^ (n + 1) * Real.sin (2 * ((n : ℝ) + 1) * (π / 4)) / ((n : ℝ) + 1) ^ 2 with hf
  have hval : lobachevskyRho (1 / 2) (π / 4) = 1 / 2 * ∑' n, f n := rfl
  -- 通项：$|a_n|\le\rho^{n+1}/(n+1)^2$
  have habs : ∀ n : ℕ, ‖f n‖ ≤ (1 / 2 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 := by
    intro n
    have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
    have hs : |Real.sin (2 * ((n : ℝ) + 1) * (π / 4))| ≤ 1 := Real.abs_sin_le_one _
    have hd : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
    simp only [hf]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hp,
      abs_of_nonneg hd.le]
    gcongr
    nlinarith [mul_le_mul_of_nonneg_left hs hp]
  have hgeo : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) := by
    refine ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2)).congr fun n => ?_
    ring
  have hb : ∀ n : ℕ, ‖f n‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    intro n
    have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
    refine (habs n).trans (div_le_self hp ?_)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hsum : Summable f := (Summable.of_nonneg_of_le (fun n => norm_nonneg _) hb hgeo).of_norm
  have hsplit := hsum.sum_add_tsum_nat_add 4
  -- 前四项：$\sin(\pi/2)=1$，$\sin\pi=0$，$\sin(3\pi/2)=-1$，$\sin2\pi=0$
  have s0 : Real.sin (2 * (((0 : ℕ) : ℝ) + 1) * (π / 4)) = 1 := by
    rw [show 2 * (((0 : ℕ) : ℝ) + 1) * (π / 4) = π / 2 by push_cast; ring, Real.sin_pi_div_two]
  have s1 : Real.sin (2 * (((1 : ℕ) : ℝ) + 1) * (π / 4)) = 0 := by
    rw [show 2 * (((1 : ℕ) : ℝ) + 1) * (π / 4) = π by push_cast; ring, Real.sin_pi]
  have s2 : Real.sin (2 * (((2 : ℕ) : ℝ) + 1) * (π / 4)) = -1 := by
    rw [show 2 * (((2 : ℕ) : ℝ) + 1) * (π / 4) = π / 2 + π by push_cast; ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  have s3 : Real.sin (2 * (((3 : ℕ) : ℝ) + 1) * (π / 4)) = 0 := by
    rw [show 2 * (((3 : ℕ) : ℝ) + 1) * (π / 4) = 2 * π by push_cast; ring, Real.sin_two_pi]
  have hfirst : ∑ i ∈ Finset.range 4, f i = 1 / 2 - 1 / 72 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hf, s0, s1, s2, s3]
    norm_num
  -- 第 5 项起：$|a_n|\le\rho^{n+1}/25$（$n\ge4$），几何求和得 $1/400$
  have htail_bound : ∀ i : ℕ, ‖f (i + 4)‖ ≤ (1 / 2 : ℝ) ^ (i + 4 + 1) / 25 := by
    intro i
    refine (habs (i + 4)).trans ?_
    have h5 : (5 : ℝ) ≤ ((i + 4 : ℕ) : ℝ) + 1 := by
      push_cast
      linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ (i : ℝ))]
    have h25 : (25 : ℝ) ≤ (((i + 4 : ℕ) : ℝ) + 1) ^ 2 := by nlinarith [h5]
    have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (i + 4 + 1) := by positivity
    gcongr
  have hgeo_tail : Summable (fun i : ℕ => (1 / 2 : ℝ) ^ (i + 4 + 1) / 25) := by
    refine ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left ((1 / 2 : ℝ) ^ 5 / 25)).congr fun i => ?_
    ring
  have hnorm_tail : Summable (fun i : ℕ => ‖f (i + 4)‖) :=
    Summable.of_nonneg_of_le (fun i => norm_nonneg _) htail_bound hgeo_tail
  have hT : ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 4 + 1) / 25 = 1 / 400 := by
    have e : ∀ i : ℕ, (1 / 2 : ℝ) ^ (i + 4 + 1) / 25 = ((1 / 2 : ℝ) ^ 5 / 25) * (1 / 2 : ℝ) ^ i :=
      fun i => by ring
    rw [tsum_congr e, tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
    norm_num
  have htail : |∑' i, f (i + 4)| ≤ 1 / 400 := by
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hnorm_tail).trans ?_
    rw [← hT]
    exact Summable.tsum_le_tsum htail_bound hnorm_tail hgeo_tail
  have hS : ∑' n, f n = 1 / 2 - 1 / 72 + ∑' i, f (i + 4) := by
    rw [← hsplit, hfirst]
  have hTabs := abs_le.1 htail
  rw [hval, hS]
  constructor <;> linarith [hTabs.1, hTabs.2]

/-- $E_\rho=\sum_i\Lambda_\rho(x_i)+\sum_j\Lambda_\rho(y_j)-\frac12\sum_{i,j}\Lambda(x_i+y_j)$（原稿式 (3.3) 之后，
第 254 行）。 -/
noncomputable def eRho (ρ : ℝ) (x y : Fin 4 → ℝ) : ℝ :=
  ∑ i, lobachevskyRho ρ (x i) + ∑ j, lobachevskyRho ρ (y j) -
    1 / 2 * ∑ i, ∑ j, lobachevsky (x i + y j)

/-- 锚点：「$\Phi=E_1$」（原稿第 260 行），由 `lobachevskyRho_one`。 -/
theorem eRho_one (x y : Fin 4 → ℝ) : eRho 1 x y = octaPhi x y := by
  unfold eRho octaPhi
  simp only [lobachevskyRho_one]

/-- 「$\rho=e^{-6}<1/300$」。 -/
theorem exp_neg_six_lt : Real.exp (-6) < 1 / 300 := by
  have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h6 : Real.exp 6 = Real.exp 1 ^ 6 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h300 : (300 : ℝ) < Real.exp 6 := by
    rw [h6]
    have h27 : (2.7 : ℝ) ^ 6 < Real.exp 1 ^ 6 := by gcongr
    have h27' : (300 : ℝ) < (2.7 : ℝ) ^ 6 := by norm_num
    linarith
  have hprod : Real.exp (-6) * Real.exp 6 = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hpos : 0 < Real.exp (-6) := Real.exp_pos _
  nlinarith [mul_pos hpos (sub_pos.2 h300)]

/-- 「由级数立得 $|\Lambda_\rho|\le\rho/(2(1-\rho))$」：$|\sin|\le 1$、$1/n^2\le 1$，再求几何级数。 -/
theorem abs_lobachevskyRho_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (t : ℝ) :
    |lobachevskyRho ρ t| ≤ ρ / (2 * (1 - ρ)) := by
  have hgeo : Summable (fun n : ℕ => ρ ^ (n + 1)) := by
    refine ((summable_geometric_of_lt_one h0 h1).mul_left ρ).congr fun n => ?_
    ring
  have hterm : ∀ n : ℕ, ‖ρ ^ (n + 1) * Real.sin (2 * ((n : ℝ) + 1) * t) / ((n : ℝ) + 1) ^ 2‖ ≤
      ρ ^ (n + 1) := by
    intro n
    have hd : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have hs : |Real.sin (2 * ((n : ℝ) + 1) * t)| ≤ 1 := Real.abs_sin_le_one _
    have hp : 0 ≤ ρ ^ (n + 1) := pow_nonneg h0 _
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hp,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 2)]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hs hp, mul_le_mul_of_nonneg_left hd hp]
  have hnorm : Summable (fun n : ℕ =>
      ‖ρ ^ (n + 1) * Real.sin (2 * ((n : ℝ) + 1) * t) / ((n : ℝ) + 1) ^ 2‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hterm hgeo
  have hgeo_val : ∑' n : ℕ, ρ ^ (n + 1) = ρ / (1 - ρ) := by
    simp_rw [pow_succ]
    rw [tsum_mul_right, tsum_geometric_of_lt_one h0 h1]
    ring
  have hS : ‖∑' n : ℕ, ρ ^ (n + 1) * Real.sin (2 * ((n : ℝ) + 1) * t) / ((n : ℝ) + 1) ^ 2‖ ≤
      ρ / (1 - ρ) := by
    refine (norm_tsum_le_tsum_norm hnorm).trans ?_
    rw [← hgeo_val]
    exact Summable.tsum_le_tsum hterm hnorm hgeo
  have hne : (1 - ρ) ≠ 0 := ne_of_gt (by linarith)
  unfold lobachevskyRho
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hS (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans (le_of_eq ?_)
  field_simp

/-- 「$<1/598$」：$0\le\rho<1/300$ 时。 -/
theorem div_two_one_sub_lt {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1 / 300) : ρ / (2 * (1 - ρ)) < 1 / 598 := by
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- 「十六个交叉项总贡献至多 $8A$」。 -/
theorem cross_terms_le (x y : Fin 4 → ℝ) :
    -(1 / 2 * ∑ i, ∑ j, lobachevsky (x i + y j)) ≤ 8 * lobachevsky (π / 6) := by
  have h : ∀ i j, -lobachevsky (π / 6) ≤ lobachevsky (x i + y j) := fun i j =>
    (abs_le.1 (abs_lobachevsky_le (x i + y j))).1
  have hs : ∑ _i : Fin 4, ∑ _j : Fin 4, (-lobachevsky (π / 6)) ≤
      ∑ i, ∑ j, lobachevsky (x i + y j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  norm_num at hs
  linarith

/-- 「八个径向项总贡献至多 $4/299$」。 -/
theorem radial_terms_le (x y : Fin 4 → ℝ) :
    ∑ i, lobachevskyRho (Real.exp (-6)) (x i) + ∑ j, lobachevskyRho (Real.exp (-6)) (y j) ≤ 4 / 299 := by
  have hρ0 : (0 : ℝ) ≤ Real.exp (-6) := (Real.exp_pos _).le
  have hρ1 : Real.exp (-6) < 1 := lt_trans exp_neg_six_lt (by norm_num)
  have hb : ∀ t, lobachevskyRho (Real.exp (-6)) t ≤ 1 / 598 := by
    intro t
    have h1 : |lobachevskyRho (Real.exp (-6)) t| < 1 / 598 :=
      (abs_lobachevskyRho_le hρ0 hρ1 t).trans_lt (div_two_one_sub_lt hρ0 exp_neg_six_lt)
    exact (abs_lt.1 h1).2.le
  have hs1 : ∑ i, lobachevskyRho (Real.exp (-6)) (x i) ≤ ∑ _i : Fin 4, (1 / 598 : ℝ) :=
    Finset.sum_le_sum fun i _ => hb (x i)
  have hs2 : ∑ j, lobachevskyRho (Real.exp (-6)) (y j) ≤ ∑ _j : Fin 4, (1 / 598 : ℝ) :=
    Finset.sum_le_sum fun j _ => hb (y j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs1 hs2
  norm_num at hs1 hs2
  linarith

/-- 「于是 $E_{e^{-6}}\le 8A+4/299<41/10$」（命题 4.1 后半，原稿第 270 行）。对任意实角成立。 -/
theorem eRho_exp_neg_six_lt (x y : Fin 4 → ℝ) :
    eRho (Real.exp (-6)) x y ≤ 8 * lobachevsky (π / 6) + 4 / 299 ∧
      8 * lobachevsky (π / 6) + 4 / 299 < 41 / 10 := by
  have hc := cross_terms_le x y
  have hr := radial_terms_le x y
  have hA := lobachevsky_pi_div_six_lt
  refine ⟨?_, by linarith⟩
  unfold eRho
  linarith

/-- 见证：命题 4.1 第一类前提可满足（八角全为 0，$n=0$）。 -/
theorem prop41_witness_zero :
    Reduced (fun _ => 0) (fun _ => 0) ∧ totalAngle (fun _ => 0) (fun _ => 0) = (0 : ℕ) * π := by
  refine ⟨⟨fun _ => ⟨le_refl _, Real.pi_pos⟩, fun _ => ⟨le_refl _, Real.pi_pos⟩⟩, ?_⟩
  simp [totalAngle]

/-- 见证：命题 4.1 的 $S=4\pi$ 分支前提可满足（八角全为 $\pi/2$）。 -/
theorem prop41_witness_four :
    Reduced (fun _ => π / 2) (fun _ => π / 2) ∧
      totalAngle (fun _ => π / 2) (fun _ => π / 2) = (4 : ℕ) * π ∧
      (∀ i : Fin 4, (fun _ => π / 2) i ≤ 5 * π / 6) := by
  have hpi := Real.pi_pos
  refine ⟨⟨fun _ => ⟨show (0 : ℝ) ≤ π / 2 by linarith, show π / 2 < π by linarith⟩,
    fun _ => ⟨show (0 : ℝ) ≤ π / 2 by linarith, show π / 2 < π by linarith⟩⟩, ?_,
    fun _ => show π / 2 ≤ 5 * π / 6 by linarith⟩
  simp only [totalAngle, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- 见证：`pairF_le_hFun` 的前提可满足（$x=5\pi/6$、$y=\pi/3$、$t=\pi/6$）。 -/
theorem pairF_le_hFun_witness :
    (0 : ℝ) ≤ 5 * π / 6 ∧ 5 * π / 6 ≤ 5 * π / 6 ∧ (0 : ℝ) ≤ π / 3 ∧ π / 3 ≤ 5 * π / 6 ∧
      (0 : ℝ) < π / 6 ∧ 5 * π / 6 + π / 3 = π + π / 6 := by
  have hpi := Real.pi_pos
  exact ⟨by linarith, le_refl _, by linarith, by linarith, by linarith, by ring⟩

end LinearVolumeBound
