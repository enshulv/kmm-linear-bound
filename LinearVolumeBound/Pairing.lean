module

public import LinearVolumeBound.LobachevskyBounds

/-!
# 八角函数 Φ、配对函数 f 与单变量函数 g

原稿第 3 节式 (3.2) 把 6j 符号每一项的大小化成八角函数
$$\Phi = \sum_{i=1}^4 \Lambda(x_i) + \sum_{j=1}^4 \Lambda(y_j) - \frac12 \sum_{i,j=1}^4 \Lambda(x_i + y_j),$$
八个角 $x_i, y_j$ 都已模 π 归约到 $[0, \pi)$，总角 $S = \sum x_i + \sum y_j$ 是 π 的整数倍。
第 3 节随后定义配对函数 $f(s,t) = \Lambda(s) + \Lambda(t) - 2\Lambda(s+t)$，并指出 $\Phi = \frac14\sum_{i,j} f(x_i, y_j)$。

第 4 节（第 280 至 290 行）的匹配法：把 16 个配对分成 4 个完美匹配（第 $k$ 个取 $j \equiv i + k \pmod 4$），
$\Phi$ 是 4 个匹配和的算术平均；每个配对按角和 $w = x + y$ 压到单变量函数之下：
$w \le \pi$ 时 $f \le g(w) = 2\Lambda(w/2) - 2\Lambda(w)$，$w = \pi + t$ 时 $f \le -\Lambda(t)$。
第 4' 节（第 344 行）另用倍角公式证 $-\Lambda(w) \le g(w)$。

本文件只做这些定义、恒等式与单变量估计；$\sum g(w_i)$ 的曲率比较在下一个文件。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Finset

/-! ### 定义 -/

/-- 配对函数 $f(s,t) = \Lambda(s) + \Lambda(t) - 2\Lambda(s+t)$（原稿第 3 节，式 (3.2) 之后）。 -/
noncomputable def pairF (s t : ℝ) : ℝ :=
  lobachevsky s + lobachevsky t - 2 * lobachevsky (s + t)

/-- 八角函数 Φ（原稿式 (3.2)）。`x` 是四个 $x_i$，`y` 是四个 $y_j$。 -/
noncomputable def octaPhi (x y : Fin 4 → ℝ) : ℝ :=
  ∑ i, lobachevsky (x i) + ∑ j, lobachevsky (y j) - 1 / 2 * ∑ i, ∑ j, lobachevsky (x i + y j)

/-- 第 `k` 个完美匹配的和：$\sum_i f(x_i, y_{i+k})$，下标模 4（原稿第 4 节第 280 行）。 -/
noncomputable def matchingSum (x y : Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  ∑ i, pairF (x i) (y (i + k))

/-- 单变量函数 $g(w) = 2\Lambda(w/2) - 2\Lambda(w)$（原稿第 4 节第 282 行）。 -/
noncomputable def gFun (w : ℝ) : ℝ :=
  2 * lobachevsky (w / 2) - 2 * lobachevsky w

/-! ### 辅助引理（本模块内部） -/

/-- 本模块内部：$0 < \sin a \le \sin b$ 时，$\log\lvert 2\sin a\rvert \le \log\lvert 2\sin b\rvert$。 -/
private theorem log_abs_two_sin_le_of_sin_le {a b : ℝ} (ha : 0 < Real.sin a)
    (hab : Real.sin a ≤ Real.sin b) :
    Real.log |2 * Real.sin a| ≤ Real.log |2 * Real.sin b| := by
  rw [abs_of_pos (show (0 : ℝ) < 2 * Real.sin a by linarith),
    abs_of_pos (show (0 : ℝ) < 2 * Real.sin b by linarith)]
  exact Real.log_le_log (by linarith) (by linarith)

/-- 本模块内部：$\sin(w-x)-\sin x = 2\sin(w/2-x)\cos(w/2)$。 -/
private theorem sin_sub_sin_eq_half (w x : ℝ) :
    Real.sin (w - x) - Real.sin x = 2 * Real.sin (w / 2 - x) * Real.cos (w / 2) := by
  have h1 : (w - x - x) / 2 = w / 2 - x := by ring
  have h2 : (w - x + x) / 2 = w / 2 := by ring
  rw [Real.sin_sub_sin, h1, h2]

/-- 本模块内部：$\sin(w/2-x)\cos(w/2)\ge 0$ 时，$\sin x\le\sin(w-x)$。 -/
private theorem sin_le_sin_of_mul_nonneg {w x : ℝ}
    (h : 0 ≤ Real.sin (w / 2 - x) * Real.cos (w / 2)) :
    Real.sin x ≤ Real.sin (w - x) := by
  have := sin_sub_sin_eq_half w x
  linarith

/-- 本模块内部：$\sin(w/2-x)\cos(w/2)\le 0$ 时，$\sin(w-x)\le\sin x$。 -/
private theorem sin_sub_le_sin_of_mul_nonpos {w x : ℝ}
    (h : Real.sin (w / 2 - x) * Real.cos (w / 2) ≤ 0) :
    Real.sin (w - x) ≤ Real.sin x := by
  have := sin_sub_sin_eq_half w x
  linarith

/-- 本模块内部：$\varphi(t) = \Lambda(t) + \Lambda(w-t)$ 在 $\sin t\ne 0$、$\sin(w-t)\ne 0$ 处的导数。 -/
private theorem hasDerivAt_pairSum {w x : ℝ} (hx : Real.sin x ≠ 0) (hwx : Real.sin (w - x) ≠ 0) :
    HasDerivAt (fun t => lobachevsky t + lobachevsky (w - t))
      (-Real.log |2 * Real.sin x| + Real.log |2 * Real.sin (w - x)|) x := by
  have h2 : HasDerivAt (fun t => lobachevsky (w - t)) (Real.log |2 * Real.sin (w - x)|) x := by
    exact ((hasDerivAt_lobachevsky hwx).comp x ((hasDerivAt_id x).const_sub w)).congr_deriv
      (by ring)
  exact (hasDerivAt_lobachevsky hx).add h2

/-- 本模块内部：$\varphi(t) = \Lambda(t) + \Lambda(w-t)$ 连续。 -/
private theorem continuous_pairSum (w : ℝ) :
    Continuous (fun t => lobachevsky t + lobachevsky (w - t)) :=
  continuous_lobachevsky.add (continuous_lobachevsky.comp (continuous_const.sub continuous_id))

/-- 本模块内部：区间内每点 $0<\sin x$、$0<\sin(w-x)$，且 $\sin x\le\sin(w-x)$ 时，$\varphi$ 单调不减。 -/
private theorem pairSum_monotoneOn {w : ℝ} {D : Set ℝ} (hD : Convex ℝ D)
    (hpos : ∀ x ∈ interior D, 0 < Real.sin x ∧ 0 < Real.sin (w - x))
    (hsign : ∀ x ∈ interior D, Real.sin x ≤ Real.sin (w - x)) :
    MonotoneOn (fun t => lobachevsky t + lobachevsky (w - t)) D := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg hD (continuous_pairSum w).continuousOn
    (f' := fun x => -Real.log |2 * Real.sin x| + Real.log |2 * Real.sin (w - x)|) ?_ ?_
  · intro x hx
    obtain ⟨h1, h2⟩ := hpos x hx
    exact (hasDerivAt_pairSum h1.ne' h2.ne').hasDerivWithinAt
  · intro x hx
    obtain ⟨h1, _⟩ := hpos x hx
    have := log_abs_two_sin_le_of_sin_le h1 (hsign x hx)
    show 0 ≤ -Real.log |2 * Real.sin x| + Real.log |2 * Real.sin (w - x)|
    linarith

/-- 本模块内部：区间内每点 $0<\sin x$、$0<\sin(w-x)$，且 $\sin(w-x)\le\sin x$ 时，$\varphi$ 单调不增。 -/
private theorem pairSum_antitoneOn {w : ℝ} {D : Set ℝ} (hD : Convex ℝ D)
    (hpos : ∀ x ∈ interior D, 0 < Real.sin x ∧ 0 < Real.sin (w - x))
    (hsign : ∀ x ∈ interior D, Real.sin (w - x) ≤ Real.sin x) :
    AntitoneOn (fun t => lobachevsky t + lobachevsky (w - t)) D := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos hD (continuous_pairSum w).continuousOn
    (f' := fun x => -Real.log |2 * Real.sin x| + Real.log |2 * Real.sin (w - x)|) ?_ ?_
  · intro x hx
    obtain ⟨h1, h2⟩ := hpos x hx
    exact (hasDerivAt_pairSum h1.ne' h2.ne').hasDerivWithinAt
  · intro x hx
    obtain ⟨_, h2⟩ := hpos x hx
    have := log_abs_two_sin_le_of_sin_le h2 (hsign x hx)
    show -Real.log |2 * Real.sin x| + Real.log |2 * Real.sin (w - x)| ≤ 0
    linarith

/-- 本模块内部：$\pi\le w\le 2\pi$ 时，$\varphi(x)=\Lambda(x)+\Lambda(w-x)$ 在 $x\in[w-\pi,\pi]$ 上不超过 $\Lambda(w-\pi)$。 -/
private theorem pairSum_le_of_range {w x : ℝ} (hw1 : π ≤ w) (hw2 : w ≤ 2 * π)
    (hx1 : w - π ≤ x) (hx2 : x ≤ π) :
    lobachevsky x + lobachevsky (w - x) ≤ lobachevsky (w - π) := by
  have hA : AntitoneOn (fun t => lobachevsky t + lobachevsky (w - t))
      (Set.Icc (w - π) (w / 2)) := by
    refine pairSum_antitoneOn (convex_Icc _ _) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨h0, h1⟩ := ht
      exact ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]),
        Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith)⟩
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨h0, h1⟩ := ht
      apply sin_sub_le_sin_of_mul_nonpos
      have hs : 0 < Real.sin (w / 2 - t) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
      have hc : Real.cos (w / 2) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith)
      nlinarith
  have hM : MonotoneOn (fun t => lobachevsky t + lobachevsky (w - t))
      (Set.Icc (w / 2) π) := by
    refine pairSum_monotoneOn (convex_Icc _ _) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨h0, h1⟩ := ht
      exact ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) h1,
        Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith)⟩
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨h0, h1⟩ := ht
      apply sin_le_sin_of_mul_nonneg
      have hs : Real.sin (w / 2 - t) < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [Real.pi_pos])
      have hc : Real.cos (w / 2) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith)
      nlinarith
  have e : w - (w - π) = π := by ring
  by_cases hxh : x ≤ w / 2
  · have h := hA ⟨le_rfl, by linarith⟩ ⟨hx1, hxh⟩ hx1
    simp only [e, lobachevsky_pi, add_zero] at h
    exact h
  · rw [not_le] at hxh
    have h := hM ⟨hxh.le, hx2⟩ ⟨by linarith, le_rfl⟩ hx2
    simp only [lobachevsky_pi, zero_add] at h
    exact h

/-- 本模块内部：$g$ 连续。 -/
private theorem continuous_gFun : Continuous gFun := by
  unfold gFun
  exact ((continuous_lobachevsky.comp (continuous_id.div_const 2)).const_mul 2).sub
    (continuous_lobachevsky.const_mul 2)

/-! ### 恒等式 -/

/-- $\Phi = \frac14\sum_{i,j} f(x_i, y_j)$（原稿第 3 节）。 -/
theorem octaPhi_eq_sum_pairF (x y : Fin 4 → ℝ) :
    octaPhi x y = 1 / 4 * ∑ i, ∑ j, pairF (x i) (y j) := by
  have hX : ∑ i : Fin 4, ∑ _j : Fin 4, lobachevsky (x i) = 4 * ∑ i, lobachevsky (x i) := by
    simp [← Finset.mul_sum]
  have hY : ∑ _i : Fin 4, ∑ j : Fin 4, lobachevsky (y j) = 4 * ∑ j, lobachevsky (y j) := by
    simp
  have hS : ∑ i : Fin 4, ∑ j : Fin 4, 2 * lobachevsky (x i + y j) =
      2 * ∑ i : Fin 4, ∑ j : Fin 4, lobachevsky (x i + y j) := by
    simp [← Finset.mul_sum]
  unfold octaPhi pairF
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hS, hX, hY]
  ring

/-- Φ 是四个匹配和的算术平均（原稿第 4 节第 280 行）。 -/
theorem octaPhi_eq_avg_matchingSum (x y : Fin 4 → ℝ) :
    octaPhi x y = 1 / 4 * ∑ k, matchingSum x y k := by
  have hre : ∀ i : Fin 4, ∑ k : Fin 4, pairF (x i) (y (i + k)) =
      ∑ j : Fin 4, pairF (x i) (y j) :=
    fun i => Equiv.sum_comp (Equiv.addLeft i) (fun j => pairF (x i) (y j))
  have hswap : ∑ i : Fin 4, ∑ j : Fin 4, pairF (x i) (y j) =
      ∑ k : Fin 4, ∑ i : Fin 4, pairF (x i) (y (i + k)) := by
    calc ∑ i : Fin 4, ∑ j : Fin 4, pairF (x i) (y j)
        = ∑ i : Fin 4, ∑ k : Fin 4, pairF (x i) (y (i + k)) :=
          Finset.sum_congr rfl (fun i _ => (hre i).symm)
      _ = ∑ k : Fin 4, ∑ i : Fin 4, pairF (x i) (y (i + k)) := Finset.sum_comm
  rw [octaPhi_eq_sum_pairF, hswap]
  rfl

/-- 推论：Φ 不超过四个匹配和中的最大者。只要每个匹配和都小于某个界，Φ 也小于它。 -/
theorem octaPhi_lt_of_matchingSum_lt (x y : Fin 4 → ℝ) (c : ℝ)
    (h : ∀ k, matchingSum x y k < c) : octaPhi x y < c := by
  rw [octaPhi_eq_avg_matchingSum]
  have hs : ∑ k, matchingSum x y k < ∑ _k : Fin 4, c :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun k _ => h k)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hs
  linarith

/-! ### 单个配对的上界 -/

/-- 角和 $w = x + y \le \pi$ 时，$f(x,y) \le g(w)$，在中点 $x = y = w/2$ 取到（原稿第 4 节第 282 行）。 -/
theorem pairF_le_gFun {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ π) :
    pairF x y ≤ gFun (x + y) := by
  have hmid : lobachevsky x + lobachevsky (x + y - x) ≤
      lobachevsky ((x + y) / 2) + lobachevsky (x + y - (x + y) / 2) := by
    rcases le_total x ((x + y) / 2) with hxh | hxh
    · have hM : MonotoneOn (fun t => lobachevsky t + lobachevsky (x + y - t))
          (Set.Icc 0 ((x + y) / 2)) := by
        refine pairSum_monotoneOn (convex_Icc _ _) ?_ ?_
        · intro t ht
          rw [interior_Icc] at ht
          obtain ⟨h0, h1⟩ := ht
          exact ⟨Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos]),
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩
        · intro t ht
          rw [interior_Icc] at ht
          obtain ⟨h0, h1⟩ := ht
          apply sin_le_sin_of_mul_nonneg
          have hs : 0 < Real.sin ((x + y) / 2 - t) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
          have hc : 0 ≤ Real.cos ((x + y) / 2) :=
            Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith)
          exact mul_nonneg hs.le hc
      exact hM ⟨hx, hxh⟩ ⟨by linarith, le_rfl⟩ hxh
    · have hA : AntitoneOn (fun t => lobachevsky t + lobachevsky (x + y - t))
          (Set.Icc ((x + y) / 2) (x + y)) := by
        refine pairSum_antitoneOn (convex_Icc _ _) ?_ ?_
        · intro t ht
          rw [interior_Icc] at ht
          obtain ⟨h0, h1⟩ := ht
          exact ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]),
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩
        · intro t ht
          rw [interior_Icc] at ht
          obtain ⟨h0, h1⟩ := ht
          apply sin_sub_le_sin_of_mul_nonpos
          have hs : Real.sin ((x + y) / 2 - t) < 0 :=
            Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [Real.pi_pos])
          have hc : 0 ≤ Real.cos ((x + y) / 2) :=
            Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith)
          nlinarith
      exact hA ⟨le_rfl, by linarith⟩ ⟨hxh, by linarith⟩ hxh
  have e1 : x + y - x = y := by ring
  have e2 : x + y - (x + y) / 2 = (x + y) / 2 := by ring
  rw [e1, e2] at hmid
  unfold pairF gFun
  linarith

/-- 本模块内部：角和 $x + y = \pi+t$ 且 $t\ge 0$ 时，$f(x,y)\le -\Lambda(t)$。 -/
private theorem pairF_le_neg_lobachevsky_of_nonneg {x y t : ℝ} (hx1 : x ≤ π)
    (hy1 : y ≤ π) (ht0 : 0 ≤ t) (ht : x + y = π + t) :
    pairF x y ≤ -lobachevsky t := by
  have hmid := pairSum_le_of_range (w := x + y) (x := x) (by linarith) (by linarith)
    (by linarith) hx1
  have e1 : x + y - x = y := by ring
  have e2 : x + y - π = t := by linarith
  rw [e1, e2] at hmid
  have hper : lobachevsky (x + y) = lobachevsky t := by
    rw [ht, add_comm, lobachevsky_add_pi]
  unfold pairF
  linarith

/-- 角和 $x + y = \pi + t$（$x, y \in [0, \pi]$，$t \ge 0$）时，$f(x,y) \le -\Lambda(t)$，在端点取到
（原稿第 4 节第 282 行「当 $w = \pi + t$（$0 \le t \le \pi$）时」；$t \le \pi$ 由 $x, y \le \pi$ 推出）。
前提可满足，例如 $x = y = \pi$、$t = \pi$。 -/
theorem pairF_le_neg_lobachevsky {x y t : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ π) (hy0 : 0 ≤ y) (hy1 : y ≤ π)
    (ht0 : 0 ≤ t) (ht : x + y = π + t) : pairF x y ≤ -lobachevsky t := by
  exact pairF_le_neg_lobachevsky_of_nonneg hx1 hy1 ht0 ht

/-- $0 \le w \le \pi$ 时 $-\Lambda(w) \le g(w)$（原稿第 4' 节第 344 行，由倍角公式）。 -/
theorem neg_lobachevsky_le_gFun {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ π) :
    -lobachevsky w ≤ gFun w := by
  have h2 := lobachevsky_two_mul (w / 2)
  have e1 : 2 * (w / 2) = w := by ring
  rw [e1] at h2
  have h3 := lobachevsky_add_pi (-((π - w) / 2))
  have h4 := lobachevsky_neg ((π - w) / 2)
  have e2 : -((π - w) / 2) + π = w / 2 + π / 2 := by ring
  rw [e2, h4] at h3
  have hu := lobachevsky_nonneg (t := (π - w) / 2) (by linarith) (by linarith)
  unfold gFun
  linarith

/-! ### g 的性质 -/

theorem gFun_zero : gFun 0 = 0 := by
  unfold gFun
  simp [lobachevsky_zero]

theorem gFun_pi : gFun π = 0 := by
  unfold gFun
  rw [lobachevsky_pi_div_two, lobachevsky_pi]
  ring

/-- $g$ 的导数 $g'(w) = \log(8\sin(w/2)\cos^2(w/2))$，在 $0 < w < \pi$ 处成立（原稿第 4 节第 287 行）。
前提可满足，例如 $w = \pi/2$。 -/
theorem hasDerivAt_gFun {w : ℝ} (h0 : 0 < w) (h1 : w < π) :
    HasDerivAt gFun (Real.log (8 * Real.sin (w / 2) * Real.cos (w / 2) ^ 2)) w := by
  have hs : 0 < Real.sin (w / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < Real.cos (w / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsw : 0 < Real.sin w := Real.sin_pos_of_pos_of_lt_pi h0 h1
  have hA : HasDerivAt (fun v => lobachevsky (v / 2))
      (-Real.log |2 * Real.sin (w / 2)| * (1 / 2)) w := by
    have h := (hasDerivAt_lobachevsky hs.ne').comp w ((hasDerivAt_id w).div_const 2)
    refine h.congr_deriv ?_
    ring
  have hD := (hA.const_mul 2).sub ((hasDerivAt_lobachevsky hsw.ne').const_mul 2)
  unfold gFun
  refine hD.congr_deriv ?_
  have hsw' : Real.sin w = 2 * Real.sin (w / 2) * Real.cos (w / 2) := by
    rw [← Real.sin_two_mul]
    congr 1
    ring
  have hs2 : |2 * Real.sin (w / 2)| = 2 * Real.sin (w / 2) := abs_of_pos (by linarith)
  have hq : 0 < 2 * (2 * Real.sin (w / 2) * Real.cos (w / 2)) := by
    have := mul_pos hs hc
    linarith
  have hsw2 : |2 * Real.sin w| = 2 * Real.sin w := abs_of_pos (by linarith)
  rw [hs2, hsw2, hsw']
  have key : Real.log (8 * Real.sin (w / 2) * Real.cos (w / 2) ^ 2) =
      2 * Real.log (2 * (2 * Real.sin (w / 2) * Real.cos (w / 2))) -
        Real.log (2 * Real.sin (w / 2)) := by
    rw [show 8 * Real.sin (w / 2) * Real.cos (w / 2) ^ 2 =
        (2 * (2 * Real.sin (w / 2) * Real.cos (w / 2))) ^ 2 / (2 * Real.sin (w / 2)) by
      field_simp
      ring]
    rw [Real.log_div (pow_pos hq 2).ne' (by linarith : (0 : ℝ) < 2 * Real.sin (w / 2)).ne',
      Real.log_pow]
    push_cast
    ring
  rw [key]
  ring

/-- 本模块内部：$0<w<\pi$ 时 $g'(w)\le 17/15$（原稿第 4 节第 314 行）。 -/
private theorem log_gDeriv_le {w : ℝ} (h0 : 0 < w) (h1 : w < π) :
    Real.log (8 * Real.sin (w / 2) * Real.cos (w / 2) ^ 2) ≤ 17 / 15 := by
  have hs : 0 < Real.sin (w / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < Real.cos (w / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hpos : 0 < 8 * Real.sin (w / 2) * Real.cos (w / 2) ^ 2 :=
    mul_pos (mul_pos (by norm_num) hs) (pow_pos hc 2)
  rw [Real.log_le_iff_le_exp hpos]
  have hsq := Real.sin_sq_add_cos_sq (w / 2)
  have hs1 : Real.sin (w / 2) ≤ 1 := Real.sin_le_one _
  have hpoly : 8 * Real.sin (w / 2) * Real.cos (w / 2) ^ 2 ≤ 31 / 10 := by
    have hc2 : Real.cos (w / 2) ^ 2 = 1 - Real.sin (w / 2) ^ 2 := by linarith
    rw [hc2]
    nlinarith [mul_nonneg (sq_nonneg (Real.sin (w / 2) - 577 / 1000))
      (show (0 : ℝ) ≤ 8 * Real.sin (w / 2) + 16 * (577 / 1000) by linarith)]
  have hexp := Real.sum_le_exp_of_nonneg (x := 17 / 15) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
  linarith

/-- $g(w) \le \frac{17}{15} w$（原稿第 4 节第 314 行，由 $g' \le \log(16/(3\sqrt3)) < 17/15$）。 -/
theorem gFun_le_mul {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ π) : gFun w ≤ 17 / 15 * w := by
  have hcont : Continuous (fun v => 17 / 15 * v - gFun v) :=
    (continuous_const.mul continuous_id).sub continuous_gFun
  have hmono : MonotoneOn (fun v => 17 / 15 * v - gFun v) (Set.Icc 0 π) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 π) hcont.continuousOn
      (f' := fun v => 17 / 15 * 1 - Real.log (8 * Real.sin (v / 2) * Real.cos (v / 2) ^ 2)) ?_ ?_
    · intro v hv
      rw [interior_Icc] at hv
      exact (((hasDerivAt_id v).const_mul (17 / 15)).sub
        (hasDerivAt_gFun hv.1 hv.2)).hasDerivWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      have := log_gDeriv_le hv.1 hv.2
      show 0 ≤ 17 / 15 * 1 - Real.log (8 * Real.sin (v / 2) * Real.cos (v / 2) ^ 2)
      linarith
  have hz : gFun 0 = 0 := gFun_zero
  have := hmono ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0, h1⟩ h0
  simp only [mul_zero, hz, sub_zero] at this
  linarith

/-- 本模块内部：$\pi < 3927/1250$（$\pi$ 的有理上界）。 -/
private theorem pi_lt_bound : π < 3927 / 1250 := by
  have h := Real.pi_lt_d4
  norm_num at h
  linarith

/-- 本模块内部：$\sqrt2$ 的有理界。 -/
private theorem sqrt_two_bounds : (14142 / 10000 : ℝ) < Real.sqrt 2 ∧
    Real.sqrt 2 < 14143 / 10000 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

/-- 本模块内部：$\cos^2 v = 1-\sin^2 v$。 -/
private theorem cos_sq_eq_one_sub_sin_sq (v : ℝ) : Real.cos v ^ 2 = 1 - Real.sin v ^ 2 := by
  linarith [Real.sin_sq_add_cos_sq v]

/-- 本模块内部：$\sin^2(3\pi/8) = (2+\sqrt2)/4$。 -/
private theorem sin_three_pi_div_eight_sq :
    Real.sin (3 * π / 8) ^ 2 = (2 + Real.sqrt 2) / 4 := by
  have hc3 : Real.sin (3 * π / 8) = Real.cos (π / 8) := by
    rw [show 3 * π / 8 = π / 2 - π / 8 by ring, Real.sin_pi_div_two_sub]
  have hc8 : Real.cos (π / 8) ^ 2 = (2 + Real.sqrt 2) / 4 := by
    rw [Real.cos_sq, show 2 * (π / 8) = π / 4 by ring, Real.cos_pi_div_four]
    ring
  rw [hc3]
  exact hc8

/-- 本模块内部：$\sin(3\pi/8)$ 的有理界：$0.9238 \le \sin(3\pi/8) \le 0.9239$。 -/
private theorem sin_three_pi_div_eight_bounds :
    (9238 / 10000 : ℝ) ≤ Real.sin (3 * π / 8) ∧ Real.sin (3 * π / 8) ≤ 9239 / 10000 := by
  have hsq := sin_three_pi_div_eight_sq
  obtain ⟨hr1, hr2⟩ := sqrt_two_bounds
  have hnn : 0 ≤ Real.sin (3 * π / 8) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  constructor <;> nlinarith

/-- 本模块内部：$P(c) = 8c(1-c^2)$ 在 $c = \sin(3\pi/8)$ 处的界：$1 \le P(c) \le 1.0825$。 -/
private theorem P_sin_three_pi_div_eight_bounds :
    1 ≤ 8 * Real.sin (3 * π / 8) * (1 - Real.sin (3 * π / 8) ^ 2) ∧
      8 * Real.sin (3 * π / 8) * (1 - Real.sin (3 * π / 8) ^ 2) ≤ 10825 / 10000 := by
  obtain ⟨hc1, hc2⟩ := sin_three_pi_div_eight_bounds
  obtain ⟨hr1, hr2⟩ := sqrt_two_bounds
  have hP : 8 * Real.sin (3 * π / 8) * (1 - Real.sin (3 * π / 8) ^ 2) =
      2 * Real.sin (3 * π / 8) * (2 - Real.sqrt 2) := by
    rw [sin_three_pi_div_eight_sq]
    ring
  rw [hP]
  constructor
  · have h := mul_le_mul hc1 (show (5857 / 10000 : ℝ) ≤ 2 - Real.sqrt 2 by linarith)
      (by norm_num) (by linarith)
    nlinarith
  · have h := mul_le_mul hc2 (show 2 - Real.sqrt 2 ≤ (5858 / 10000 : ℝ) by linarith)
      (by linarith) (by norm_num)
    nlinarith

/-- 本模块内部：$\log P(\sin(3\pi/8))$ 落在 $[0, 17/200]$。 -/
private theorem s0_bounds_aux :
    0 ≤ Real.log (8 * Real.sin (3 * π / 8) * (1 - Real.sin (3 * π / 8) ^ 2)) ∧
      Real.log (8 * Real.sin (3 * π / 8) * (1 - Real.sin (3 * π / 8) ^ 2)) ≤ 17 / 200 := by
  obtain ⟨hP1, hP2⟩ := P_sin_three_pi_div_eight_bounds
  refine ⟨Real.log_nonneg hP1, ?_⟩
  rw [Real.log_le_iff_le_exp (by linarith)]
  have hexp := Real.sum_le_exp_of_nonneg (x := 17 / 200) (by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
  linarith

/-- 本模块内部：多项式比较，$c\ge 0.9238$、$0.7\le s\le c$ 时 $8c(1-c^2)\le 8s(1-s^2)$。 -/
private theorem poly_P_mono_dec {c s : ℝ} (hc : (9238 / 10000 : ℝ) ≤ c) (hs7 : (7 / 10 : ℝ) ≤ s)
    (hsc : s ≤ c) : 8 * c * (1 - c ^ 2) ≤ 8 * s * (1 - s ^ 2) := by
  have hQ : 0 ≤ s ^ 2 + s * c + c ^ 2 - 1 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hs7) (sub_nonneg.2 hc),
      mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 hc),
      mul_nonneg (sub_nonneg.2 hs7) (sub_nonneg.2 hs7)]
  nlinarith [mul_nonneg (sub_nonneg.2 hsc) hQ]

/-- 本模块内部：多项式比较，$c\ge 0.9238$、$c\le s$ 时 $8s(1-s^2)\le 8c(1-c^2)$。 -/
private theorem poly_P_mono_inc {c s : ℝ} (hc : (9238 / 10000 : ℝ) ≤ c) (hcs : c ≤ s) :
    8 * s * (1 - s ^ 2) ≤ 8 * c * (1 - c ^ 2) := by
  have hQ : 0 ≤ s ^ 2 + s * c + c ^ 2 - 1 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 hc),
      mul_nonneg (sub_nonneg.2 hcs) (sub_nonneg.2 hc),
      mul_nonneg (sub_nonneg.2 hcs) (sub_nonneg.2 hcs)]
  nlinarith [mul_nonneg (sub_nonneg.2 hcs) hQ]

/-- 本模块内部：$0.94\le s\le 1$ 时 $8s(1-s^2)\le 1$。 -/
private theorem poly_high_le_one {s : ℝ} (h0 : (94 / 100 : ℝ) ≤ s) :
    8 * s * (1 - s ^ 2) ≤ 1 := by
  nlinarith [mul_nonneg (sub_nonneg.2 h0)
    (show (0 : ℝ) ≤ s ^ 2 + 94 / 100 * s - 1164 / 10000 by nlinarith)]

/-- 本模块内部：$\pi/2<v<3\pi/4$ 时 $\log P(\sin(3\pi/8))\le\log(8\sin(v/2)\cos^2(v/2))$。 -/
private theorem logP_mid_ge :
    ∀ v : ℝ, π / 2 < v → v < 3 * π / 4 →
      Real.log (8 * Real.sin (3 * π / 8) * (1 - Real.sin (3 * π / 8) ^ 2)) ≤
        Real.log (8 * Real.sin (v / 2) * Real.cos (v / 2) ^ 2) := by
  intro v h0 h1
  obtain ⟨hc1, _⟩ := sin_three_pi_div_eight_bounds
  obtain ⟨hP1, _⟩ := P_sin_three_pi_div_eight_bounds
  obtain ⟨hr1, _⟩ := sqrt_two_bounds
  have hpi := Real.pi_pos
  have hsc : Real.sin (v / 2) ≤ Real.sin (3 * π / 8) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hs7 : (7 / 10 : ℝ) ≤ Real.sin (v / 2) := by
    have h := Real.sin_le_sin_of_le_of_le_pi_div_two (x := π / 4) (y := v / 2)
      (by linarith) (by linarith) (by linarith)
    rw [Real.sin_pi_div_four] at h
    linarith
  rw [cos_sq_eq_one_sub_sin_sq]
  exact Real.log_le_log (by linarith) (poly_P_mono_dec hc1 hs7 hsc)

/-- 本模块内部：$3\pi/4<v<\pi$ 时 $\log(8\sin(v/2)\cos^2(v/2))\le\log P(\sin(3\pi/8))$。 -/
private theorem logP_high_le_s0 :
    ∀ v : ℝ, 3 * π / 4 < v → v < π →
      Real.log (8 * Real.sin (v / 2) * Real.cos (v / 2) ^ 2) ≤
        Real.log (8 * Real.sin (3 * π / 8) * (1 - Real.sin (3 * π / 8) ^ 2)) := by
  intro v h0 h1
  obtain ⟨hc1, _⟩ := sin_three_pi_div_eight_bounds
  obtain ⟨hP1, _⟩ := P_sin_three_pi_div_eight_bounds
  have hpi := Real.pi_pos
  have hcs : Real.sin (3 * π / 8) ≤ Real.sin (v / 2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hcos : 0 < Real.cos (v / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos2 : 0 < 1 - Real.sin (v / 2) ^ 2 := by
    have := pow_pos hcos 2
    linarith [cos_sq_eq_one_sub_sin_sq (v / 2)]
  have hs0 : 0 < Real.sin (v / 2) := by
    have := Real.sin_pos_of_pos_of_lt_pi (by linarith : (0 : ℝ) < v / 2) (by linarith)
    exact this
  rw [cos_sq_eq_one_sub_sin_sq]
  exact Real.log_le_log (mul_pos (mul_pos (by norm_num) hs0) hcos2)
    (poly_P_mono_inc hc1 hcs)

/-- 本模块内部：$5\pi/6<v<\pi$ 时 $\log(8\sin(v/2)\cos^2(v/2))\le 0$。 -/
private theorem logP_top_le_zero :
    ∀ v : ℝ, 5 * π / 6 < v → v < π →
      Real.log (8 * Real.sin (v / 2) * Real.cos (v / 2) ^ 2) ≤ 0 := by
  intro v h0 h1
  have hpi := Real.pi_pos
  have hπ := pi_lt_bound
  have hθ : Real.sin (v / 2) = Real.cos (π / 2 - v / 2) := (Real.cos_pi_div_two_sub _).symm
  have hcb : 1 - (π / 2 - v / 2) ^ 2 / 2 ≤ Real.cos (π / 2 - v / 2) :=
    Real.one_sub_sq_div_two_le_cos
  have hθ0 : 0 ≤ π / 2 - v / 2 := by linarith
  have hθ1 : π / 2 - v / 2 ≤ 3927 / 15000 := by linarith
  have hsq : (π / 2 - v / 2) ^ 2 ≤ (3927 / 15000) ^ 2 := by nlinarith
  have hs94 : (94 / 100 : ℝ) ≤ Real.sin (v / 2) := by
    rw [hθ]
    norm_num at hsq ⊢
    linarith
  have hcos : 0 < Real.cos (v / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos2 : 0 < 1 - Real.sin (v / 2) ^ 2 := by
    have := pow_pos hcos 2
    linarith [cos_sq_eq_one_sub_sin_sq (v / 2)]
  have hP0 : 0 ≤ 8 * Real.sin (v / 2) * (1 - Real.sin (v / 2) ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hcos2.le
  rw [cos_sq_eq_one_sub_sin_sq]
  exact Real.log_nonpos hP0 (poly_high_le_one hs94)

/-- 本模块内部：$\pi/2\le w\le\pi$ 时 $g(w)\le g(3\pi/4)+s_0\pi/12$，其中 $s_0$ 为 $g$ 在 $3\pi/4$ 处的斜率的上界。
要求 $s_0\ge0$，且 $[\pi/2,3\pi/4]$ 上 $\log(8\sin\cos^2)\ge s_0$、$[3\pi/4,\pi]$ 上 $\le s_0$。 -/
private theorem gFun_le_of_slope (s0 : ℝ) (hs0 : 0 ≤ s0)
    (hl : ∀ v : ℝ, π / 2 < v → v < 3 * π / 4 →
      s0 ≤ Real.log (8 * Real.sin (v / 2) * Real.cos (v / 2) ^ 2))
    (hh : ∀ v : ℝ, 3 * π / 4 < v → v < π →
      Real.log (8 * Real.sin (v / 2) * Real.cos (v / 2) ^ 2) ≤ s0)
    {w : ℝ} (hw1 : π / 2 ≤ w) (hw2 : w ≤ π) :
    gFun w ≤ gFun (3 * π / 4) + s0 * (π / 12) := by
  have hpi := Real.pi_pos
  have hM1 : MonotoneOn (fun v => gFun v - s0 * v) (Set.Icc (π / 2) (3 * π / 4)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (continuous_gFun.sub (continuous_const.mul continuous_id)).continuousOn
      (f' := fun v => Real.log (8 * Real.sin (v / 2) * Real.cos (v / 2) ^ 2) - s0 * 1) ?_ ?_
    · intro v hv
      rw [interior_Icc] at hv
      exact ((hasDerivAt_gFun (by linarith [hv.1]) (by linarith [hv.2])).sub
        ((hasDerivAt_id v).const_mul s0)).hasDerivWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      have := hl v hv.1 hv.2
      show 0 ≤ Real.log (8 * Real.sin (v / 2) * Real.cos (v / 2) ^ 2) - s0 * 1
      linarith
  have hM2 : AntitoneOn (fun v => gFun v - s0 * v) (Set.Icc (3 * π / 4) (5 * π / 6)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (continuous_gFun.sub (continuous_const.mul continuous_id)).continuousOn
      (f' := fun v => Real.log (8 * Real.sin (v / 2) * Real.cos (v / 2) ^ 2) - s0 * 1) ?_ ?_
    · intro v hv
      rw [interior_Icc] at hv
      exact ((hasDerivAt_gFun (by linarith [hv.1]) (by linarith [hv.2])).sub
        ((hasDerivAt_id v).const_mul s0)).hasDerivWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      have := hh v hv.1 (by linarith [hv.2])
      show Real.log (8 * Real.sin (v / 2) * Real.cos (v / 2) ^ 2) - s0 * 1 ≤ 0
      linarith
  have hM3 : AntitoneOn gFun (Set.Icc (5 * π / 6) π) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) continuous_gFun.continuousOn
      (f' := fun v => Real.log (8 * Real.sin (v / 2) * Real.cos (v / 2) ^ 2)) ?_ ?_
    · intro v hv
      rw [interior_Icc] at hv
      exact (hasDerivAt_gFun (by linarith [hv.1]) hv.2).hasDerivWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      exact logP_top_le_zero v hv.1 hv.2
  have key : ∀ v : ℝ, π / 2 ≤ v → v ≤ 5 * π / 6 →
      gFun v ≤ gFun (3 * π / 4) + s0 * (π / 12) := by
    intro v hv1 hv2
    have hk : gFun v - s0 * v ≤ gFun (3 * π / 4) - s0 * (3 * π / 4) := by
      rcases le_total v (3 * π / 4) with h | h
      · exact hM1 ⟨hv1, h⟩ ⟨by linarith, le_rfl⟩ h
      · exact hM2 ⟨le_rfl, by linarith⟩ ⟨h, hv2⟩ h
    have h5 := mul_le_mul_of_nonneg_left hv2 hs0
    linarith
  rcases le_total w (5 * π / 6) with h | h
  · exact key w hw1 h
  · have h1 := hM3 ⟨le_rfl, by linarith⟩ ⟨h, hw2⟩ h
    have h2 := key (5 * π / 6) (by linarith) le_rfl
    linarith

/-- $g(3\pi/4) = 2\Lambda(3\pi/8) + 2\Lambda(\pi/4)$（由 $\Lambda(3\pi/4) = -\Lambda(\pi/4)$）。 -/
private theorem gFun_three_pi_div_four :
    gFun (3 * π / 4) = 2 * lobachevsky (3 * π / 8) + 2 * lobachevsky (π / 4) := by
  have h34 : lobachevsky (3 * π / 4) = -lobachevsky (π / 4) := by
    rw [show 3 * π / 4 = -(π / 4) + π by ring, lobachevsky_add_pi, lobachevsky_neg]
  unfold gFun
  rw [show 3 * π / 4 / 2 = 3 * π / 8 by ring, h34]
  ring

/-- $\max_{[0,\pi]} g < 147/100$（原稿第 4 节第 284 至 292 行）。 -/
theorem gFun_lt {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ π) : gFun w < 147 / 100 := by
  rcases le_total w (π / 2) with hw | hw
  · have hA := abs_lobachevsky_le (w / 2)
    have hB := lobachevsky_pi_div_six_lt
    have hC := lobachevsky_nonneg h0 hw
    have hD : lobachevsky (w / 2) ≤ 51 / 100 := ((le_abs_self _).trans hA).trans hB.le
    unfold gFun
    linarith
  · obtain ⟨hs0a, hs0b⟩ := s0_bounds_aux
    have hB := gFun_le_of_slope _ hs0a logP_mid_ge logP_high_le_s0 hw h1
    rw [gFun_three_pi_div_four] at hB
    have hl := lobachevsky_three_pi_div_eight_lt
    have hq := lobachevsky_pi_div_four_lt
    have hπ := pi_lt_bound
    have hprod := mul_le_mul hs0b hπ.le Real.pi_pos.le (by norm_num)
    linarith

/-! ### 锚点 -/

/-- $g(\pi/2) = 2C$（原稿第 4 节第 290 行「$g(\pi/2) = 2C$」）。 -/
theorem gFun_pi_div_two : gFun (π / 2) = 2 * lobachevsky (π / 4) := by
  unfold gFun
  rw [show π / 2 / 2 = π / 4 by ring, lobachevsky_pi_div_two]
  ring

/-- 锚点：$8/9 < g(\pi/2) < 23/25$（由 $4/9 < C < 23/50$）。`gFun` 若写错，这一对界会证不出来。 -/
theorem gFun_pi_div_two_bounds : 8 / 9 < gFun (π / 2) ∧ gFun (π / 2) < 23 / 25 := by
  rw [gFun_pi_div_two]
  have h1 := four_ninths_lt_lobachevsky_pi_div_four
  have h2 := lobachevsky_pi_div_four_lt
  constructor <;> linarith

/-- 锚点：$f(\pi/4, \pi/4) = g(\pi/2) = 2C$，配对函数在中点取到 $g$。 -/
theorem pairF_pi_div_four : pairF (π / 4) (π / 4) = 2 * lobachevsky (π / 4) := by
  unfold pairF
  rw [show π / 4 + π / 4 = π / 2 by ring, lobachevsky_pi_div_two]
  ring

/-- 锚点：八个角全取 $3\pi/8$ 时 $\Phi = 8(\Lambda(\pi/4) + \Lambda(3\pi/8)) = c_{\mathrm{abs}}$
（原稿第 4' 节第 346 行「八角全取 $3\pi/8$ 时等号成立」）。 -/
theorem octaPhi_const_three_pi_div_eight :
    octaPhi (fun _ => 3 * π / 8) (fun _ => 3 * π / 8) =
      8 * (lobachevsky (π / 4) + lobachevsky (3 * π / 8)) := by
  have h34 : lobachevsky (3 * π / 8 + 3 * π / 8) = -lobachevsky (π / 4) := by
    rw [show 3 * π / 8 + 3 * π / 8 = -(π / 4) + π by ring, lobachevsky_add_pi, lobachevsky_neg]
  unfold octaPhi
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, h34]
  ring

/-- 锚点：上一条的数值，$5 < \Phi < 29/5$（由 $C$ 与 $\Lambda(3\pi/8)$ 的有理界）。 -/
theorem octaPhi_const_three_pi_div_eight_bounds :
    5 < octaPhi (fun _ => 3 * π / 8) (fun _ => 3 * π / 8) ∧
      octaPhi (fun _ => 3 * π / 8) (fun _ => 3 * π / 8) < 29 / 5 := by
  rw [octaPhi_const_three_pi_div_eight]
  have h1 := four_ninths_lt_lobachevsky_pi_div_four
  have h2 := lobachevsky_pi_div_four_lt
  have h3 := three_sixteenths_lt_lobachevsky_three_pi_div_eight
  have h4 := lobachevsky_three_pi_div_eight_lt
  constructor <;> linarith

end LinearVolumeBound
