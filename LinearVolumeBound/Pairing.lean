module

public import LinearVolumeBound.LobachevskyBounds
public import Mathlib.Analysis.Convex.Deriv

/-!
# 八角函数 Φ、配对函数 f 与单变量函数 g

原稿第 3 节式 (3.2) 把 6j 符号每一项的大小化成八角函数
$$\Phi = \sum_{i=1}^4 \Lambda(x_i) + \sum_{j=1}^4 \Lambda(y_j) - \frac12 \sum_{i,j=1}^4 \Lambda(x_i + y_j),$$
八个角 $x_i, y_j$ 都已模 π 归约到 $[0, \pi)$，总角 $S = \sum x_i + \sum y_j$ 是 π 的整数倍。
第 3 节随后定义配对函数 $f(s,t) = \Lambda(s) + \Lambda(t) - 2\Lambda(s+t)$，并指出 $\Phi = \frac14\sum_{i,j} f(x_i, y_j)$。

第 4 节（第 280 至 290 行）的匹配法：把 16 个配对分成 4 个完美匹配（第 $k$ 个取 $j \equiv i + k \pmod 4$），
$\Phi$ 是 4 个匹配和的算术平均；每个配对按角和 $w = x + y$ 压到单变量函数之下：
$w \le \pi$ 时 $f \le g(w) = 2\Lambda(w/2) - 2\Lambda(w)$，$w = \pi + t$（$0 \le t \le \pi$）时 $f \le -\Lambda(t)$。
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

/-- 每个匹配和展开后，每个 $\Lambda(x_i)$、$\Lambda(y_j)$ 恰好出现一次：
$\sum_i f(x_i, y_{i+k}) = \sum_i\Lambda(x_i) + \sum_j\Lambda(y_j) - 2\sum_i\Lambda(x_i + y_{i+k})$。
这一条钉住「第 $k$ 个匹配是完美匹配」（$i \mapsto i+k$ 是 `Fin 4` 的双射）。 -/
theorem matchingSum_eq (x y : Fin 4 → ℝ) (k : Fin 4) :
    matchingSum x y k =
      ∑ i, lobachevsky (x i) + ∑ j, lobachevsky (y j) - 2 * ∑ i, lobachevsky (x i + y (i + k)) := by
  have hy : ∑ i : Fin 4, lobachevsky (y (i + k)) = ∑ j, lobachevsky (y j) :=
    Equiv.sum_comp (Equiv.addRight k) (fun j => lobachevsky (y j))
  unfold matchingSum pairF
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hy]

/-- 「其四个配对角和 $w = x + y$ 之和等于 $S$」（原稿第 280 行）：每个匹配恰含全部八个角各一次。 -/
theorem matching_angle_sum (x y : Fin 4 → ℝ) (k : Fin 4) :
    ∑ i, (x i + y (i + k)) = ∑ i, x i + ∑ j, y j := by
  have hy : ∑ i : Fin 4, y (i + k) = ∑ j, y j :=
    Equiv.sum_comp (Equiv.addRight k) (fun j => y j)
  rw [Finset.sum_add_distrib, hy]

/-- 推论：只要每个匹配和都不超过某个界，Φ 也不超过它（第 4' 节要用 `≤` 的版本）。 -/
theorem octaPhi_le_of_matchingSum_le (x y : Fin 4 → ℝ) (c : ℝ)
    (h : ∀ k, matchingSum x y k ≤ c) : octaPhi x y ≤ c := by
  rw [octaPhi_eq_avg_matchingSum]
  have hs : ∑ k, matchingSum x y k ≤ ∑ _k : Fin 4, c :=
    Finset.sum_le_sum (fun k _ => h k)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hs
  linarith

/-- 推论：只要每个匹配和都小于某个界，Φ 也小于它（原稿第 280 行「只需对单个匹配证明其和小于 $41/10$」）。 -/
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

/-- 「故 $f(x,y) \le -\Lambda(t) \le A$」（原稿第 282 行）：角和 $x + y = \pi + t$ 时 $f \le A = \Lambda(\pi/6)$。 -/
theorem pairF_le_lobachevsky_pi_div_six {x y t : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ π) (hy0 : 0 ≤ y)
    (hy1 : y ≤ π) (ht0 : 0 ≤ t) (ht : x + y = π + t) : pairF x y ≤ lobachevsky (π / 6) := by
  have h1 := pairF_le_neg_lobachevsky hx0 hx1 hy0 hy1 ht0 ht
  have h2 := abs_lobachevsky_le t
  have h3 := neg_le_abs (lobachevsky t)
  linarith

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

/-! ### 半角与 $g''$ 的代数形式（本模块内部） -/

/-- 本模块内部：$0<w<\pi$ 时 $\sin(w/2)>0$。 -/
private theorem pairing_sin_half_pos {w : ℝ} (h0 : 0 < w) (h1 : w < π) : 0 < Real.sin (w / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])

/-- 本模块内部：$0<w<\pi$ 时 $\cos(w/2)>0$。 -/
private theorem pairing_cos_half_pos {w : ℝ} (h0 : 0 < w) (h1 : w < π) : 0 < Real.cos (w / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩

/-- 本模块内部：$0<w<\pi$ 时 $\frac12\cot\frac w2-\tan\frac w2=\dfrac{3\cos w-1}{2\sin w}$。
由 $\sin w = 2\sin\frac w2\cos\frac w2$、$\cos w = \cos^2\frac w2-\sin^2\frac w2$ 代入通分得到。 -/
private theorem pairing_g2_eq {w : ℝ} (h0 : 0 < w) (h1 : w < π) :
    1 / 2 * Real.cot (w / 2) - Real.tan (w / 2) = (3 * Real.cos w - 1) / (2 * Real.sin w) := by
  have hs := pairing_sin_half_pos h0 h1
  have hc := pairing_cos_half_pos h0 h1
  have hw2 : 2 * (w / 2) = w := by ring
  have hsw : Real.sin w = 2 * Real.sin (w / 2) * Real.cos (w / 2) := by
    rw [← Real.sin_two_mul, hw2]
  have hcw : Real.cos w = Real.cos (w / 2) ^ 2 - Real.sin (w / 2) ^ 2 := by
    rw [← Real.cos_two_mul', hw2]
  have hpy := Real.sin_sq_add_cos_sq (w / 2)
  have key : 3 * (Real.cos (w / 2) ^ 2 - Real.sin (w / 2) ^ 2) - 1 =
      2 * Real.cos (w / 2) ^ 2 - 4 * Real.sin (w / 2) ^ 2 := by
    linarith
  rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, hsw, hcw, key]
  field_simp
  ring

/-! ### $g \le \frac{17}{15}w$（原稿第 314 行）

原文：「由 $g'(w) \le \log(16/(3\sqrt3)) < 17/15$（利用 $16/(3\sqrt3) < 31/10 < \sum_{n=0}^5 (17/15)^n/n!$）
得 $g(w) \le 17w/15$」。 -/

/-- 「$g'(w) \le \log(16/(3\sqrt3))$」：$8\sin(w/2)\cos^2(w/2) = 8s(1-s^2) \le 16/(3\sqrt3)$（$s = \sin(w/2)$，
最大值在 $s = 1/\sqrt3$）。在 $0 < w < \pi$ 处陈述，那里 $8\sin(w/2)\cos^2(w/2) > 0$，不碰 `log` 的约定值。 -/
theorem deriv_gFun_le_log {w : ℝ} (h0 : 0 < w) (h1 : w < π) :
    Real.log (8 * Real.sin (w / 2) * Real.cos (w / 2) ^ 2) ≤ Real.log (16 / (3 * Real.sqrt 3)) := by
  have hs := pairing_sin_half_pos h0 h1
  have hc := pairing_cos_half_pos h0 h1
  have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hcos2 : Real.cos (w / 2) ^ 2 = 1 - Real.sin (w / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (w / 2)]
  apply Real.log_le_log (mul_pos (mul_pos (by norm_num) hs) (pow_pos hc 2))
  rw [hcos2, le_div_iff₀ (by positivity)]
  -- 恒等式：16 - 8s(1-s²)·3r = (8/3)(rs-1)²(3rs+6) - 8rs³(r²-3)，其中 r = √3，s = sin(w/2)
  have key : 16 - 8 * Real.sin (w / 2) * (1 - Real.sin (w / 2) ^ 2) * (3 * Real.sqrt 3) =
      8 / 3 * (Real.sqrt 3 * Real.sin (w / 2) - 1) ^ 2 * (3 * Real.sqrt 3 * Real.sin (w / 2) + 6) := by
    linear_combination (-8 * Real.sqrt 3 * Real.sin (w / 2) ^ 3) * hr
  have hrs : 0 ≤ 3 * Real.sqrt 3 * Real.sin (w / 2) + 6 := by
    have := mul_nonneg hr0 hs.le
    nlinarith
  nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 3) (sq_nonneg
    (Real.sqrt 3 * Real.sin (w / 2) - 1))) hrs]

/-- 「$16/(3\sqrt3) < 31/10$」。 -/
theorem sixteen_div_three_sqrt_three_lt : 16 / (3 * Real.sqrt 3) < 31 / 10 := by
  have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hpos : 0 < 3 * Real.sqrt 3 := by positivity
  rw [div_lt_iff₀ hpos]
  nlinarith

/-- 「$31/10 < \sum_{n=0}^5 (17/15)^n/n!$」。 -/
theorem thirty_one_tenths_lt_exp_partial :
    (31 / 10 : ℝ) < ∑ n ∈ Finset.range 6, (17 / 15 : ℝ) ^ n / (n.factorial : ℝ) := by
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- 「$\log(16/(3\sqrt3)) < 17/15$」：由上两条与 $\sum_{n=0}^5 x^n/n! \le e^x$（$x \ge 0$）。 -/
theorem log_sixteen_div_three_sqrt_three_lt : Real.log (16 / (3 * Real.sqrt 3)) < 17 / 15 := by
  have hpos : 0 < 16 / (3 * Real.sqrt 3) := by positivity
  rw [Real.log_lt_iff_lt_exp hpos]
  have h1 := sixteen_div_three_sqrt_three_lt
  have h2 := thirty_one_tenths_lt_exp_partial
  have h3 : ∑ n ∈ Finset.range 6, (17 / 15 : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (17 / 15) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 6
  linarith

/-- 「得 $g(w) \le 17w/15$」（原稿第 314 行）：$g(0) = 0$ 且 $g' < 17/15$。 -/
theorem gFun_le_mul {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ π) : gFun w ≤ 17 / 15 * w := by
  have hint : ∀ x ∈ interior (Set.Icc 0 w), deriv gFun x ≤ 17 / 15 := by
    intro x hx
    rw [interior_Icc] at hx
    have hxπ : x < π := by linarith [hx.2]
    rw [(hasDerivAt_gFun hx.1 hxπ).deriv]
    exact ((deriv_gFun_le_log hx.1 hxπ).trans_lt log_sixteen_div_three_sqrt_three_lt).le
  have hd : DifferentiableOn ℝ gFun (interior (Set.Icc 0 w)) := by
    intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_gFun hx.1 (by linarith [hx.2])).differentiableAt.differentiableWithinAt
  have hb := (convex_Icc 0 w).image_sub_le_mul_sub_of_deriv_le continuous_gFun.continuousOn hd hint
    0 ⟨le_rfl, h0⟩ w ⟨h0, le_rfl⟩ h0
  rw [gFun_zero] at hb
  linarith

/-! ### $\max_{[0,\pi]} g < 147/100$（原稿第 284 至 293 行）

原文：「求导得 $g'(w) = \log(8\sin\frac w2\cos^2\frac w2)$，$g''(w) = \frac12\cot\frac w2 - \tan\frac w2$。
$g$ 在 $0, \pi$ 处均为 $0$；$g''$ 先正后负，变号点在 $\pi/2$ 左侧，且 $g'(\pi/2) > 0$。因此 $[0,\pi/2]$ 上最大值在
右端点取得（$g(\pi/2) = 2C < 147/100$），$[\pi/2,\pi]$ 上 $g$ 为凹函数。由半角根式易验
$1 < 8\sin(3\pi/8)\cos^2(3\pi/8) < 13/12$，故 $0 < g'(3\pi/4) < 1/12$，且 $g'(5\pi/6) < 0$，最大点必落于
$[3\pi/4, 5\pi/6]$。以 $3\pi/4$ 处的切线控制凹函数 $g$，得
$\max_{[0,\pi]} g \le 2(\Lambda(3\pi/8) + C) + \pi/144 < 147/100$。」 -/

/-- $g'(w) = \log(8\sin(w/2)\cos^2(w/2))$ 记作 `gDeriv`（原稿第 287 行），只在 $0 < w < \pi$ 内使用。 -/
noncomputable def gDeriv (w : ℝ) : ℝ :=
  Real.log (8 * Real.sin (w / 2) * Real.cos (w / 2) ^ 2)

/-- 「$g''(w) = \frac12\cot\frac w2 - \tan\frac w2$」（原稿第 287 行），在 $0 < w < \pi$ 处陈述。 -/
theorem hasDerivAt_gDeriv {w : ℝ} (h0 : 0 < w) (h1 : w < π) :
    HasDerivAt gDeriv (1 / 2 * Real.cot (w / 2) - Real.tan (w / 2)) w := by
  have hs := pairing_sin_half_pos h0 h1
  have hc := pairing_cos_half_pos h0 h1
  have hsn : HasDerivAt (fun v => Real.sin (v / 2)) (Real.cos (w / 2) * (1 / 2)) w :=
    ((hasDerivAt_id w).div_const 2).sin
  have hcs : HasDerivAt (fun v => Real.cos (v / 2)) (-Real.sin (w / 2) * (1 / 2)) w :=
    ((hasDerivAt_id w).div_const 2).cos
  have hF := ((hsn.const_mul 8).mul (hcs.pow 2)).log
    (show 8 * Real.sin (w / 2) * Real.cos (w / 2) ^ 2 ≠ 0 from
      mul_ne_zero (mul_ne_zero (by norm_num) hs.ne') (pow_ne_zero 2 hc.ne'))
  unfold gDeriv
  convert hF using 1
  rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos]
  norm_num
  field_simp
  ring

/-- 「$g''$ 先正后负，变号点在 $\pi/2$ 左侧」：存在 $w_0 \in (0, \pi/2)$，$(0, w_0)$ 上 $g'' > 0$，$(w_0, \pi)$ 上 $g'' < 0$。 -/
theorem gDeriv_deriv_sign :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < π / 2 ∧
      (∀ w, 0 < w → w < w₀ → 0 < 1 / 2 * Real.cot (w / 2) - Real.tan (w / 2)) ∧
      (∀ w, w₀ < w → w < π → 1 / 2 * Real.cot (w / 2) - Real.tan (w / 2) < 0) := by
  -- w₀ = arccos(1/3)：由 g'' = (3cos w - 1)/(2 sin w)，g'' 的符号即 cos w - 1/3 的符号
  have hc0 : Real.cos (Real.arccos (1 / 3)) = 1 / 3 := Real.cos_arccos (by norm_num) (by norm_num)
  have hw0 : 0 < Real.arccos (1 / 3) := Real.arccos_pos.2 (by norm_num)
  have hw0p : Real.arccos (1 / 3) < π / 2 := Real.arccos_lt_pi_div_two.2 (by norm_num)
  refine ⟨Real.arccos (1 / 3), hw0, hw0p, ?_, ?_⟩
  · intro w h0 hw
    have hw1 : w < π := by linarith [Real.pi_pos]
    rw [pairing_g2_eq h0 hw1]
    have hcw : 1 / 3 < Real.cos w := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi h0.le (Real.arccos_le_pi _) hw
      rw [hc0] at this
      exact this
    have hsw : 0 < Real.sin w := Real.sin_pos_of_pos_of_lt_pi h0 hw1
    apply div_pos <;> linarith
  · intro w hw hw1
    have hcw : Real.cos w < 1 / 3 := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi hw0.le hw1.le hw
      rw [hc0] at this
      exact this
    have hsw : 0 < Real.sin w := Real.sin_pos_of_pos_of_lt_pi (hw0.trans hw) hw1
    rw [pairing_g2_eq (hw0.trans hw) hw1]
    apply div_neg_of_neg_of_pos <;> linarith

/-- 「且 $g'(\pi/2) > 0$」。 -/
theorem gDeriv_pi_div_two_pos : 0 < gDeriv (π / 2) := by
  unfold gDeriv
  rw [show π / 2 / 2 = π / 4 by ring, Real.sin_pi_div_four, Real.cos_pi_div_four]
  apply Real.log_pos
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have e : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, h2]
    norm_num
  rw [e]
  nlinarith

/-- 「因此 $[0,\pi/2]$ 上最大值在右端点取得」。 -/
theorem gFun_le_gFun_pi_div_two {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ π / 2) : gFun w ≤ gFun (π / 2) := by
  obtain ⟨w₀, hw0, hw0p, hpos, hneg⟩ := gDeriv_deriv_sign
  have hgpi : gFun (π / 2) = 2 * lobachevsky (π / 4) := by
    unfold gFun
    rw [show π / 2 / 2 = π / 4 by ring, lobachevsky_pi_div_two]
    ring
  have hC : 0 < gFun (π / 2) := by
    rw [hgpi]
    linarith [zero_lt_lobachevsky_pi_div_four]
  -- g' 在 [w₀, π/2] 上不增（g'' < 0），且 g'(π/2) > 0，故 g' 在 [w₀, π/2] 上恒正
  have hanti : AntitoneOn gDeriv (Set.Icc w₀ (π / 2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) ?_
      (f' := fun u => 1 / 2 * Real.cot (u / 2) - Real.tan (u / 2)) ?_ ?_
    · intro u hu
      exact (hasDerivAt_gDeriv (by linarith [hu.1]) (by linarith [hu.2, Real.pi_pos])).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      exact (hasDerivAt_gDeriv (by linarith [hu.1]) (by linarith [hu.2, Real.pi_pos])).hasDerivWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      exact (hneg u hu.1 (by linarith [hu.2, Real.pi_pos])).le
  -- g 在 [w₀, π/2] 上单调不减
  have hmono : MonotoneOn gFun (Set.Icc w₀ (π / 2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) continuous_gFun.continuousOn
      (f' := gDeriv) ?_ ?_
    · intro u hu
      rw [interior_Icc] at hu
      exact (hasDerivAt_gFun (by linarith [hu.1]) (by linarith [hu.2, Real.pi_pos])).hasDerivWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have h := hanti ⟨hu.1.le, hu.2.le⟩ ⟨hw0p.le, le_rfl⟩ hu.2.le
      exact le_of_lt (lt_of_lt_of_le gDeriv_pi_div_two_pos h)
  -- 原稿第 290 行未给做法，此处为推断：$[0,w_0]$ 上 $g''>0$，$g$ 在其上凸，凸函数在区间上不超过端点的最大值；
  -- $[w_0,\pi/2]$ 上 $g'>0$，$g$ 单调不减。证明体还用了 $g(0)=0$ 与 $g(\pi/2)>0$（第 566 行的 `hC`）。
  have hconv : ConvexOn ℝ (Set.Icc 0 w₀) gFun := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 w₀) continuous_gFun.continuousOn
      (f' := gDeriv) (f'' := fun u => 1 / 2 * Real.cot (u / 2) - Real.tan (u / 2)) ?_ ?_ ?_
    · intro u hu
      rw [interior_Icc] at hu
      exact (hasDerivAt_gFun hu.1 (by linarith [hu.2, Real.pi_pos])).hasDerivWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      exact (hasDerivAt_gDeriv hu.1 (by linarith [hu.2, Real.pi_pos])).hasDerivWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      exact (hpos u hu.1 (by linarith [hu.2])).le
  rcases le_total w w₀ with hw | hw
  · have hmem0 : (0 : ℝ) ∈ Set.Icc 0 w₀ := ⟨le_rfl, hw0.le⟩
    have hmemw0 : w₀ ∈ Set.Icc 0 w₀ := ⟨hw0.le, le_rfl⟩
    have ha : 0 ≤ 1 - w / w₀ := by
      rw [sub_nonneg, div_le_one hw0]
      exact hw
    have hb : 0 ≤ w / w₀ := div_nonneg h0 hw0.le
    have hab : (1 - w / w₀) + w / w₀ = 1 := by ring
    have hle := hconv.le_on_segment' hmem0 hmemw0 ha hb hab
    have e : (1 - w / w₀) • (0 : ℝ) + (w / w₀) • w₀ = w := by
      rw [smul_eq_mul, smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ w hw0.ne']
    rw [e, gFun_zero] at hle
    have hwj : gFun w₀ ≤ gFun (π / 2) :=
      hmono ⟨le_rfl, hw0p.le⟩ ⟨hw0p.le, le_rfl⟩ hw0p.le
    exact hle.trans (max_le hC.le hwj)
  · exact hmono ⟨hw, h1⟩ ⟨hw0p.le, le_rfl⟩ h1

/-- 「（$g(\pi/2) = 2C < 147/100$）」。 -/
theorem gFun_pi_div_two_lt : gFun (π / 2) < 147 / 100 := by
  have h : gFun (π / 2) = 2 * lobachevsky (π / 4) := by
    unfold gFun
    rw [show π / 2 / 2 = π / 4 by ring, lobachevsky_pi_div_two]
    ring
  have := lobachevsky_pi_div_four_lt
  linarith

/-- 「$[\pi/2,\pi]$ 上 $g$ 为凹函数」。 -/
theorem concaveOn_gFun : ConcaveOn ℝ (Set.Icc (π / 2) π) gFun := by
  obtain ⟨w₀, hw0, hw0p, _, hneg⟩ := gDeriv_deriv_sign
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _) continuous_gFun.continuousOn
    (f' := gDeriv) (f'' := fun u => 1 / 2 * Real.cot (u / 2) - Real.tan (u / 2)) ?_ ?_ ?_
  · intro u hu
    rw [interior_Icc] at hu
    exact (hasDerivAt_gFun (by linarith [hu.1, Real.pi_pos]) hu.2).hasDerivWithinAt
  · intro u hu
    rw [interior_Icc] at hu
    exact (hasDerivAt_gDeriv (by linarith [hu.1, Real.pi_pos]) hu.2).hasDerivWithinAt
  · intro u hu
    rw [interior_Icc] at hu
    exact (hneg u (by linarith [hu.1]) hu.2).le

/-- 「由半角根式易验 $1 < 8\sin(3\pi/8)\cos^2(3\pi/8) < 13/12$」。原稿指定的做法是半角根式
（$\sin^2(3\pi/8) = (2+\sqrt2)/4$、$\cos^2(3\pi/8) = (2-\sqrt2)/4$）。 -/
theorem one_lt_eight_sin_cos_sq_three_pi_div_eight :
    1 < 8 * Real.sin (3 * π / 8) * Real.cos (3 * π / 8) ^ 2 ∧
      8 * Real.sin (3 * π / 8) * Real.cos (3 * π / 8) ^ 2 < 13 / 12 := by
  have hr : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hr_gt : 407 / 288 < Real.sqrt 2 := by nlinarith
  have hr_lt : Real.sqrt 2 < 3 / 2 := by nlinarith
  have hc2 : Real.cos (3 * π / 8) ^ 2 = 1 / 2 - Real.sqrt 2 / 4 := by
    have h := Real.cos_two_mul (3 * π / 8)
    rw [show 2 * (3 * π / 8) = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four] at h
    linarith
  have hs2 : Real.sin (3 * π / 8) ^ 2 = 1 / 2 + Real.sqrt 2 / 4 := by
    linarith [Real.sin_sq_add_cos_sq (3 * π / 8)]
  have hs : 0 < Real.sin (3 * π / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hcpos : 0 < Real.cos (3 * π / 8) ^ 2 := by
    rw [hc2]
    linarith
  have hP : 0 < 8 * Real.sin (3 * π / 8) * Real.cos (3 * π / 8) ^ 2 :=
    mul_pos (mul_pos (by norm_num) hs) hcpos
  -- P = 8 s c²，P² = 64 s² c⁴ = 4 - 2√2（代入 s²、c² 的半角形式，再用 (√2)² = 2）
  have hP2 : (8 * Real.sin (3 * π / 8) * Real.cos (3 * π / 8) ^ 2) ^ 2 = 4 - 2 * Real.sqrt 2 := by
    have e : (8 * Real.sin (3 * π / 8) * Real.cos (3 * π / 8) ^ 2) ^ 2 =
        64 * Real.sin (3 * π / 8) ^ 2 * (Real.cos (3 * π / 8) ^ 2) ^ 2 := by ring
    rw [e, hs2, hc2]
    linear_combination (Real.sqrt 2 - 2) * hr
  set P := 8 * Real.sin (3 * π / 8) * Real.cos (3 * π / 8) ^ 2 with hPdef
  constructor
  · nlinarith
  · nlinarith

/-- 「故 $0 < g'(3\pi/4) < 1/12$」。 -/
theorem gDeriv_three_pi_div_four_bounds : 0 < gDeriv (3 * π / 4) ∧ gDeriv (3 * π / 4) < 1 / 12 := by
  have hP := one_lt_eight_sin_cos_sq_three_pi_div_eight
  have hlog : gDeriv (3 * π / 4) =
      Real.log (8 * Real.sin (3 * π / 8) * Real.cos (3 * π / 8) ^ 2) := by
    unfold gDeriv
    rw [show 3 * π / 4 / 2 = 3 * π / 8 by ring]
  rw [hlog]
  constructor
  · exact Real.log_pos hP.1
  · calc Real.log (8 * Real.sin (3 * π / 8) * Real.cos (3 * π / 8) ^ 2)
        < Real.log (13 / 12) :=
          Real.log_lt_log (by linarith [hP.1]) hP.2
      _ < 13 / 12 - 1 := Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
      _ = 1 / 12 := by norm_num

/-- 「且 $g'(5\pi/6) < 0$」。 -/
theorem gDeriv_five_pi_div_six_neg : gDeriv (5 * π / 6) < 0 := by
  unfold gDeriv
  rw [show 5 * π / 6 / 2 = 5 * π / 12 by ring]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hr_gt : 3 / 2 < Real.sqrt 3 := by nlinarith
  have hc2 : Real.cos (5 * π / 12) ^ 2 = 1 / 2 - Real.sqrt 3 / 4 := by
    have h := Real.cos_two_mul (5 * π / 12)
    rw [show 2 * (5 * π / 12) = π - π / 6 by ring, Real.cos_pi_sub, Real.cos_pi_div_six] at h
    linarith
  have hs : 0 < Real.sin (5 * π / 12) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hs1 : Real.sin (5 * π / 12) ≤ 1 := Real.sin_le_one _
  have hcpos : 0 < Real.cos (5 * π / 12) ^ 2 := by
    rw [hc2]
    nlinarith
  have hQ : 8 * Real.sin (5 * π / 12) * Real.cos (5 * π / 12) ^ 2 < 1 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hs1) hcpos.le]
  have hQpos : 0 < 8 * Real.sin (5 * π / 12) * Real.cos (5 * π / 12) ^ 2 :=
    mul_pos (mul_pos (by norm_num) hs) hcpos
  exact Real.log_neg hQpos hQ

/-- 本模块内部：$f$ 在 $c$ 处可导且 $D$ 上凹时，$D$ 内任一点 $v$ 满足 $f(v)\le f(c)+f'(c)(v-c)$，即 $f$ 在切线之下。 -/
private theorem pairing_concave_le_tangent {D : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ D f)
    {c v d : ℝ} (hc : c ∈ D) (hv : v ∈ D) (hd : HasDerivAt f d c) :
    f v ≤ f c + d * (v - c) := by
  rcases lt_trichotomy v c with h | rfl | h
  · have hs := hf.le_slope_of_hasDerivAt hv hc h hd
    rw [slope_def_field] at hs
    have hpos : 0 < c - v := by linarith
    rw [le_div_iff₀ hpos] at hs
    nlinarith
  · simp
  · have hs := hf.slope_le_of_hasDerivAt hc hv h hd
    rw [slope_def_field] at hs
    have hpos : 0 < v - c := by linarith
    rw [div_le_iff₀ hpos] at hs
    nlinarith

/-- 「最大点必落于 $[3\pi/4, 5\pi/6]$」：$[\pi/2, \pi]$ 上任一点的值不超过 $[3\pi/4, 5\pi/6]$ 上某点的值。 -/
theorem exists_ge_in_three_pi_div_four_five_pi_div_six {w : ℝ} (h0 : π / 2 ≤ w) (h1 : w ≤ π) :
    ∃ v ∈ Set.Icc (3 * π / 4) (5 * π / 6), gFun w ≤ gFun v := by
  have hpi := Real.pi_pos
  have hwmem : w ∈ Set.Icc (π / 2) π := ⟨h0, h1⟩
  rcases lt_or_ge w (3 * π / 4) with hw | hw
  · refine ⟨3 * π / 4, ⟨le_rfl, by linarith⟩, ?_⟩
    have hmem : (3 * π / 4) ∈ Set.Icc (π / 2) π := ⟨by linarith, by linarith⟩
    have hd : HasDerivAt gFun (gDeriv (3 * π / 4)) (3 * π / 4) :=
      hasDerivAt_gFun (by linarith) (by linarith)
    have htan := pairing_concave_le_tangent concaveOn_gFun hmem hwmem hd
    have hg := gDeriv_three_pi_div_four_bounds.1
    nlinarith [mul_nonneg hg.le (show 0 ≤ 3 * π / 4 - w by linarith)]
  · rcases lt_or_ge (5 * π / 6) w with hw' | hw'
    · refine ⟨5 * π / 6, ⟨by linarith, le_rfl⟩, ?_⟩
      have hmem : (5 * π / 6) ∈ Set.Icc (π / 2) π := ⟨by linarith, by linarith⟩
      have hd : HasDerivAt gFun (gDeriv (5 * π / 6)) (5 * π / 6) :=
        hasDerivAt_gFun (by linarith) (by linarith)
      have htan := pairing_concave_le_tangent concaveOn_gFun hmem hwmem hd
      have hg := gDeriv_five_pi_div_six_neg
      nlinarith [mul_nonneg (show 0 ≤ -gDeriv (5 * π / 6) by linarith)
        (show 0 ≤ w - 5 * π / 6 by linarith)]
    · exact ⟨w, ⟨hw, hw'⟩, le_rfl⟩

/-- $g(3\pi/4) = 2(\Lambda(3\pi/8) + C)$（由 $\Lambda(3\pi/4) = -\Lambda(\pi/4)$）。第 4' 节第 344 行的 $c_{\mathrm{abs}} = 4g(3\pi/4)$ 也用它。 -/
theorem gFun_three_pi_div_four :
    gFun (3 * π / 4) = 2 * (lobachevsky (3 * π / 8) + lobachevsky (π / 4)) := by
  have h1 : (3 * π / 4) / 2 = 3 * π / 8 := by ring
  have h2 : lobachevsky (3 * π / 4) = -lobachevsky (π / 4) := by
    rw [show 3 * π / 4 = -(π / 4) + π by ring, lobachevsky_add_pi, lobachevsky_neg]
  unfold gFun
  rw [h1, h2]
  ring

/-- 「以 $3\pi/4$ 处的切线控制凹函数 $g$」：$v \in [3\pi/4, 5\pi/6]$ 时
$g(v) \le g(3\pi/4) + g'(3\pi/4)(v - 3\pi/4) \le 2(\Lambda(3\pi/8) + C) + \pi/144$。 -/
theorem gFun_le_tangent {v : ℝ} (h0 : 3 * π / 4 ≤ v) (h1 : v ≤ 5 * π / 6) :
    gFun v ≤ 2 * (lobachevsky (3 * π / 8) + lobachevsky (π / 4)) + π / 144 := by
  have hpi := Real.pi_pos
  have hd : HasDerivAt gFun (gDeriv (3 * π / 4)) (3 * π / 4) :=
    hasDerivAt_gFun (by linarith) (by linarith)
  have hmem : (3 * π / 4) ∈ Set.Icc (π / 2) π := ⟨by linarith, by linarith⟩
  have hvmem : v ∈ Set.Icc (π / 2) π := ⟨by linarith, by linarith⟩
  have htan := pairing_concave_le_tangent concaveOn_gFun hmem hvmem hd
  obtain ⟨hg0, hg1⟩ := gDeriv_three_pi_div_four_bounds
  rw [gFun_three_pi_div_four] at htan
  nlinarith [mul_nonneg (sub_nonneg.2 hg1.le) (sub_nonneg.2 h0)]

/-- 「$2(\Lambda(3\pi/8) + C) + \pi/144 < 147/100$」。 -/
theorem two_mul_add_pi_div_lt : 2 * (lobachevsky (3 * π / 8) + lobachevsky (π / 4)) + π / 144 < 147 / 100 := by
  have h1 := lobachevsky_three_pi_div_eight_lt
  have h2 := lobachevsky_pi_div_four_lt
  have h3 := pi_bounds_manuscript.2
  linarith

/-- 原稿第 293 行的显示式：$\max_{[0,\pi]} g \le 2(\Lambda(3\pi/8) + C) + \pi/144$。
$[0,\pi/2]$ 上由 `gFun_le_gFun_pi_div_two` 与 $g(\pi/2) = 2C \le 2(\Lambda(3\pi/8) + C)$（$\Lambda(3\pi/8) > 0$）；
$[\pi/2,\pi]$ 上由 `exists_ge_in_three_pi_div_four_five_pi_div_six` 与 `gFun_le_tangent`。 -/
theorem gFun_le_max_bound {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ π) :
    gFun w ≤ 2 * (lobachevsky (3 * π / 8) + lobachevsky (π / 4)) + π / 144 := by
  have hpi := Real.pi_pos
  have hL := zero_lt_lobachevsky_three_pi_div_eight
  rcases le_total w (π / 2) with hw | hw
  · have h2 := gFun_le_gFun_pi_div_two h0 hw
    have h3 : gFun (π / 2) = 2 * lobachevsky (π / 4) := by
      unfold gFun
      rw [show π / 2 / 2 = π / 4 by ring, lobachevsky_pi_div_two]
      ring
    linarith
  · obtain ⟨v, hv, hgv⟩ := exists_ge_in_three_pi_div_four_five_pi_div_six hw h1
    have h3 := gFun_le_tangent hv.1 hv.2
    linarith

/-- $\max_{[0,\pi]} g < 147/100$（原稿第 284 至 293 行）：由 `gFun_le_max_bound` 与 `two_mul_add_pi_div_lt`。 -/
theorem gFun_lt {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ π) : gFun w < 147 / 100 := by
  have h := gFun_le_max_bound h0 h1
  have h2 := two_mul_add_pi_div_lt
  linarith

/-! ### 锚点 -/

/-- $g(\pi/2) = 2C$（原稿第 4 节第 290 行「$g(\pi/2) = 2C$」）。 -/
theorem gFun_pi_div_two : gFun (π / 2) = 2 * lobachevsky (π / 4) := by
  unfold gFun
  rw [show π / 2 / 2 = π / 4 by ring, lobachevsky_pi_div_two]
  ring

/-- 锚点：$8/9 < g(\pi/2) < 23/25$（由 $4/9 < C < 23/50$）。$\Lambda(\pi/2) = 0$，所以这一对界看不见
$g$ 定义里 $\Lambda(w)$ 那一项；那一项由 `gFun_pi_div_three_bounds` 钉住。 -/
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

/-- 锚点：$g(\pi/3) = 2A/3$。$\Lambda(\pi/3) \ne 0$，所以 $g$ 定义里的两项都看得见。 -/
theorem gFun_pi_div_three : gFun (π / 3) = 2 / 3 * lobachevsky (π / 6) := by
  unfold gFun
  rw [show π / 3 / 2 = π / 6 by ring, lobachevsky_pi_div_three]
  ring

/-- 锚点：$1/3 < g(\pi/3) < 17/50$（由 $1/2 < A < 51/100$）。 -/
theorem gFun_pi_div_three_bounds : 1 / 3 < gFun (π / 3) ∧ gFun (π / 3) < 17 / 50 := by
  rw [gFun_pi_div_three]
  have h1 := one_half_lt_lobachevsky_pi_div_six
  have h2 := lobachevsky_pi_div_six_lt
  constructor <;> linarith

/-- 锚点：$f(\pi/6, \pi/6) = 2A/3$。$\Lambda(\pi/3) \ne 0$，所以 $f$ 定义里 $\Lambda(s+t)$ 那一项看得见。 -/
theorem pairF_pi_div_six : pairF (π / 6) (π / 6) = 2 / 3 * lobachevsky (π / 6) := by
  unfold pairF
  rw [show π / 6 + π / 6 = π / 3 by ring, lobachevsky_pi_div_three]
  ring

/-- 锚点：$1/3 < f(\pi/6, \pi/6) < 17/50$。 -/
theorem pairF_pi_div_six_bounds : 1 / 3 < pairF (π / 6) (π / 6) ∧ pairF (π / 6) (π / 6) < 17 / 50 := by
  rw [pairF_pi_div_six]
  have h1 := one_half_lt_lobachevsky_pi_div_six
  have h2 := lobachevsky_pi_div_six_lt
  constructor <;> linarith

/-! ### 见证：带前提的定理，前提可以满足 -/

/-- `pairF_le_gFun` 的前提可满足：$x = y = \pi/4$。 -/
theorem pairF_le_gFun_witness : (0 : ℝ) ≤ π / 4 ∧ (0 : ℝ) ≤ π / 4 ∧ π / 4 + π / 4 ≤ π := by
  have hpi := Real.pi_pos
  exact ⟨by linarith, by linarith, by linarith⟩

/-- `pairF_le_neg_lobachevsky` 的前提可满足：$x = y = 3\pi/4$，$t = \pi/2$。 -/
theorem pairF_le_neg_lobachevsky_witness :
    (0 : ℝ) ≤ 3 * π / 4 ∧ 3 * π / 4 ≤ π ∧ (0 : ℝ) ≤ π / 2 ∧ 3 * π / 4 + 3 * π / 4 = π + π / 2 := by
  have hpi := Real.pi_pos
  exact ⟨by linarith, by linarith, by linarith, by ring⟩

/-- 区间 $[3\pi/4, 5\pi/6]$ 非空，`gFun_le_tangent` 的前提可满足。 -/
theorem three_pi_div_four_le_five_pi_div_six : 3 * π / 4 ≤ 5 * π / 6 := by
  have hpi := Real.pi_pos
  linarith

end LinearVolumeBound
