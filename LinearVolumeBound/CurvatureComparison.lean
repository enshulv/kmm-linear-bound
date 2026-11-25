module

public import LinearVolumeBound.Pairing
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Calculus.DerivativeTest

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

**检验发现（已登记在 `docs/证明分析/推断登记.md`〈一、检验发现〉）**：括号里的因式分解有笔误。平方后 $b(b+2)^2-(1+2b)^2=b^3-1=(b-1)(b^2+b+1)$，
不是 $(b-1)(b^2-b+1)$（取 $b=2$：前者 $7$，后者 $3$）。两个因式在 $b>1$ 时都为正，结论不受影响。
本文件照正确的因式陈述（`ratio_sq_sub_one_eq`）。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Finset Filter Topology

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

/-- 本模块内部：`gFun` 连续，由 `lobachevsky` 的连续性得出。 -/
private theorem gFun_continuous_aux : Continuous gFun := by
  unfold gFun
  exact ((continuous_lobachevsky.comp (continuous_id.div_const 2)).const_mul 2).sub
    (continuous_lobachevsky.const_mul 2)

/-- 本模块内部：`gSum` 连续。 -/
private theorem gSum_continuous_aux : Continuous gSum :=
  continuous_finsetSum _ fun i _ => gFun_continuous_aux.comp (continuous_apply i)

/-- 本模块内部：$0<w<\pi$ 时 $\sin(w/2)>0$。 -/
private theorem sin_half_pos_aux {w : ℝ} (h0 : 0 < w) (h1 : w < π) : 0 < Real.sin (w / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-- 本模块内部：$0<w<\pi$ 时 $\cos(w/2)>0$。 -/
private theorem cos_half_pos_aux {w : ℝ} (h0 : 0 < w) (h1 : w < π) : 0 < Real.cos (w / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩

/-- 本模块内部：只改两个不同坐标时，`∑ g(w_k)` 的变化只来自这两个坐标。 -/
private theorem sum_update_two_aux (g : ℝ → ℝ) (w : Fin 4 → ℝ) {i j : Fin 4} (hij : i ≠ j) (a b : ℝ) :
    ∑ k, g (Function.update (Function.update w i a) j b k) =
      ∑ k, g (w k) - g (w i) - g (w j) + g a + g b := by
  fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_four, Function.update_apply] <;> ring

/-! ### 第 296 行：一阶导数相等推出 $u_1^2+u_1v_1+v_1^2=1$ -/

/-- 「则 $u_1(1-u_1^2)=v_1(1-v_1^2)$」：$g'(w)=\log(8\sin\frac w2\cos^2\frac w2) = \log(8u(1-u^2))$，$u=\sin\frac w2$，
对数在正数上单射。 -/
theorem sin_half_cubic_eq_of_gDeriv_eq {s t : ℝ} (hs0 : 0 < s) (hst : s < t) (ht1 : t < π)
    (h : gDeriv s = gDeriv t) :
    Real.sin (s / 2) * (1 - Real.sin (s / 2) ^ 2) = Real.sin (t / 2) * (1 - Real.sin (t / 2) ^ 2) := by
  have hs1 : s < π := lt_trans hst ht1
  have ht0 : 0 < t := lt_trans hs0 hst
  have hA : 0 < 8 * Real.sin (s / 2) * Real.cos (s / 2) ^ 2 :=
    mul_pos (mul_pos (by norm_num) (sin_half_pos_aux hs0 hs1)) (pow_pos (cos_half_pos_aux hs0 hs1) 2)
  have hB : 0 < 8 * Real.sin (t / 2) * Real.cos (t / 2) ^ 2 :=
    mul_pos (mul_pos (by norm_num) (sin_half_pos_aux ht0 ht1)) (pow_pos (cos_half_pos_aux ht0 ht1) 2)
  have hlog : Real.log (8 * Real.sin (s / 2) * Real.cos (s / 2) ^ 2) =
      Real.log (8 * Real.sin (t / 2) * Real.cos (t / 2) ^ 2) := h
  have he := Real.log_injOn_pos (Set.mem_Ioi.mpr hA) (Set.mem_Ioi.mpr hB) hlog
  rw [Real.cos_sq', Real.cos_sq'] at he
  linear_combination he / 8

/-- 「约去 $v_1-u_1>0$ 得 $u_1^2+u_1v_1+v_1^2=1$」。 -/
theorem sq_add_mul_add_sq_eq_one {u v : ℝ} (huv : u < v) (h : u * (1 - u ^ 2) = v * (1 - v ^ 2)) :
    u ^ 2 + u * v + v ^ 2 = 1 := by
  have hne : v - u ≠ 0 := (sub_pos.mpr huv).ne'
  have key : (v - u) * (u ^ 2 + u * v + v ^ 2 - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp key with h1 | h1
  · exact absurd h1 hne
  · linarith

/-- `sin (w/2)` 在 $(0,\pi)$ 上严格增，所以 $0<s<t<\pi$ 时 $0<u_1<v_1<1$（原稿默认，用来「约去 $v_1-u_1>0$」）。 -/
theorem sin_half_lt_sin_half {s t : ℝ} (hs0 : 0 < s) (hst : s < t) (ht1 : t < π) :
    0 < Real.sin (s / 2) ∧ Real.sin (s / 2) < Real.sin (t / 2) ∧ Real.sin (t / 2) < 1 := by
  have hs1 : s < π := lt_trans hst ht1
  have ht0 : 0 < t := lt_trans hs0 hst
  refine ⟨sin_half_pos_aux hs0 hs1, ?_, ?_⟩
  · exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  · have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := t / 2) (y := π / 2)
      (by linarith [Real.pi_pos]) le_rfl (by linarith)
    rwa [Real.sin_pi_div_two] at h

/-! ### 第 296 至 302 行：二阶导数的比较 -/

/-- 用 $u=\sin\frac w2$ 表示 $g''$：$g''(w) = \dfrac{1-3u^2}{2u\sqrt{1-u^2}}$（$0<w<\pi$）。
原稿没写这一步，下面几条（「此时 $g''(s)>0$、$g''(t)<0$」与比值公式）都从它代入得到。 -/
theorem gDeriv2_eq_sin_half {w : ℝ} (h0 : 0 < w) (h1 : w < π) :
    gDeriv2 w = (1 - 3 * Real.sin (w / 2) ^ 2) /
      (2 * Real.sin (w / 2) * Real.sqrt (1 - Real.sin (w / 2) ^ 2)) := by
  have hs := sin_half_pos_aux h0 h1
  have hc := cos_half_pos_aux h0 h1
  have hsc : 1 - 3 * Real.sin (w / 2) ^ 2 = Real.cos (w / 2) ^ 2 - 2 * Real.sin (w / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (w / 2)]
  have hs' := hs.ne'
  have hc' := hc.ne'
  rw [hsc, ← Real.cos_sq', Real.sqrt_sq hc.le, gDeriv2, Real.cot_eq_cos_div_sin,
    Real.tan_eq_sin_div_cos]
  field_simp

/-- 「此时 $g''(s)>0$、$g''(t)<0$」：在 $u^2+uv+v^2=1$、$0<u<v$ 下，$1-3u^2=(v-u)(v+2u)>0$，
$1-3v^2=(u-v)(u+2v)<0$。 -/
theorem gDeriv2_signs {s t : ℝ} (hs0 : 0 < s) (hst : s < t) (ht1 : t < π) (h : gDeriv s = gDeriv t) :
    0 < gDeriv2 s ∧ gDeriv2 t < 0 := by
  have ht0 : 0 < t := lt_trans hs0 hst
  have hs1 : s < π := lt_trans hst ht1
  obtain ⟨hu, huv, hv1⟩ := sin_half_lt_sin_half hs0 hst ht1
  have hq := sq_add_mul_add_sq_eq_one huv (sin_half_cubic_eq_of_gDeriv_eq hs0 hst ht1 h)
  have hv : 0 < Real.sin (t / 2) := lt_trans hu huv
  have hu1 : Real.sin (s / 2) < 1 := lt_trans huv hv1
  rw [gDeriv2_eq_sin_half hs0 hs1, gDeriv2_eq_sin_half ht0 ht1]
  have hpu : 0 < 1 - Real.sin (s / 2) ^ 2 := by nlinarith
  have hpv : 0 < 1 - Real.sin (t / 2) ^ 2 := by nlinarith
  constructor
  · apply div_pos
    · nlinarith [mul_pos (sub_pos.mpr huv) (show 0 < Real.sin (t / 2) + 2 * Real.sin (s / 2) by linarith)]
    · exact mul_pos (mul_pos two_pos hu) (Real.sqrt_pos.mpr hpu)
  · apply div_neg_of_neg_of_pos
    · nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr huv)
        (show 0 < Real.sin (s / 2) + 2 * Real.sin (t / 2) by linarith)]
    · exact mul_pos (mul_pos two_pos hv) (Real.sqrt_pos.mpr hpv)

/-- 比值公式：$\dfrac{g''(s)}{-g''(t)}=\sqrt{\dfrac{v_1}{u_1}}\dfrac{v_1+2u_1}{u_1+2v_1}$（原稿第 299 行）。 -/
theorem gDeriv2_ratio_eq {s t : ℝ} (hs0 : 0 < s) (hst : s < t) (ht1 : t < π) (h : gDeriv s = gDeriv t) :
    gDeriv2 s / (-gDeriv2 t) =
      Real.sqrt (Real.sin (t / 2) / Real.sin (s / 2)) *
        ((Real.sin (t / 2) + 2 * Real.sin (s / 2)) / (Real.sin (s / 2) + 2 * Real.sin (t / 2))) := by
  have ht0 : 0 < t := lt_trans hs0 hst
  have hs1 : s < π := lt_trans hst ht1
  obtain ⟨hu, huv, hv1⟩ := sin_half_lt_sin_half hs0 hst ht1
  have hq := sq_add_mul_add_sq_eq_one huv (sin_half_cubic_eq_of_gDeriv_eq hs0 hst ht1 h)
  have hv : 0 < Real.sin (t / 2) := lt_trans hu huv
  have hu1 : Real.sin (s / 2) < 1 := lt_trans huv hv1
  have hpu : 0 < 1 - Real.sin (s / 2) ^ 2 := by nlinarith
  have hpv : 0 < 1 - Real.sin (t / 2) ^ 2 := by nlinarith
  have hab : Real.sqrt (1 - Real.sin (s / 2) ^ 2) =
      Real.sqrt (Real.sin (t / 2) / Real.sin (s / 2)) * Real.sqrt (1 - Real.sin (t / 2) ^ 2) := by
    rw [← Real.sqrt_mul (div_nonneg hv.le hu.le)]
    congr 1
    rw [div_mul_eq_mul_div, eq_div_iff hu.ne']
    linear_combination (Real.sin (t / 2) - Real.sin (s / 2)) * hq
  have hr2 : Real.sqrt (Real.sin (t / 2) / Real.sin (s / 2)) ^ 2 * Real.sin (s / 2) =
      Real.sin (t / 2) := by
    rw [Real.sq_sqrt (div_nonneg hv.le hu.le), div_mul_cancel₀ _ hu.ne']
  have e1 : 1 - 3 * Real.sin (s / 2) ^ 2 =
      (Real.sin (t / 2) - Real.sin (s / 2)) * (Real.sin (t / 2) + 2 * Real.sin (s / 2)) := by
    linear_combination (-1 : ℝ) * hq
  have e2 : 1 - 3 * Real.sin (t / 2) ^ 2 =
      (Real.sin (s / 2) - Real.sin (t / 2)) * (Real.sin (s / 2) + 2 * Real.sin (t / 2)) := by
    linear_combination (-1 : ℝ) * hq
  rw [gDeriv2_eq_sin_half hs0 hs1, gDeriv2_eq_sin_half ht0 ht1, hab, e1, e2]
  have hr : 0 < Real.sqrt (Real.sin (t / 2) / Real.sin (s / 2)) := Real.sqrt_pos.mpr (div_pos hv hu)
  have hbq : 0 < Real.sqrt (1 - Real.sin (t / 2) ^ 2) := Real.sqrt_pos.mpr hpv
  have hu0 : Real.sin (s / 2) ≠ 0 := hu.ne'
  have hv0 : Real.sin (t / 2) ≠ 0 := hv.ne'
  have hr0 : Real.sqrt (Real.sin (t / 2) / Real.sin (s / 2)) ≠ 0 := hr.ne'
  have hb0 : Real.sqrt (1 - Real.sin (t / 2) ^ 2) ≠ 0 := hbq.ne'
  have hvu : Real.sin (t / 2) - Real.sin (s / 2) ≠ 0 := sub_ne_zero.mpr (ne_of_gt huv)
  have huv' : Real.sin (s / 2) - Real.sin (t / 2) ≠ 0 := sub_ne_zero.mpr (ne_of_lt huv)
  have hd1 : Real.sin (t / 2) + 2 * Real.sin (s / 2) ≠ 0 := by
    apply ne_of_gt; linarith
  have hd2 : Real.sin (s / 2) + 2 * Real.sin (t / 2) ≠ 0 := by
    apply ne_of_gt; linarith
  field_simp
  linear_combination (Real.sin (t / 2) - Real.sin (s / 2)) * hr2

/-- 「令 $b=v_1/u_1>1$ 平方」：比值平方减 1 的分子。原稿写成 $(b-1)(b^2-b+1)$，是笔误，正确的是
$(b-1)(b^2+b+1)$，见文件头〈检验发现〉。 -/
theorem ratio_sq_sub_one_eq (b : ℝ) :
    b * (b + 2) ^ 2 - (1 + 2 * b) ^ 2 = (b - 1) * (b ^ 2 + b + 1) := by
  ring

/-- 本模块内部：非负的 $x$ 满足 $x^2>1$ 时 $x>1$。 -/
private theorem one_lt_of_sq_gt_aux {x : ℝ} (hx : 0 ≤ x) (h : 1 < x ^ 2) : 1 < x := by
  nlinarith

/-- 「$>1$」：$b>1$ 时 $\sqrt b\,\dfrac{b+2}{1+2b}>1$（由上一条，平方后分子为正）。 -/
theorem one_lt_ratio {b : ℝ} (hb : 1 < b) : 1 < Real.sqrt b * ((b + 2) / (1 + 2 * b)) := by
  have hb0 : 0 < b := by linarith
  have hden : 0 < 1 + 2 * b := by linarith
  have hx0 : 0 ≤ Real.sqrt b * ((b + 2) / (1 + 2 * b)) :=
    mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (by linarith) hden.le)
  have hsq : (Real.sqrt b * ((b + 2) / (1 + 2 * b))) ^ 2 = b * (b + 2) ^ 2 / (1 + 2 * b) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hb0.le, div_pow]
    ring
  have hp : 0 < (b - 1) * (b ^ 2 + b + 1) := mul_pos (by linarith) (by nlinarith [sq_nonneg b])
  have hlt : 1 < b * (b + 2) ^ 2 / (1 + 2 * b) ^ 2 := by
    rw [one_lt_div (pow_pos hden 2)]
    nlinarith [ratio_sq_sub_one_eq b]
  exact one_lt_of_sq_gt_aux hx0 (by rw [hsq]; exact hlt)

/-- 「二阶变分为 $g''(s)+g''(t)>0$」：由比值 $>1$ 与 $-g''(t)>0$。 -/
theorem gDeriv2_add_pos {s t : ℝ} (hs0 : 0 < s) (hst : s < t) (ht1 : t < π) (h : gDeriv s = gDeriv t) :
    0 < gDeriv2 s + gDeriv2 t := by
  obtain ⟨hu, huv, hv1⟩ := sin_half_lt_sin_half hs0 hst ht1
  obtain ⟨hpos, hneg⟩ := gDeriv2_signs hs0 hst ht1 h
  have hR := gDeriv2_ratio_eq hs0 hst ht1 h
  have hb : 1 < Real.sin (t / 2) / Real.sin (s / 2) := (one_lt_div hu).mpr huv
  have h1 := one_lt_ratio hb
  have hu0 : Real.sin (s / 2) ≠ 0 := hu.ne'
  have hd : Real.sin (s / 2) + 2 * Real.sin (t / 2) ≠ 0 := by
    apply ne_of_gt; linarith
  have e : (Real.sin (t / 2) / Real.sin (s / 2) + 2) /
      (1 + 2 * (Real.sin (t / 2) / Real.sin (s / 2))) =
      (Real.sin (t / 2) + 2 * Real.sin (s / 2)) / (Real.sin (s / 2) + 2 * Real.sin (t / 2)) := by
    field_simp
  rw [e, ← hR] at h1
  have hneg' : 0 < -gDeriv2 t := by linarith
  rw [lt_div_iff₀ hneg'] at h1
  linarith

/-- 「沿保和方向同时微调 $s,t$……与局部极大性矛盾」：$\varphi(\varepsilon)=g(s+\varepsilon)+g(t-\varepsilon)$
在 $0$ 处一阶导数 $g'(s)-g'(t)=0$、二阶导数 $g''(s)+g''(t)>0$，所以 $0$ 不是 $\varphi$ 的局部极大点。 -/
theorem not_isLocalMax_pair {s t : ℝ} (hs0 : 0 < s) (hst : s < t) (ht1 : t < π) (h : gDeriv s = gDeriv t) :
    ¬ IsLocalMax (fun ε => gFun (s + ε) + gFun (t - ε)) 0 := by
  intro hmax
  have hs1 : s < π := lt_trans hst ht1
  have ht0 : 0 < t := lt_trans hs0 hst
  have hpos := gDeriv2_add_pos hs0 hst ht1 h
  have hA : Set.Ioo (-s) (π - s) ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
  have hB : Set.Ioo (t - π) t ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
  have hF1 : ∀ ε, 0 < s + ε → s + ε < π → 0 < t - ε → t - ε < π →
      HasDerivAt (fun ε => gFun (s + ε) + gFun (t - ε)) (gDeriv (s + ε) + -gDeriv (t - ε)) ε := by
    intro ε ha1 ha2 hb1 hb2
    exact ((hasDerivAt_gFun ha1 ha2).comp_const_add s ε).add
      ((hasDerivAt_gFun hb1 hb2).comp_const_sub t ε)
  have hG1 : ∀ ε, 0 < s + ε → s + ε < π → 0 < t - ε → t - ε < π →
      HasDerivAt (fun ε => gDeriv (s + ε) + -gDeriv (t - ε))
        (gDeriv2 (s + ε) + -(-gDeriv2 (t - ε))) ε := by
    intro ε ha1 ha2 hb1 hb2
    exact ((hasDerivAt_gDeriv ha1 ha2).comp_const_add s ε).add
      (((hasDerivAt_gDeriv hb1 hb2).comp_const_sub t ε).neg)
  have hF_ev : deriv (fun ε => gFun (s + ε) + gFun (t - ε)) =ᶠ[𝓝 (0 : ℝ)]
      fun ε => gDeriv (s + ε) + -gDeriv (t - ε) := by
    filter_upwards [hA, hB] with ε hε1 hε2
    exact (hF1 ε (by linarith [hε1.1]) (by linarith [hε1.2]) (by linarith [hε2.2])
      (by linarith [hε2.1])).deriv
  have hGd : deriv (fun ε => gDeriv (s + ε) + -gDeriv (t - ε)) 0 = gDeriv2 s + gDeriv2 t := by
    have h0 := (hG1 0 (by linarith) (by linarith) (by linarith) (by linarith)).deriv
    simp only [add_zero, sub_zero, neg_neg] at h0
    exact h0
  have hF0 : deriv (fun ε => gFun (s + ε) + gFun (t - ε)) 0 = 0 := by
    rw [(hF1 0 (by linarith) (by linarith) (by linarith) (by linarith)).deriv]
    simp only [add_zero, sub_zero]
    linarith [h]
  have hFc : ContinuousAt (fun ε => gFun (s + ε) + gFun (t - ε)) 0 :=
    ((gFun_continuous_aux.comp (continuous_const.add continuous_id)).add
      (gFun_continuous_aux.comp (continuous_const.sub continuous_id))).continuousAt
  have hkey : deriv (deriv (fun ε => gFun (s + ε) + gFun (t - ε))) 0 = gDeriv2 s + gDeriv2 t :=
    hF_ev.deriv_eq.trans hGd
  have hmin : IsLocalMin (fun ε => gFun (s + ε) + gFun (t - ε)) 0 :=
    isLocalMin_of_deriv_deriv_pos (by rw [hkey]; exact hpos) hF0 hFc
  have hEq : (fun ε => gFun (s + ε) + gFun (t - ε)) =ᶠ[𝓝 (0 : ℝ)]
      fun _ => gFun (s + 0) + gFun (t - 0) := by
    have e1 : ∀ᶠ ε in 𝓝 (0 : ℝ), gFun (s + ε) + gFun (t - ε) ≤ gFun (s + 0) + gFun (t - 0) := hmax
    have e2 : ∀ᶠ ε in 𝓝 (0 : ℝ), gFun (s + 0) + gFun (t - 0) ≤ gFun (s + ε) + gFun (t - ε) := hmin
    filter_upwards [e1, e2] with ε p q
    exact le_antisymm p q
  have hconst : deriv (deriv (fun ε => gFun (s + ε) + gFun (t - ε))) 0 = 0 := by
    rw [hEq.deriv.deriv_eq]
    simp
  linarith

/-! ### 第 296 行：紧切片上的最大点及其一阶条件 -/

/-- 「紧切片」：`gSlice S` 是紧集。 -/
theorem isCompact_gSlice (S : ℝ) : IsCompact (gSlice S) := by
  have h : gSlice S = (Set.univ.pi fun _ : Fin 4 => Set.Icc (0 : ℝ) π) ∩
      {w : Fin 4 → ℝ | ∑ i, w i = S} := by
    ext w
    simp only [gSlice, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, true_implies]
  rw [h]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

/-- 「紧切片上……的最大点」：$0\le S\le 4\pi$ 时切片非空，连续函数 `gSum` 在其上取到最大值。 -/
theorem exists_isMaxOn_gSlice {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 4 * π) :
    ∃ w ∈ gSlice S, IsMaxOn gSum (gSlice S) w := by
  have hne : (gSlice S).Nonempty := by
    refine ⟨fun _ => S / 4, fun i => ⟨by dsimp only; linarith, by dsimp only; linarith [Real.pi_pos]⟩, ?_⟩
    simp only [Fin.sum_univ_four]
    ring
  exact (isCompact_gSlice S).exists_isMaxOn hne gSum_continuous_aux.continuousOn

/-- `w` 在紧切片上取最大，且 `w i`、`w j` 都在开区间 $(0,\pi)$ 内（$i\ne j$）时，沿
$(w_i+\varepsilon,\ w_j-\varepsilon)$ 微调仍在切片里，于是 $\varepsilon\mapsto g(w_i+\varepsilon)+g(w_j-\varepsilon)$
在 $0$ 处局部极大。 -/
theorem isLocalMax_pair_of_isMaxOn {S : ℝ} {w : Fin 4 → ℝ} (hw : w ∈ gSlice S)
    (hmax : IsMaxOn gSum (gSlice S) w) {i j : Fin 4} (hij : i ≠ j)
    (hi : w i ∈ Set.Ioo 0 π) (hj : w j ∈ Set.Ioo 0 π) :
    IsLocalMax (fun ε => gFun (w i + ε) + gFun (w j - ε)) 0 := by
  have hA : Set.Ioo (-w i) (π - w i) ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (by linarith [hi.1]) (by linarith [hi.2])
  have hB : Set.Ioo (w j - π) (w j) ∈ 𝓝 (0 : ℝ) :=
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
    · have hs := sum_update_two_aux (fun x => x) w hij (w i + ε) (w j - ε)
      linarith [hw.2]
  have hle := isMaxOn_iff.mp hmax _ hpt
  have hgs : gSum (Function.update (Function.update w i (w i + ε)) j (w j - ε)) =
      gSum w - gFun (w i) - gFun (w j) + gFun (w i + ε) + gFun (w j - ε) :=
    sum_update_two_aux gFun w hij (w i + ε) (w j - ε)
  show gFun (w i + ε) + gFun (w j - ε) ≤ gFun (w i + 0) + gFun (w j - 0)
  rw [add_zero, sub_zero]
  linarith

/-- 「落于开区间 $(0,\pi)$ 内的所有坐标（内点坐标）必具相同的一阶导数」。 -/
theorem gDeriv_eq_of_isMaxOn {S : ℝ} {w : Fin 4 → ℝ} (hw : w ∈ gSlice S)
    (hmax : IsMaxOn gSum (gSlice S) w) {i j : Fin 4}
    (hi : w i ∈ Set.Ioo 0 π) (hj : w j ∈ Set.Ioo 0 π) :
    gDeriv (w i) = gDeriv (w j) := by
  by_cases hij : i = j
  · rw [hij]
  have hloc := isLocalMax_pair_of_isMaxOn hw hmax hij hi hj
  have hfi : HasDerivAt gFun (gDeriv (w i)) (w i + 0) := by
    rw [add_zero]
    exact hasDerivAt_gFun hi.1 hi.2
  have hfj : HasDerivAt gFun (gDeriv (w j)) (w j - 0) := by
    rw [sub_zero]
    exact hasDerivAt_gFun hj.1 hj.2
  have hd := (hfi.comp_const_add (w i) 0).add (hfj.comp_const_sub (w j) 0)
  have h0 := hloc.hasDerivAt_eq_zero hd
  linarith

/-- 「因此所有内点坐标必彼此相等」。 -/
theorem eq_of_isMaxOn {S : ℝ} {w : Fin 4 → ℝ} (hw : w ∈ gSlice S)
    (hmax : IsMaxOn gSum (gSlice S) w) {i j : Fin 4}
    (hi : w i ∈ Set.Ioo 0 π) (hj : w j ∈ Set.Ioo 0 π) :
    w i = w j := by
  by_contra hne
  have hij : i ≠ j := fun h => hne (by rw [h])
  have hgd := gDeriv_eq_of_isMaxOn hw hmax hi hj
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact not_isLocalMax_pair hi.1 hlt hj.2 hgd (isLocalMax_pair_of_isMaxOn hw hmax hij hi hj)
  · exact not_isLocalMax_pair hj.1 hlt hi.2 hgd.symm (isLocalMax_pair_of_isMaxOn hw hmax hij.symm hj hi)

/-! ### 第 304 行：候选值 -/

/-- 「若恰有 $m$ 个内点坐标……只可能 $2\le m\le 4$，其公共值为 $l\pi/m$」（无内点时和为 $0$）：
总和 $n\pi$ 的切片上，最大点处的 `gSum` 等于某个候选值 $m\,g(l\pi/m)$。非内点坐标是 $0$ 或 $\pi$，
那里 $g=0$；$m=1$ 时公共值是 $\pi$ 的整数倍，落不进 $(0,\pi)$。候选值 $m\,g(l\pi/m)$ 在 $m=0$ 时，Lean 中
`l * π / m` 按约定为 $0$，乘以 $m=0$ 后为 $0$，与无内点时的和 $0$ 一致。 -/
theorem exists_candidate_of_isMaxOn {n : ℕ} {w : Fin 4 → ℝ} (hw : w ∈ gSlice (n * π))
    (hmax : IsMaxOn gSum (gSlice (n * π)) w) :
    ∃ m l : ℕ, IsCandidate n m l ∧ gSum w = m * gFun (l * π / m) := by
  classical
  have hcoord : ∀ k, w k ∈ Set.Icc (0 : ℝ) π := hw.1
  have hsum : ∑ k, w k = (n : ℝ) * π := hw.2
  -- 每个坐标要么是内点，要么是 0 或 π
  have hcase : ∀ k, w k ∈ Set.Ioo (0 : ℝ) π ∨ w k = 0 ∨ w k = π := by
    intro k
    rcases (hcoord k).1.eq_or_lt with h0 | h0
    · exact Or.inr (Or.inl h0.symm)
    · rcases (hcoord k).2.eq_or_lt with h1 | h1
      · exact Or.inr (Or.inr h1)
      · exact Or.inl ⟨h0, h1⟩
  by_cases hint : ∃ i, w i ∈ Set.Ioo (0 : ℝ) π
  · obtain ⟨i0, hi0⟩ := hint
    -- 内点坐标彼此相等（`eq_of_isMaxOn`），记公共值为 `w i0`
    have hc_eq : ∀ k, w k ∈ Set.Ioo (0 : ℝ) π → w k = w i0 := fun k hk =>
      eq_of_isMaxOn hw hmax hk hi0
    have hgk : ∀ k, gFun (w k) = if w k ∈ Set.Ioo (0 : ℝ) π then gFun (w i0) else 0 := by
      intro k
      rcases hcase k with hk | hk | hk
      · rw [if_pos hk, hc_eq k hk]
      · have h1 : w k ∉ Set.Ioo (0 : ℝ) π := fun h => by
          rw [hk] at h
          exact lt_irrefl 0 h.1
        rw [if_neg h1, hk, gFun_zero]
      · have h1 : w k ∉ Set.Ioo (0 : ℝ) π := fun h => by
          rw [hk] at h
          exact lt_irrefl π h.2
        rw [if_neg h1, hk, gFun_pi]
    have hsplit : ∀ k, w k = (if w k ∈ Set.Ioo (0 : ℝ) π then (1 : ℝ) else 0) * w i0 +
        (if w k = π then (1 : ℝ) else 0) * π := by
      intro k
      rcases hcase k with hk | hk | hk
      · have h2 : ¬ w k = π := ne_of_lt hk.2
        rw [if_pos hk, if_neg h2, hc_eq k hk]
        ring
      · have h1 : w k ∉ Set.Ioo (0 : ℝ) π := fun h => by
          rw [hk] at h
          exact lt_irrefl 0 h.1
        have h2 : ¬ w k = π := by
          rw [hk]
          exact Real.pi_ne_zero.symm
        rw [if_neg h1, if_neg h2, hk]
        ring
      · have h1 : w k ∉ Set.Ioo (0 : ℝ) π := fun h => by
          rw [hk] at h
          exact lt_irrefl π h.2
        rw [if_neg h1, if_pos hk, hk]
        ring
    obtain ⟨I, hI⟩ : ∃ I : Finset (Fin 4), I = Finset.univ.filter (fun k => w k ∈ Set.Ioo (0 : ℝ) π) :=
      ⟨_, rfl⟩
    obtain ⟨P, hP⟩ : ∃ P : Finset (Fin 4), P = Finset.univ.filter (fun k => w k = π) := ⟨_, rfl⟩
    have hcardI : (I.card : ℝ) = ∑ k, (if w k ∈ Set.Ioo (0 : ℝ) π then (1 : ℝ) else 0) := by
      rw [hI, Finset.card_filter]
      push_cast
      rfl
    have hcardP : (P.card : ℝ) = ∑ k, (if w k = π then (1 : ℝ) else 0) := by
      rw [hP, Finset.card_filter]
      push_cast
      rfl
    -- 角和的分解：n π = m c + p π
    have hEq : (n : ℝ) * π = (I.card : ℝ) * w i0 + (P.card : ℝ) * π := by
      rw [← hsum]
      calc ∑ k, w k = ∑ k, ((if w k ∈ Set.Ioo (0 : ℝ) π then (1 : ℝ) else 0) * w i0 +
            (if w k = π then (1 : ℝ) else 0) * π) := Finset.sum_congr rfl fun k _ => hsplit k
        _ = (I.card : ℝ) * w i0 + (P.card : ℝ) * π := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← hcardI, ← hcardP]
    -- 总和 gSum 只来自内点
    have hgS : gSum w = (I.card : ℝ) * gFun (w i0) := by
      unfold gSum
      calc ∑ k, gFun (w k) = ∑ k, (if w k ∈ Set.Ioo (0 : ℝ) π then (1 : ℝ) else 0) * gFun (w i0) :=
            Finset.sum_congr rfl fun k _ => by
              rw [hgk k]
              split_ifs <;> simp
        _ = (∑ k, (if w k ∈ Set.Ioo (0 : ℝ) π then (1 : ℝ) else 0)) * gFun (w i0) :=
            (Finset.sum_mul _ _ _).symm
        _ = (I.card : ℝ) * gFun (w i0) := by rw [← hcardI]
    have hmI4 : I.card ≤ 4 := by
      have := Finset.card_le_univ I
      simpa using this
    have hmI_pos : 0 < I.card := by
      apply Finset.card_pos.mpr
      exact ⟨i0, by rw [hI, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hi0⟩⟩
    have hc_pos : 0 < w i0 := hi0.1
    have hc_lt : w i0 < π := hi0.2
    -- 内点数不能是 1：那时 c = (n-p)π 落不进 (0,π)
    have hm1 : I.card ≠ 1 := by
      intro h1
      rw [h1] at hEq
      push_cast at hEq
      have hA : (0 : ℝ) < (n : ℝ) - P.card := by nlinarith [Real.pi_pos]
      have hB : (n : ℝ) - P.card < 1 := by nlinarith [Real.pi_pos]
      have hA' : P.card < n := by exact_mod_cast (show (P.card : ℝ) < n by linarith)
      have hB' : n < P.card + 1 := by exact_mod_cast (show (n : ℝ) < P.card + 1 by linarith)
      omega
    have hm2 : 2 ≤ I.card := by omega
    have hpn : P.card ≤ n := by
      have hmc : (0 : ℝ) ≤ (I.card : ℝ) * w i0 := mul_nonneg (Nat.cast_nonneg _) hc_pos.le
      have : (P.card : ℝ) ≤ n := by nlinarith [Real.pi_pos]
      exact_mod_cast this
    obtain ⟨l, hl⟩ : ∃ l : ℕ, l = n - P.card := ⟨_, rfl⟩
    have hl_cast : (l : ℝ) = (n : ℝ) - P.card := by
      rw [hl, Nat.cast_sub hpn]
    have hmc_eq : (I.card : ℝ) * w i0 = (l : ℝ) * π := by
      rw [hl_cast]
      linear_combination (-1 : ℝ) * hEq
    have hl_pos : 0 < l := by
      have h' : (0 : ℝ) < (I.card : ℝ) * w i0 :=
        mul_pos (by exact_mod_cast hmI_pos) hc_pos
      have : (0 : ℝ) < (l : ℝ) := by nlinarith [Real.pi_pos]
      exact_mod_cast this
    have hlm : l < I.card := by
      have h' : (I.card : ℝ) * w i0 < (I.card : ℝ) * π :=
        mul_lt_mul_of_pos_left hc_lt (by exact_mod_cast hmI_pos)
      have : (l : ℝ) < I.card := by nlinarith [Real.pi_pos]
      exact_mod_cast this
    have hln : l ≤ n := by omega
    refine ⟨I.card, l, Or.inr ⟨hm2, hmI4, by omega, hlm, hln⟩, ?_⟩
    have hc_eq' : w i0 = (l : ℝ) * π / (I.card : ℝ) := by
      rw [eq_div_iff (by exact_mod_cast hmI_pos.ne')]
      linear_combination hmc_eq
    rw [hgS, hc_eq']
  · push_neg at hint
    refine ⟨0, 0, Or.inl rfl, ?_⟩
    have h0 : gSum w = 0 := by
      unfold gSum
      apply Finset.sum_eq_zero
      intro k _
      rcases hcase k with hk | hk | hk
      · exact absurd hk (hint k)
      · rw [hk, gFun_zero]
      · rw [hk, gFun_pi]
    rw [h0]
    simp

/-- 曲率比较的结论：总和为 $n\pi$ 的任一点，`gSum` 不超过某个候选值。命题 4.1（$n\le 2$）与第 4' 节
（$n\le 3$）都用这一条。`m = 0` 时候选值 $m\,g(l\pi/m)$ 为 $0$（Lean 中 `l * π / m` 按约定为 $0$，乘以 $m=0$ 后仍为 $0$），结论不受影响。 -/
theorem gSum_le_candidate {n : ℕ} {w : Fin 4 → ℝ} (hw : w ∈ gSlice (n * π)) :
    ∃ m l : ℕ, IsCandidate n m l ∧ gSum w ≤ m * gFun (l * π / m) := by
  have hle4 : (n : ℝ) * π ≤ 4 * π := by
    have hs : ∑ i, w i = (n : ℝ) * π := hw.2
    have hb : ∑ i, w i ≤ ∑ _i : Fin 4, π := Finset.sum_le_sum fun i _ => (hw.1 i).2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
    norm_num at hb
    linarith
  obtain ⟨w', hw', hmax'⟩ := exists_isMaxOn_gSlice (by positivity) hle4
  obtain ⟨m, l, hc, heq⟩ := exists_candidate_of_isMaxOn hw' hmax'
  refine ⟨m, l, hc, ?_⟩
  have h1 : gSum w ≤ gSum w' := isMaxOn_iff.mp hmax' w hw
  rw [heq] at h1
  exact h1

/-! ### 第 306 至 312 行：候选值表 -/

/-- 表中 $m=2$：$2g(\pi/2)=4C$。 -/
theorem candidate_two_one : 2 * gFun (π / 2) = 4 * lobachevsky (π / 4) := by
  rw [gFun_pi_div_two]
  ring

/-- 表中 $m=3,l=1$：$3g(\pi/3)=3B$。 -/
theorem candidate_three_one : 3 * gFun (π / 3) = 3 * lobachevsky (π / 3) := by
  rw [gFun_pi_div_three, lobachevsky_pi_div_three]

/-- 表中 $m=3,l=2$：$3g(2\pi/3)=12B=8A$。 -/
theorem candidate_three_two :
    3 * gFun (2 * π / 3) = 12 * lobachevsky (π / 3) ∧
      12 * lobachevsky (π / 3) = 8 * lobachevsky (π / 6) := by
  have hL : lobachevsky (2 * π / 3) = -lobachevsky (π / 3) := by
    rw [show 2 * π / 3 = -(π / 3) + π by ring, lobachevsky_add_pi, lobachevsky_neg]
  have hg : gFun (2 * π / 3) = 4 * lobachevsky (π / 3) := by
    unfold gFun
    rw [show 2 * π / 3 / 2 = π / 3 by ring, hL]
    ring
  refine ⟨by rw [hg]; ring, ?_⟩
  rw [lobachevsky_pi_div_three]
  ring

/-- 表中 $m=4,l=1$：$4g(\pi/4)=8(\Lambda(\pi/8)-C)$。 -/
theorem candidate_four_one : 4 * gFun (π / 4) = 8 * (lobachevsky (π / 8) - lobachevsky (π / 4)) := by
  unfold gFun
  rw [show π / 4 / 2 = π / 8 by ring]
  ring

/-- 表中 $m=4,l=2$：$4g(\pi/2)=8C$。 -/
theorem candidate_four_two : 4 * gFun (π / 2) = 8 * lobachevsky (π / 4) := by
  rw [gFun_pi_div_two]
  ring

/-- 「由全局界 $|\Lambda|\le A$ 与前述有理界，表中每项均严格小于 $41/10$」：五个候选逐项。 -/
theorem candidate_table_lt :
    4 * lobachevsky (π / 4) < 41 / 10 ∧
    3 * lobachevsky (π / 3) < 41 / 10 ∧
    8 * lobachevsky (π / 6) < 41 / 10 ∧
    8 * (lobachevsky (π / 8) - lobachevsky (π / 4)) < 41 / 10 ∧
    8 * lobachevsky (π / 4) < 41 / 10 := by
  have hC := lobachevsky_pi_div_four_lt
  have hB := lobachevsky_pi_div_three_lt
  have hA := lobachevsky_pi_div_six_lt
  have hC0 := zero_lt_lobachevsky_pi_div_four
  have hL8 := abs_lobachevsky_le (π / 8)
  have hL8' := le_abs_self (lobachevsky (π / 8))
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- 汇总：总和 $n\pi$、$n\le 2$ 时，每个候选值严格小于 $41/10$（`m = 0` 时候选值为 $0$：Lean 中 `l * π / m` 按约定为 $0$，乘以 $m=0$ 后仍为 $0$）。 -/
theorem candidate_lt {n m l : ℕ} (hn : n ≤ 2) (h : IsCandidate n m l) :
    (m : ℝ) * gFun (l * π / m) < 41 / 10 := by
  obtain ⟨T1, T2, T3, T4, T5⟩ := candidate_table_lt
  have h42 : 4 * gFun (2 * π / 4) = 8 * lobachevsky (π / 4) := by
    rw [show (2 : ℝ) * π / 4 = π / 2 by ring]
    exact candidate_four_two
  rcases h with rfl | ⟨hm2, hm4, hl1, hlm, hln⟩
  · norm_num
  · have hl2 : l ≤ 2 := le_trans hln hn
    interval_cases m <;> interval_cases l <;> first
      | omega
      | (norm_num; linarith [candidate_two_one, candidate_three_one, candidate_three_two.1,
          candidate_three_two.2, candidate_four_one, candidate_four_two, h42])

/-- 曲率比较给出的界：总和 $n\pi$（$n\le 2$）且四个角和都在 $[0,\pi]$ 时，$\sum g(w_i) < 41/10$
（原稿第 296 至 312 行的结论）。 -/
theorem gSum_lt_of_le_two {n : ℕ} (hn : n ≤ 2) {w : Fin 4 → ℝ} (hw : w ∈ gSlice (n * π)) :
    gSum w < 41 / 10 := by
  obtain ⟨m, l, hc, hle⟩ := gSum_le_candidate hw
  exact lt_of_le_of_lt hle (candidate_lt hn hc)

end LinearVolumeBound
