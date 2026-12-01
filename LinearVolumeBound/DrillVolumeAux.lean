module

public import LinearVolumeBound.Section9Drilling
public import LinearVolumeBound.KnotPremises

/-!
# 钻孔体积增量的辅助论证：HK05 定理 6.5 的证明照搬到带尖点情形

**这是辅助论证，不进正文**：本文件不加进 `LinearVolumeBound.lean` 的汇总导入，不接主链，不改作者字段
`GeomAuthor.drill_volume_increment`。它检验的是文献核对报告的路线：把 Hodgson–Kerckhoff 2005（下称 HK05，
arXiv math/0204345v1，页码为预印本页码）定理 6.5 的上界证明（第 41–42 页）照搬到被钻流形另有尖点的情形，
所需输入由 Futer–Purcell–Schleimer 2022（下称 FPS，arXiv 1907.13502v4）给出。

## 证了什么

- 定义照 HK05 原文：`hkH`（式 (38)）、`hkG`（式 (40)）、`hkGt`（式 (41)）、`hkh`（引理 5.2 证明，第 32 页）、
  `hkHderiv`（$H'$ 的闭式）、`hkVolIntegrand`（式 (48) 右端被积函数）。
- 代数：`hasDerivAt_hkH`（$H'$ 用导数证）、`hkG_eq`、`hkGt_eq`（式 (40)、(41) 两种写法相等）、`hkH_sub_hkGt_pos`
  （第 42 页 $H-\tilde G>0$）、`hkVolIntegrand_eq`（被积函数等于 $\frac k4N/D$）、`hkh_eq_hkB`、`hkh_eq_tubeH1`。
- 比较论证：`hk_volume_upper`（式 (48) 右半，HK 被积函数形式）、`hk_volume_upper_ND`（$\frac k4\int N/D$ 形式）。
- 对接：`hk_drill_volume_increment`，结论形状同 `drill_volume_increment`，但 $z_0\ge\tanh(0.531)$（照 HK），不放宽到
  $\sqrt{\sqrt5-2}$。

## 覆盖范围

本文件检验的是「文献输入 ⇒ 作者的积分界」这一步，不是作者第 680 行的极限论证（那段仍未验证）。带尖点情形的
文献输入来自 FPS 定理 5.14，它要求 $\ell\le0.15601=h(\operatorname{artanh}(1/\sqrt3))/(2\pi)$（FPS 第 28 页），
即 $z_0\ge1/\sqrt3$。所以这条文献路线支持的范围是 $z_0\ge1/\sqrt3$；作者字段的 $z_0\in[\sqrt{\sqrt5-2},1/\sqrt3)$
（$\ell\in(0.15601,0.16229]$）不在文献路线支持之内。主链只在 $\ell\le L\approx0.1438$、$z_0>16/25$ 处用这条字段
（`Proposition91.lean` 的 `drill_increment_lt`），落在支持范围内。

## 显式假设（`hk_volume_upper` 的参数）与出处

参数化照 HK05 第 41 页定理 6.5 的证明：$t=\alpha^2$，$t\in[0,\hat t]$，$t=0$ 是完备带尖点结构（钻孔后），
$t=\hat t$ 是锥角 $2\pi$（钻孔前）。$u=\alpha/\ell$（第 33 页），$z=\tanh\rho$，$\rho=h^{-1}(\alpha\ell)$（第 33–34 页）。

- `schlafli`：$dV/dt=-1/(4u)$，HK05 式 (49)（第 41 页，由式 (23) Schläfli 公式 $dV=-\frac12\ell\,d\alpha$ 换元）。
  HK05 自己引 Cooper–Hodgson–Kerckhoff 锥流形专著 [12, Theorem 3.20]；带完整尖点锥流形是否在那里覆盖：待查。
- `V_cont`：$V$ 在 $[0,\hat t]$ 上连续。HK05 定理 6.5 的「smooth family of hyperbolic cone-manifolds with cone angles
  $0\le\alpha\le2\pi$」与证明末「integrate over the interval $0\le t\le\hat t$」（第 42 页）隐含；带尖点情形的
  形变族出处是 FPS 定理 5.14，$t=0$ 端体积连续的明文出处：待查。
- `u_def`：$u=H(z)\,t$，HK05 式 (43)（第 35 页），定理 6.5 证明重述于第 41 页。纯定义关系。
- `du_le`：$du/dt\le\tilde G(z)$，HK05 式 (42) 上半（命题 5.6，第 34 页）；带尖点情形：FPS 引理 6.7（第 32 页，
  引 HK 2008 第 1079 页）加 FPS 推论 4.25。
- `z_diff`：$z$ 在 $(0,\hat t)$ 上可微。HK05 第 35 页「Recall that $z(t)$ is a smooth function of $t$」；带尖点情形同
  FPS 定理 5.14 的光滑形变族。
- `z_cont`、`z_zero`：$z$ 在 $[0,\hat t]$ 上连续，$z(0)=1$。HK05 第 35 页「approaches 1 as $t$ approaches 0」、
  第 42 页「the values of $z$ decrease from $z(0)=1$」。
- `z_tanh`：$t\in(0,\hat t]$ 时 $z(t)=\tanh\rho(t)$，$\rho(t)\ge0.531$。HK05 第 33 页 $\rho=h^{-1}(\alpha\ell)$ 的定义
  与引理 5.2（$h^{-1}$ 取值 $\ge0.531$），条件 $\alpha\ell\le h_{\max}$ 来自定理 6.5 的假设；带尖点情形：
  FPS 定理 5.14（$A'(t)>0$ 推出 $\alpha\ell\le2\pi\ell\le h_{\max}$，(2) 管半径下界）。

对接定理另加 `rho_hat`：$h(\hat\rho)=2\pi\hat\ell$，HK05 定理 6.5 陈述中 $\hat z=\tanh\hat\rho$ 的定义（第 41 页）。
-/

@[expose] public section

namespace LinearVolumeBound

namespace DrillVolumeAux

open Real MeasureTheory intervalIntegral Set Filter Topology

/-- HK05 式 (38)（第 34 页）：$H(z)=1/h(\rho)=(1+z^2)/(3.3957\,z(1-z^2))$，$k=3.3957$ 即 `tubeK`。 -/
noncomputable def hkH (z : ℝ) : ℝ := (1 + z ^ 2) / (tubeK * z * (1 - z ^ 2))

/-- HK05 式 (40)（第 34 页）：$G(z)=(1+z^2)/(6.7914\,z^3)$，$6.7914=2k$。 -/
noncomputable def hkG (z : ℝ) : ℝ := (1 + z ^ 2) / (2 * tubeK * z ^ 3)

/-- HK05 式 (41)（第 34 页）：$\tilde G(z)=(1+z^2)^2/(6.7914\,z^3(3-z^2))$。 -/
noncomputable def hkGt (z : ℝ) : ℝ := (1 + z ^ 2) ^ 2 / (2 * tubeK * z ^ 3 * (3 - z ^ 2))

/-- HK05 引理 5.2 的证明（第 32 页）：$h(r)=3.3957\tanh r\,(\cosh^2r-\sinh^2r)/(\cosh^2r+\sinh^2r)$。 -/
noncomputable def hkh (r : ℝ) : ℝ :=
  tubeK * Real.tanh r * (Real.cosh r ^ 2 - Real.sinh r ^ 2) / (Real.cosh r ^ 2 + Real.sinh r ^ 2)

/-- $H'(z)=(z^4+4z^2-1)/(k z^2(1-z^2)^2)$（HK05 未写出闭式，此处为常规补全；`hasDerivAt_hkH` 验证）。 -/
noncomputable def hkHderiv (z : ℝ) : ℝ := (z ^ 4 + 4 * z ^ 2 - 1) / (tubeK * z ^ 2 * (1 - z ^ 2) ^ 2)

/-- HK05 式 (48) 右端的被积函数 $H'(z)/(4H(z)(H(z)-\tilde G(z)))$（第 40 页）。 -/
noncomputable def hkVolIntegrand (z : ℝ) : ℝ := hkHderiv z / (4 * hkH z * (hkH z - hkGt z))

private lemma tubeK_pos' : 0 < tubeK := by unfold tubeK; norm_num

private lemma tanh_eq_one_sub (x : ℝ) : Real.tanh x = 1 - 2 / (Real.exp x ^ 2 + 1) := by
  have hE := Real.exp_pos x
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  field_simp
  ring

private lemma tanh_le_tanh {a b : ℝ} (h : a ≤ b) : Real.tanh a ≤ Real.tanh b := by
  rw [tanh_eq_one_sub, tanh_eq_one_sub]
  have hab : Real.exp a ^ 2 ≤ Real.exp b ^ 2 :=
    pow_le_pow_left₀ (Real.exp_pos a).le (Real.exp_le_exp.2 h) 2
  have h2 : 2 / (Real.exp b ^ 2 + 1) ≤ 2 / (Real.exp a ^ 2 + 1) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  linarith

theorem hkG_eq {z : ℝ} (hz : z ≠ 0) (hz1 : 1 - z ^ 2 ≠ 0) :
    hkG z = hkH z * (1 - z ^ 2) / (2 * z ^ 2) := by
  have hk := tubeK_pos'.ne'
  unfold hkG hkH
  field_simp

theorem hkGt_eq {z : ℝ} (hz : z ≠ 0) (hz1 : 1 - z ^ 2 ≠ 0) (hz3 : 3 - z ^ 2 ≠ 0) :
    hkGt z = hkH z * (1 - z ^ 2) * (1 + z ^ 2) / (2 * z ^ 2 * (3 - z ^ 2)) := by
  have hk := tubeK_pos'.ne'
  unfold hkGt hkH
  field_simp

theorem hasDerivAt_hkH {z : ℝ} (hz : z ≠ 0) (hz1 : 1 - z ^ 2 ≠ 0) :
    HasDerivAt hkH (hkHderiv z) z := by
  have hk := tubeK_pos'.ne'
  have hnum := (hasDerivAt_const z (1 : ℝ)).add (hasDerivAt_pow 2 z)
  have hden := ((hasDerivAt_id' z).const_mul tubeK).mul
    ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_pow 2 z))
  have hq := hnum.div hden (mul_ne_zero (mul_ne_zero hk hz) hz1)
  convert hq using 1
  · funext w
    simp [hkH]
  · unfold hkHderiv
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
    field_simp
    ring

theorem hkH_pos {z : ℝ} (hz : 0 < z) (hz1 : z < 1) : 0 < hkH z := by
  have hk := tubeK_pos'
  have h1 : 0 < 1 - z ^ 2 := by nlinarith
  unfold hkH
  positivity

theorem hkH_sub_hkGt_eq {z : ℝ} (hz : z ≠ 0) (hz1 : 1 - z ^ 2 ≠ 0) (hz3 : 3 - z ^ 2 ≠ 0) :
    hkH z - hkGt z =
      (1 + z ^ 2) * (6 * z ^ 2 - z ^ 4 - 1) / (2 * tubeK * z ^ 3 * (1 - z ^ 2) * (3 - z ^ 2)) := by
  have hk := tubeK_pos'.ne'
  unfold hkH hkGt
  field_simp
  ring

/-- 本文件的数值门槛：$\tanh(0.531)>0.486$，由 $e>2.7182818283$ 与 $e^x\ge1+x+x^2/2$ 得。 -/
theorem tanh_0531_gt : (486 / 1000 : ℝ) < Real.tanh (531 / 1000) := by
  have hE := Real.exp_pos (531 / 1000)
  have hsq : Real.exp (531 / 1000) ^ 2 = Real.exp 1 * Real.exp (62 / 1000) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    norm_num
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 62 / 1000 by norm_num)
  have hbig : (1486 / 514 : ℝ) < Real.exp (531 / 1000) ^ 2 := by
    rw [hsq]
    have h2 : (0 : ℝ) < 1 + 62 / 1000 + (62 / 1000) ^ 2 / 2 := by norm_num
    calc (1486 / 514 : ℝ) < 2.7182818283 * (1 + 62 / 1000 + (62 / 1000) ^ 2 / 2) := by norm_num
      _ ≤ Real.exp 1 * Real.exp (62 / 1000) := by
        apply mul_le_mul he1.le he2 h2.le (Real.exp_pos 1).le
  have htanh : Real.tanh (531 / 1000) =
      (Real.exp (531 / 1000) ^ 2 - 1) / (Real.exp (531 / 1000) ^ 2 + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    field_simp
  rw [htanh, lt_div_iff₀ (by positivity)]
  nlinarith

/-- $z\ge\tanh(0.531)$ 时 $z^2>0.236$，用于 $6z^2-z^4-1>0$ 与 $z\ge\sqrt{\sqrt5-2}$。 -/
private lemma sq_gt_of_ge_tanh {z : ℝ} (hz : Real.tanh (531 / 1000) ≤ z) : (236 / 1000 : ℝ) < z ^ 2 := by
  have h := tanh_0531_gt
  nlinarith

private lemma six_sub_pos {z : ℝ} (h0 : (236 / 1000 : ℝ) < z ^ 2) (h1 : z ^ 2 < 4) :
    0 < 6 * z ^ 2 - z ^ 4 - 1 := by
  nlinarith [mul_pos (sub_pos.2 h0) (sub_pos.2 h1)]

/-- HK05 第 42 页：「for such values of $z$, $H(z)-\tilde G(z)$ is positive」，此处在 $z\ge\tanh(0.531)$ 上直接代数证明。 -/
theorem hkH_sub_hkGt_pos {z : ℝ} (hz : Real.tanh (531 / 1000) ≤ z) (hz1 : z < 1) :
    0 < hkH z - hkGt z := by
  have hk := tubeK_pos'
  have hs := sq_gt_of_ge_tanh hz
  have hz0 : 0 < z := by nlinarith [tanh_0531_gt]
  have hw1 : z ^ 2 < 1 := by nlinarith
  have hq := six_sub_pos hs (by linarith)
  rw [hkH_sub_hkGt_eq hz0.ne' (by linarith) (by linarith)]
  have h1 : 0 < 1 - z ^ 2 := by linarith
  have h3 : 0 < 3 - z ^ 2 := by linarith
  positivity

/-- 式 (48) 右端被积函数等于原稿的 $\frac k4N/D$（文献核对报告问题 2 第 5 项的手算，此处机器验证）。 -/
theorem hkVolIntegrand_eq {z : ℝ} (hz : z ≠ 0) (hz1 : 1 - z ^ 2 ≠ 0) (hz3 : 3 - z ^ 2 ≠ 0) :
    hkVolIntegrand z = tubeK / 4 * (hkN z / hkD z) := by
  have hk := tubeK_pos'.ne'
  have hp : 1 + z ^ 2 ≠ 0 := by positivity
  unfold hkVolIntegrand
  rw [hkH_sub_hkGt_eq hz hz1 hz3]
  unfold hkHderiv hkH hkN hkD
  field_simp

/-- HK05 引理 5.2 的证明：$h(r)=3.3957\,z(1-z^2)/(1+z^2)$，$z=\tanh r$，即原稿的 $B$。 -/
theorem hkh_eq_hkB (r : ℝ) : hkh r = hkB (Real.tanh r) := by
  have hc := Real.cosh_pos r
  unfold hkh hkB
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp

/-- $h$ 与第 8 节的 $h_1(r)=k\tanh r/\cosh 2r$ 是同一函数。 -/
theorem hkh_eq_tubeH1 (r : ℝ) : hkh r = tubeH1 r := by
  unfold hkh tubeH1
  rw [Real.cosh_sq_sub_sinh_sq, ← Real.cosh_two_mul, mul_one]

private noncomputable def hkNDIntegrand (w : ℝ) : ℝ := tubeK / 4 * (hkN w / hkD w)

private lemma hkD_ne_zero {w : ℝ} (hw : w ∈ Ioo (486 / 1000 : ℝ) 2) : hkD w ≠ 0 := by
  obtain ⟨h0, h1⟩ := hw
  have hs0 : (236 / 1000 : ℝ) < w ^ 2 := by nlinarith
  have hs1 : w ^ 2 < 4 := by nlinarith
  unfold hkD
  have := six_sub_pos hs0 hs1
  positivity

private lemma continuousOn_hkNDIntegrand : ContinuousOn hkNDIntegrand (Ioo (486 / 1000 : ℝ) 2) := by
  unfold hkNDIntegrand hkN
  refine ContinuousOn.mul continuousOn_const (ContinuousOn.div (by fun_prop) (by unfold hkD; fun_prop) ?_)
  exact fun w hw => hkD_ne_zero hw

private lemma hasDerivAt_tailIntegral {y : ℝ} (hy : y ∈ Ioo (486 / 1000 : ℝ) 2) :
    HasDerivAt (fun x => ∫ w in x..1, hkNDIntegrand w) (-hkNDIntegrand y) y := by
  have hS : IsOpen (Ioo (486 / 1000 : ℝ) 2) := isOpen_Ioo
  have hsub : uIcc y 1 ⊆ Ioo (486 / 1000 : ℝ) 2 := by
    obtain ⟨h0, h1⟩ := hy
    intro w hw
    rcases uIcc_subset_Icc ⟨h0.le, h1.le⟩ ⟨by norm_num, by norm_num⟩ |>.trans
      (Icc_subset_Icc le_rfl le_rfl) hw with ⟨hw0, hw1⟩
    refine ⟨?_, ?_⟩
    · rcases le_total y 1 with h | h
      · rw [uIcc_of_le h] at hw; linarith [hw.1]
      · rw [uIcc_of_ge h] at hw; linarith [hw.1]
    · rcases le_total y 1 with h | h
      · rw [uIcc_of_le h] at hw; linarith [hw.2]
      · rw [uIcc_of_ge h] at hw; linarith [hw.2]
  exact integral_hasDerivAt_left ((continuousOn_hkNDIntegrand.mono hsub).intervalIntegrable)
    (continuousOn_hkNDIntegrand.stronglyMeasurableAtFilter hS y hy)
    (continuousOn_hkNDIntegrand.continuousAt (hS.mem_nhds hy))

/-- 比较论证（HK05 定理 6.5 证明，第 41–42 页，式 (49)–(52) 与随后的积分、换元），结论写成 $\frac k4N/D$ 形式。
证明不用分离变量后的式 (51)，而是证 $W(t)=V(t)+\int_{z(t)}^1\frac k4N/D$ 在 $[0,\hat t]$ 上单调不减：$W'\ge0$ 恰是
式 (42) 上半乘以正数 $4H(H-\tilde G)t$ 后的形式；$t=0$ 端由 `V_cont`、`z_cont` 处理，不必取极限（常规补全）。 -/
theorem hk_volume_upper_ND {V z u ρ : ℝ → ℝ} {tHat : ℝ} (htHat : 0 < tHat)
    (schlafli : ∀ t ∈ Ioo 0 tHat, HasDerivAt V (-(1 / (4 * u t))) t)
    (V_cont : ContinuousOn V (Icc 0 tHat))
    (u_def : ∀ t ∈ Ioc 0 tHat, u t = hkH (z t) * t)
    (du_le : ∀ t ∈ Ioo 0 tHat, deriv u t ≤ hkGt (z t))
    (z_diff : ∀ t ∈ Ioo 0 tHat, DifferentiableAt ℝ z t)
    (z_cont : ContinuousOn z (Icc 0 tHat))
    (z_zero : z 0 = 1)
    (z_tanh : ∀ t ∈ Ioc 0 tHat, 531 / 1000 ≤ ρ t ∧ z t = Real.tanh (ρ t)) :
    V 0 - V tHat ≤ tubeK / 4 * ∫ w in z tHat..1, hkN w / hkD w := by
  have hlow := tanh_0531_gt
  have z_range : ∀ t ∈ Ioc 0 tHat, Real.tanh (531 / 1000) ≤ z t ∧ z t < 1 := by
    intro t ht
    obtain ⟨hρ, hzt⟩ := z_tanh t ht
    rw [hzt]
    exact ⟨tanh_le_tanh hρ, Real.tanh_lt_one _⟩
  have z_mem : ∀ t ∈ Icc 0 tHat, z t ∈ Ioo (486 / 1000 : ℝ) 2 := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, z_zero]; norm_num
    · obtain ⟨h1, h2⟩ := z_range t ⟨h, ht.2⟩
      exact ⟨by linarith, by linarith⟩
  set Φ : ℝ → ℝ := fun x => ∫ w in x..1, hkNDIntegrand w with hΦ
  have Φ_cont : ContinuousOn Φ (Ioo (486 / 1000 : ℝ) 2) :=
    fun y hy => (hasDerivAt_tailIntegral hy).continuousAt.continuousWithinAt
  set W : ℝ → ℝ := fun t => V t + Φ (z t) with hW
  have W_deriv : ∀ t ∈ Ioo 0 tHat,
      HasDerivAt W (-(1 / (4 * u t)) + -hkNDIntegrand (z t) * deriv z t) t := by
    intro t ht
    have hz := (z_diff t ht).hasDerivAt
    have hΦd := hasDerivAt_tailIntegral (z_mem t (Ioo_subset_Icc_self ht))
    exact (schlafli t ht).add (hΦd.comp t hz)
  have W_mono : MonotoneOn W (Icc 0 tHat) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 tHat) ?_ ?_ ?_
    · exact V_cont.add (Φ_cont.comp z_cont fun t ht => z_mem t ht)
    · rw [interior_Icc]
      exact fun t ht => (W_deriv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(W_deriv t ht).deriv]
      obtain ⟨ht0, ht1⟩ := ht
      obtain ⟨hzl, hz1⟩ := z_range t ⟨ht0, ht1.le⟩
      have hz0 : 0 < z t := by linarith
      have hs := sq_gt_of_ge_tanh hzl
      have hw1 : z t ^ 2 < 1 := by nlinarith
      have hHpos := hkH_pos hz0 hz1
      have hdpos := hkH_sub_hkGt_pos hzl hz1
      have hHd := hasDerivAt_hkH hz0.ne' (show 1 - z t ^ 2 ≠ 0 by linarith)
      have hu_eq : u =ᶠ[𝓝 t] fun s => hkH (z s) * s := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨ht0, ht1⟩] with s hs
        exact u_def s ⟨hs.1, hs.2.le⟩
      have hu_deriv : HasDerivAt u (hkHderiv (z t) * deriv z t * t + hkH (z t) * 1) t := by
        have := (hHd.comp t (z_diff t ⟨ht0, ht1⟩).hasDerivAt).mul (hasDerivAt_id' t)
        exact (this.congr_of_eventuallyEq hu_eq)
      have hdu := du_le t ⟨ht0, ht1⟩
      rw [hu_deriv.deriv] at hdu
      have hfz : hkNDIntegrand (z t) = hkVolIntegrand (z t) := by
        unfold hkNDIntegrand
        rw [hkVolIntegrand_eq hz0.ne' (by linarith) (by linarith)]
      rw [hfz, u_def t ⟨ht0, ht1.le⟩]
      unfold hkVolIntegrand
      set H := hkH (z t)
      set Hd := hkHderiv (z t)
      set d := H - hkGt (z t) with hd
      set zd := deriv z t
      have key : Hd * zd * t ≤ -d := by rw [hd]; linarith
      have hexpr : -(1 / (4 * (H * t))) + -(Hd / (4 * H * d)) * zd = (-d - Hd * zd * t) / (4 * H * d * t) := by
        field_simp
        ring
      rw [hexpr]
      apply div_nonneg (by linarith)
      positivity
  have hmono := W_mono ⟨le_rfl, htHat.le⟩ ⟨htHat.le, le_rfl⟩ htHat.le
  simp only [hW, hΦ, z_zero, integral_same] at hmono
  have hfold : tubeK / 4 * ∫ w in z tHat..1, hkN w / hkD w = ∫ w in z tHat..1, hkNDIntegrand w := by
    unfold hkNDIntegrand
    rw [intervalIntegral.integral_const_mul]
  rw [hfold]
  linarith

/-- HK05 定理 6.5 式 (48) 右半：$\Delta V\le\int_{\hat z}^1H'/(4H(H-\tilde G))\,dz$，$\hat z=z(\hat t)$。
被积函数在 $z=1$ 处按 Lean 的除零约定取 $0$，与 $\frac k4N/D$ 只差一个零测点。 -/
theorem hk_volume_upper {V z u ρ : ℝ → ℝ} {tHat : ℝ} (htHat : 0 < tHat)
    (schlafli : ∀ t ∈ Ioo 0 tHat, HasDerivAt V (-(1 / (4 * u t))) t)
    (V_cont : ContinuousOn V (Icc 0 tHat))
    (u_def : ∀ t ∈ Ioc 0 tHat, u t = hkH (z t) * t)
    (du_le : ∀ t ∈ Ioo 0 tHat, deriv u t ≤ hkGt (z t))
    (z_diff : ∀ t ∈ Ioo 0 tHat, DifferentiableAt ℝ z t)
    (z_cont : ContinuousOn z (Icc 0 tHat))
    (z_zero : z 0 = 1)
    (z_tanh : ∀ t ∈ Ioc 0 tHat, 531 / 1000 ≤ ρ t ∧ z t = Real.tanh (ρ t)) :
    V 0 - V tHat ≤ ∫ w in z tHat..1, hkVolIntegrand w := by
  have hND := hk_volume_upper_ND htHat schlafli V_cont u_def du_le z_diff z_cont z_zero z_tanh
  obtain ⟨hρ, hzt⟩ := z_tanh tHat ⟨htHat, le_rfl⟩
  have hzl : Real.tanh (531 / 1000) ≤ z tHat := hzt ▸ tanh_le_tanh hρ
  have hz1 : z tHat ≤ 1 := hzt ▸ (Real.tanh_lt_one _).le
  have hlow := tanh_0531_gt
  have heq : ∫ w in z tHat..1, hkVolIntegrand w = tubeK / 4 * ∫ w in z tHat..1, hkN w / hkD w := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hz1,
      intervalIntegral.integral_of_le hz1, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun w hw => ?_
    obtain ⟨hw0, hw1⟩ := hw
    have hs := sq_gt_of_ge_tanh (le_trans hzl hw0.le)
    have hwpos : 0 < w := by linarith
    have hw2 : w ^ 2 < 1 := by nlinarith
    exact hkVolIntegrand_eq hwpos.ne' (by linarith) (by linarith)
  rw [heq]
  exact hND

/-- $\sqrt{\sqrt5-2}<\tanh(0.531)$：HK 的门槛落在 $B$ 的递减支内。 -/
theorem sqrt_peak_lt_tanh_0531 : Real.sqrt (Real.sqrt 5 - 2) < Real.tanh (531 / 1000) := by
  refine lt_trans ?_ tanh_0531_gt
  rw [Real.sqrt_lt' (by norm_num), sub_lt_iff_lt_add, Real.sqrt_lt' (by norm_num)]
  norm_num

/-- 与作者字段 `drill_volume_increment` 对接：结论形状一致，前提是 `hk_volume_upper` 的显式假设，
加 $V(0)$、$V(\hat t)$ 是钻孔后、前的体积，$\ell$ 是被钻测地线长，`rho_hat`：$h(\hat\rho)=2\pi\ell$（HK05 定理 6.5
陈述，第 41 页）。$z_0$ 的范围照 HK 取 $z_0\ge\tanh(0.531)$，比字段的 $z_0\ge\sqrt{\sqrt5-2}$ 窄；带尖点情形
显式假设由 FPS 定理 5.14 供给时，还要 $\ell\le0.15601$（$z_0\ge1/\sqrt3$），见模块头注〈覆盖范围〉。 -/
theorem hk_drill_volume_increment (D : KnotData) (i : ℕ) {V z u ρ : ℝ → ℝ} {tHat : ℝ} (htHat : 0 < tHat)
    (schlafli : ∀ t ∈ Ioo 0 tHat, HasDerivAt V (-(1 / (4 * u t))) t)
    (V_cont : ContinuousOn V (Icc 0 tHat))
    (u_def : ∀ t ∈ Ioc 0 tHat, u t = hkH (z t) * t)
    (du_le : ∀ t ∈ Ioo 0 tHat, deriv u t ≤ hkGt (z t))
    (z_diff : ∀ t ∈ Ioo 0 tHat, DifferentiableAt ℝ z t)
    (z_cont : ContinuousOn z (Icc 0 tHat))
    (z_zero : z 0 = 1)
    (z_tanh : ∀ t ∈ Ioc 0 tHat, 531 / 1000 ≤ ρ t ∧ z t = Real.tanh (ρ t))
    (vol_after : V 0 = D.vol (i + 1)) (vol_before : V tHat = D.vol i)
    (rho_hat : hkh (ρ tHat) = 2 * π * D.len i) :
    ∀ z₀ : ℝ, Real.tanh (531 / 1000) ≤ z₀ → z₀ ≤ 1 → hkB z₀ = 2 * π * D.len i →
      D.vol (i + 1) - D.vol i ≤ tubeK / 4 * ∫ z in z₀..1, hkN z / hkD z := by
  intro z₀ hz0 hz1 hB
  have hND := hk_volume_upper_ND htHat schlafli V_cont u_def du_le z_diff z_cont z_zero z_tanh
  obtain ⟨hρ, hzt⟩ := z_tanh tHat ⟨htHat, le_rfl⟩
  have hzl : Real.tanh (531 / 1000) ≤ z tHat := hzt ▸ tanh_le_tanh hρ
  have hzu : z tHat ≤ 1 := hzt ▸ (Real.tanh_lt_one _).le
  have hpk := sqrt_peak_lt_tanh_0531.le
  have hBz : hkB (z tHat) = 2 * π * D.len i := by rw [hzt, ← hkh_eq_hkB, rho_hat]
  have hsame : z tHat = z₀ :=
    hkB_strictAntiOn.2.injOn ⟨hpk.trans hzl, hzu⟩ ⟨hpk.trans hz0, hz1⟩ (hBz.trans hB.symm)
  rw [← vol_after, ← vol_before, ← hsame]
  exact hND

end DrillVolumeAux

end LinearVolumeBound

