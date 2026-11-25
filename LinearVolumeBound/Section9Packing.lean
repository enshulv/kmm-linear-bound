module

public import LinearVolumeBound.Section9Drilling
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# 第 9 节第二至五步的数值与初等部分（原稿第 702 至 789 行）

几何构造（尖点截面的嵌入、Delaunay 分解、Dirichlet 胞、Matveev 复杂度）属于拓扑几何层，阶段 4 以文献公理接入。
本文件证明这些步骤里不涉及双曲几何的断言：
- 第二步（第 702 至 714 行）：$a=1/(2\sqrt3)$、$We^{s/2}$ 的值、超晶格的选取、平面覆盖半径、高度带 $[z_-,z_+]$ 的覆盖。
- 第四步（第 720 至 758 行）：$s<0.292$、核心体积 $E$ 的积分、Poincaré 球模型里的欧氏向量估计、球冠不交、
  链长与例外边数、球冠面积的数值，结论 $k_v\le 107$。
- 第五步（第 760 至 789 行）：四面体计数的算术、余量 $B(L)-E>1/300$、深尖点体积 $Q$、体积结算。
-/

@[expose] public section

namespace LinearVolumeBound

open Real MeasureTheory intervalIntegral

/-! ### 第二步（第 702 至 714 行） -/

/-- $a=2\sinh(s/2)$（原稿第 702 行）。 -/
noncomputable def latA : ℝ := 2 * Real.sinh (sepS / 2)

/-- 「$a=2\sinh(s/2)=1/(2\sqrt3)$」。 -/
theorem latA_eq : latA = 1 / (2 * Real.sqrt 3) := by
  sorry

/-- 「因 $We^{s/2}$ 在两种情形下分别为 $1$ 与 $16/15\le 2/\sqrt3$」（$W=3a$、$W=16a/5$）。 -/
theorem width_exp_values :
    3 * latA * Real.exp (sepS / 2) = 1 ∧ 16 * latA / 5 * Real.exp (sepS / 2) = 16 / 15 ∧
      (16 / 15 : ℝ) ≤ 2 / Real.sqrt 3 := by
  sorry

/-- 「令 $n=\lfloor H/a\rfloor\ge 2$……行距 $h=H/n\in[a,3a/2)$」：$W\ge 3a$、$H\ge\sqrt3W/2$ 时。 -/
theorem row_count_and_spacing {a W H : ℝ} (ha : 0 < a) (hW : 3 * a ≤ W) (hH : Real.sqrt 3 * W / 2 ≤ H) :
    2 ≤ ⌊H / a⌋ ∧ a ≤ H / ⌊H / a⌋ ∧ H / ⌊H / a⌋ < 3 * a / 2 := by
  sorry

/-- 「第二个基向量横坐标模 $p$ 有 $n$ 个等距候选，必可在长 $p/2$ 的闭弧内选得使其距 $p\mathbb Z$ 之距离
$u\in[p/4,p/2]$」：$n\ge 2$ 个候选 $x_0+ip/n$（$0\le i<n$）中必有一个到 $p\mathbb Z$ 的距离在 $[p/4,p/2]$。 -/
theorem exists_offset {p x₀ : ℝ} (hp : 0 < p) {n : ℕ} (hn : 2 ≤ n) :
    ∃ i : ℕ, i < n ∧ ∃ m : ℤ, p / 4 ≤ |x₀ + i * (p / n) - m * p| ∧ |x₀ + i * (p / n) - m * p| ≤ p / 2 := by
  sorry

/-- 「当 $u(p-u)<h^2$ 时左端随 $h$ 增、随 $u(p-u)$ 减」：记 $P=u(p-u)$，左端等于 $\frac{(h^2-P)^2}{4h^2}+\frac{p^2}{4}$。 -/
theorem cover_radius_eq {h p u : ℝ} (hh : h ≠ 0) :
    (h ^ 2 + u ^ 2) * (h ^ 2 + (p - u) ^ 2) / (4 * h ^ 2) =
      (h ^ 2 - u * (p - u)) ^ 2 / (4 * h ^ 2) + p ^ 2 / 4 := by
  sorry

/-- 「得平面覆盖半径平方满足……$\le a^2\frac{(9/4+(4/15)^2)(9/4+(4/5)^2)}{9}<\frac34a^2$」：$a\le h\le 3a/2$、
$0<p\le 16a/15$、$p/4\le u\le p/2$ 时。 -/
theorem cover_radius_le {a h p u : ℝ} (ha : 0 < a) (hh0 : a ≤ h) (hh1 : h ≤ 3 * a / 2) (hp0 : 0 < p)
    (hp1 : p ≤ 16 * a / 15) (hu0 : p / 4 ≤ u) (hu1 : u ≤ p / 2) :
    (h ^ 2 + u ^ 2) * (h ^ 2 + (p - u) ^ 2) / (4 * h ^ 2) ≤
      a ^ 2 * ((9 / 4 + (4 / 15) ^ 2) * (9 / 4 + (4 / 5) ^ 2) / 9) := by
  sorry

/-- 「代入……及 $9/4+(4/15)^2<7/3$ 即得」$<\frac34$。 -/
theorem cover_radius_numeric :
    (9 / 4 + (4 / 15 : ℝ) ^ 2) < 7 / 3 ∧ (9 / 4 + (4 / 15 : ℝ) ^ 2) * (9 / 4 + (4 / 5) ^ 2) / 9 < 3 / 4 := by
  sorry

/-- $z_-=25/28$。 -/
noncomputable def zMinus : ℝ := 25 / 28

/-- $z_+=25/21$。 -/
noncomputable def zPlus : ℝ := 25 / 21

/-- 「$z_+=25/21=e^sz_-$」。 -/
theorem zPlus_eq : zPlus = Real.exp sepS * zMinus := by
  sorry

/-- 「在 $z_-,z_+$ 处右端除以 $a^2$ 均为 $37/49>3/4$」，右端是 $2z'\cosh s-z'^2-1$。 -/
theorem band_values :
    (2 * zMinus * Real.cosh sepS - zMinus ^ 2 - 1) / latA ^ 2 = 37 / 49 ∧
    (2 * zPlus * Real.cosh sepS - zPlus ^ 2 - 1) / latA ^ 2 = 37 / 49 ∧ (37 / 49 : ℝ) > 3 / 4 := by
  sorry

/-- 「由关于 $z'$ 的凹性知整个高度带 $[z_-,z_+]$ 被顶层开 $s$-球覆盖」：带内 $2z'\cosh s-z'^2-1>\frac34a^2$。 -/
theorem band_cover {z : ℝ} (h0 : zMinus ≤ z) (h1 : z ≤ zPlus) :
    3 / 4 * latA ^ 2 < 2 * z * Real.cosh sepS - z ^ 2 - 1 := by
  sorry

/-! ### 第四步（第 720 至 758 行） -/

/-- 「因 $s<0.292$」。 -/
theorem sepS_lt_0292 : sepS < 292 / 1000 := by
  sorry

/-- 「$\pi[(1+\cosh(2L))\tanh(L/2)-L]=E$」（第 723 行与第 664 行的 $E=\pi(49z/24-L)$ 一致）。 -/
theorem coreE_eq_formula : π * ((1 + Real.cosh (2 * lenL)) * Real.tanh (lenL / 2) - lenL) = coreE := by
  sorry

/-- 「对体积元 $\sinh^2x\,dx\,d\omega$ 积分得」：整球减两个球缺的下界积分等于
$\pi[(1+\cosh(2L))\tanh(L/2)-L]$。单球缺在半径 $x\ge L/2$ 处的立体角取原稿的上界 $2\pi(1-\tanh(L/2)/\tanh x)$。 -/
theorem core_volume_integral :
    (∫ x in (0 : ℝ)..lenL, 4 * π * Real.sinh x ^ 2) -
        2 * ∫ x in lenL / 2..lenL, 2 * π * (1 - Real.tanh (lenL / 2) / Real.tanh x) * Real.sinh x ^ 2 =
      π * ((1 + Real.cosh (2 * lenL)) * Real.tanh (lenL / 2) - lenL) := by
  sorry

/-- Poincaré 球模型里的欧氏向量估计（第 728 行）：$e,f$ 为单位向量、夹角 $\vartheta$，$|w|\le p_0$、$w\cdot f=c$、
$w\cdot e\le b$、$0<b\le c\le p_0$。「沿 $f$ 分解 $w$ 得 $b\ge c\cos\vartheta-\sqrt{p_0^2-c^2}\sin\vartheta$」。 -/
theorem b_ge_of_decomp {e f w : EuclideanSpace ℝ (Fin 3)} {b c p₀ ϑ : ℝ}
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ π) (hef : inner ℝ e f = Real.cos ϑ)
    (hw : ‖w‖ ≤ p₀) (hwf : inner ℝ w f = c) (hwe : inner ℝ w e ≤ b) (hcp : c ≤ p₀) :
    c * Real.cos ϑ - Real.sqrt (p₀ ^ 2 - c ^ 2) * Real.sin ϑ ≤ b := by
  sorry

/-- 「若 $b<c\cos\vartheta$，代入距离平方得 $|be-cf|\le p_0\sin\vartheta$；若 $b\ge c\cos\vartheta$，则由单调性代入 $b=c$
得 $|be-cf|\le 2p_0\sin(\vartheta/2)$。故后一界恒成立」。 -/
theorem norm_sub_le_of_decomp {e f : EuclideanSpace ℝ (Fin 3)} {b c p₀ ϑ : ℝ}
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ π) (hef : inner ℝ e f = Real.cos ϑ)
    (hb0 : 0 < b) (hbc : b ≤ c) (hcp : c ≤ p₀)
    (hb : c * Real.cos ϑ - Real.sqrt (p₀ ^ 2 - c ^ 2) * Real.sin ϑ ≤ b) :
    ‖b • e - c • f‖ ≤ 2 * p₀ * Real.sin (ϑ / 2) := by
  sorry

/-- 「结合 Poincaré 距离公式有 $\sin\frac\vartheta2\ge\frac{\sinh(d/2)}{\sinh(2s)}$」的数值部分：Poincaré 公式给
$\sinh(d/2)=\delta/\sqrt{(1-|x|^2)(1-|y|^2)}$（公式本身属于双曲几何，阶段 4 接入）；$|x|,|y|\le p_0=\tanh s$、
$0\le\delta\le 2p_0\sin(\vartheta/2)$ 时右端不超过 $\sinh(2s)\sin(\vartheta/2)$。 -/
theorem poincare_bound {s δ nx ny ϑ : ℝ} (hs : 0 < s) (hnx0 : 0 ≤ nx) (hnx : nx ≤ Real.tanh s)
    (hny0 : 0 ≤ ny) (hny : ny ≤ Real.tanh s) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 2 * Real.tanh s * Real.sin (ϑ / 2)) :
    δ / Real.sqrt ((1 - nx ^ 2) * (1 - ny ^ 2)) ≤ Real.sinh (2 * s) * Real.sin (ϑ / 2) := by
  sorry

/-- $U=\sin\alpha=\sinh(s/2)/\sinh(2s)$（第 734 行）。 -/
noncomputable def capU : ℝ := Real.sinh (sepS / 2) / Real.sinh (2 * sepS)

/-- $\sin\beta=\sinh(L/2)/\sinh(2s)$（第 734 行）。 -/
noncomputable def capSinBeta : ℝ := Real.sinh (lenL / 2) / Real.sinh (2 * sepS)

/-- 「间距不小于 $s$ 的两邻点对应球冠内部不交」：$d\ge s$、$\vartheta\in[0,\pi]$、$\sin(\vartheta/2)\ge\sinh(d/2)/\sinh(2s)$
时 $\vartheta\ge 2\alpha$。 -/
theorem caps_disjoint {d ϑ : ℝ} (hd : sepS ≤ d) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ π)
    (h : Real.sinh (d / 2) / Real.sinh (2 * sepS) ≤ Real.sin (ϑ / 2)) :
    2 * Real.arcsin capU ≤ ϑ := by
  sorry

/-- 「对于间距小于 $s$ 的例外点对……其方向角距仍至少为 $2\beta$」：$d\ge L$ 时 $\vartheta\ge 2\beta$。 -/
theorem caps_exceptional {d ϑ : ℝ} (hd : lenL ≤ d) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ π)
    (h : Real.sinh (d / 2) / Real.sinh (2 * sepS) ≤ Real.sin (ϑ / 2)) :
    2 * Real.arcsin capSinBeta ≤ ϑ := by
  sorry

/-- 「$8L\le\ldots\le 4s=8L$」中的 $4s=8L$。 -/
theorem four_sepS_eq : 4 * sepS = 8 * lenL := by
  sorry

/-- 「故每条链至多 $8$ 个点，例外边数不超过邻点数 $k_v$ 的 $7/8$」：各连通分量是至多 $8$ 点的链（$c_i$ 点、$c_i-1$ 条边）。 -/
theorem chain_edges_le {m : ℕ} (c : Fin m → ℕ) (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 8) :
    (∑ i, ((c i : ℝ) - 1)) ≤ 7 / 8 * ∑ i, (c i : ℝ) := by
  sorry

/-- $c=\cos\alpha$（第 744 行）。 -/
noncomputable def capC : ℝ := Real.cos (Real.arcsin capU)

/-- $v_0=\sin\beta/\sin\alpha$（第 744 行）。 -/
noncomputable def capV0 : ℝ := capSinBeta / capU

/-- $t=\tan\beta/\tan\alpha$（第 744 行）。 -/
noncomputable def capT : ℝ := Real.tan (Real.arcsin capSinBeta) / Real.tan (Real.arcsin capU)

/-- 单球冠面积 $A=2\pi(1-c)$（第 744 行）。 -/
noncomputable def capArea : ℝ := 2 * π * (1 - capC)

/-- 球面透镜面积 $O=2\pi-4\arcsin v_0-4c\arccos t$（第 744 行，由 Gauss–Bonnet；公式本身属于球面几何，本文件当作定义）。 -/
noncomputable def lensArea : ℝ := 2 * π - 4 * Real.arcsin capV0 - 4 * capC * Real.arccos capT

/-- 「由精确代数关系 $U^2=1728/30625$、$v_0^2=2\sqrt3/(4\sqrt3+7)$、$t^2=v_0^2(1-U^2)/(1-U^2v_0^2)$」。 -/
theorem cap_exact :
    capU ^ 2 = 1728 / 30625 ∧ capV0 ^ 2 = 2 * Real.sqrt 3 / (4 * Real.sqrt 3 + 7) ∧
      capT ^ 2 = capV0 ^ 2 * (1 - capU ^ 2) / (1 - capU ^ 2 * capV0 ^ 2) := by
  sorry

/-- 「及 $265/153<\sqrt3<97/56$」。 -/
theorem sqrt_three_bounds_packing : 265 / 153 < Real.sqrt 3 ∧ Real.sqrt 3 < 97 / 56 := by
  sorry

/-- 「易核验 $9713<10^4c<9714$、$10^4v_0>4987$、$4878<10^4t<4879$，且 $\sqrt{1-t^2}<7/8$、$2/\sqrt3<7/6$」。 -/
theorem cap_numeric :
    9713 < 10 ^ 4 * capC ∧ 10 ^ 4 * capC < 9714 ∧ 4987 < 10 ^ 4 * capV0 ∧
    4878 < 10 ^ 4 * capT ∧ 10 ^ 4 * capT < 4879 ∧ Real.sqrt (1 - capT ^ 2) < 7 / 8 ∧
    2 / Real.sqrt 3 < 7 / 6 := by
  sorry

/-- 「置 $d=\pi/6-\arcsin v_0\le 2(1/2-v_0)/\sqrt3$」（$0\le v_0\le 1/2$）。 -/
theorem pi_div_six_sub_arcsin_le {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 2) :
    π / 6 - Real.arcsin v ≤ 2 * (1 / 2 - v) / Real.sqrt 3 := by
  sorry

/-- 「与 $e_0=\arccos t-\pi/3\ge(1/2-t)/\sqrt{1-t^2}$」（$0\le t\le 1/2$）。 -/
theorem arccos_sub_pi_div_three_ge {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    (1 / 2 - t) / Real.sqrt (1 - t ^ 2) ≤ Real.arccos t - π / 3 := by
  sorry

/-- 「则 $\frac{A-7O/8}{4\pi}=\frac{5}{24}(1-c)+\frac{7}{8\pi}(ce_0-d)$」。 -/
theorem cap_ratio_eq :
    (capArea - 7 * lensArea / 8) / (4 * π) =
      5 / 24 * (1 - capC) +
        7 / (8 * π) * (capC * (Real.arccos capT - π / 3) - (π / 6 - Real.arcsin capV0)) := by
  sorry

/-- 「代入得 $\frac{A-7O/8}{4\pi}>\ldots=\frac{10203143}{1100000000}>\frac{1}{108}$」。 -/
theorem cap_ratio_gt :
    5 / 24 * (286 / 10 ^ 4 : ℝ) + 7 / 8 * (7 / 22) * (9713 / 10 ^ 4 * (121 / 10 ^ 4) * (8 / 7) - 7 / 6 * (13 / 10 ^ 4)) =
        10203143 / 1100000000 ∧
      (10203143 / 1100000000 : ℝ) > 1 / 108 ∧
      10203143 / 1100000000 < (capArea - 7 * lensArea / 8) / (4 * π) := by
  sorry

/-- 「球冠并面积不超过 $4\pi$，故 $k_v(A-7O/8)\le 4\pi$……从而对所有有限网点一致有 $k_v\le 107$」。 -/
theorem kv_le {k : ℕ} (h : (k : ℝ) * (capArea - 7 * lensArea / 8) ≤ 4 * π) : k ≤ 107 := by
  sorry

/-! ### 第五步（第 760 至 789 行） -/

/-- 「得 $4(M-2b)+3(2b)=2\sum_vk_v-4m+2b$，即 $M=\frac12\sum_vk_v-m+b$」。 -/
theorem tetra_count {M b m K : ℝ} (h : 4 * (M - 2 * b) + 3 * (2 * b) = 2 * K - 4 * m + 2 * b) :
    M = 1 / 2 * K - m + b := by
  sorry

/-- 「故真顶点数至多为 $M-2b-(m-b)=\sum_v(k_v/2-2)$」（$m$ 个有限顶点、$K=\sum_vk_v$）。 -/
theorem true_vertices_eq {n : ℕ} (k : Fin n → ℝ) {M b : ℝ} (hM : M = 1 / 2 * ∑ v, k v - n + b) :
    M - 2 * b - (n - b) = ∑ v, (k v / 2 - 2) := by
  sorry

/-- 「因 $k_v/2-2\le 103/2$」。 -/
theorem kv_half_sub_le {k : ℕ} (hk : k ≤ 107) : (k : ℝ) / 2 - 2 ≤ 103 / 2 := by
  sorry

/-- 「整球体积 $B(L)=\pi(\sinh(2L)-2L)$ 相对 $E$ 尚有余量 $B(L)-E=2\pi\left(z\frac{1+z^2}{1-z^2}-\operatorname{artanh}z\right)
\ge\frac{10\pi}{3}z^3>\frac{1}{300}$（利用 $z>1/14$、$\pi>3$）」。 -/
theorem ball_surplus :
    π * (Real.sinh (2 * lenL) - 2 * lenL) - coreE =
        2 * π * (zN * (1 + zN ^ 2) / (1 - zN ^ 2) - Real.artanh zN) ∧
      10 * π / 3 * zN ^ 3 ≤ 2 * π * (zN * (1 + zN ^ 2) / (1 - zN ^ 2) - Real.artanh zN) ∧
      (1 / 14 : ℝ) < zN ∧ (1 / 300 : ℝ) < 10 * π / 3 * zN ^ 3 := by
  sorry

/-- 「顶层球顶至多 $e^L<z_+$，非顶层网点高度至多 $z_-$，其 $L$-球亦不及 $z_+$」：$e^L<z_+$、$z_-e^L<z_+$。 -/
theorem heights_lt : Real.exp lenL < zPlus ∧ zMinus * Real.exp lenL < zPlus := by
  sorry

/-- 「高度 $z_+$ 以上的深尖点体积至少为 $Q=\sqrt3W^2/(4z_+^2)$：有 $1$ 或 $2$ 个尖点时（$W=3a$）有 $Q>11/50$；
至少 $3$ 个尖点时（$W=16a/5$）有 $Q>13/50$」。 -/
theorem deep_cusp_volume :
    (11 / 50 : ℝ) < Real.sqrt 3 * (3 * latA) ^ 2 / (4 * zPlus ^ 2) ∧
      (13 / 50 : ℝ) < Real.sqrt 3 * (16 * latA / 5) ^ 2 / (4 * zPlus ^ 2) := by
  sorry

/-- 「每个尖点至少有 $6$ 个顶层点，计入各点 $>1/300$ 的余量，两种情形下每尖点未用于支付四面体的闲置体积分别大于
$6/25$ 与 $7/25$」。 -/
theorem idle_volume {Q x : ℝ} (hx : 1 / 300 < x) :
    (11 / 50 < Q → 6 / 25 < Q + 6 * x) ∧ (13 / 50 < Q → 7 / 25 < Q + 6 * x) := by
  sorry

/-- 「结算钻孔总代价（每次 $<7/25$）」三种情形：未钻孔剩余 $>6/25>1/5$；钻孔 1 次净剩余 $>2(6/25)-7/25=1/5$；
钻孔 $j\ge2$ 次净剩余 $>(j+1)(7/25)-j(7/25)=7/25>1/5$。 -/
theorem settlement {j : ℕ} {idle cost : ℝ} :
    (j = 0 → 6 / 25 < idle → 1 / 5 < idle) ∧
    (j = 1 → 2 * (6 / 25) < idle → cost < 7 / 25 → 1 / 5 < idle - cost) ∧
    (2 ≤ j → (j + 1) * (7 / 25) < idle → cost < j * (7 / 25) → 1 / 5 < idle - cost) := by
  sorry

end LinearVolumeBound
