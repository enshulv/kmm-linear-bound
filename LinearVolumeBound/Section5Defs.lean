module

public import LinearVolumeBound.LobachevskyEval
public import LinearVolumeBound.Proposition41
public import LinearVolumeBound.Section5NumericCore
public import LinearVolumeBound.Section5NumericN1

/-!
# 第 5 节：$G(s,t)$、$C_*$ 与命题 5.1（原稿第 39 至 48、350 至 439 行）

原稿第 39 至 48 行定义
$$G(s,t)=3\Lambda(s)+2\Lambda(t)-6\Lambda(s+t)+u(3s+4t-3\pi),\qquad u=\frac{97}{500},\qquad
C_*=\max_{0\le s,t\le\pi}G(s,t);$$
第 5 节另记 $a=e^u$ 与 $b(s,t)=\Lambda(s)+\Lambda(t)-2\Lambda(s+t)+u(s+t)$，证命题 5.1 的三条，再在第 439 行
完成命题 4.1 留下的 $S=4\pi$ 含大角分支。本节的证明全部完成，没有 `sorry`；次序照原稿推导。数值表的每一行写成有理区间的陈述，用 `LobachevskyEval.lean` 的展开式求值。

本节共 12 个文件，下面每个文件后括号里是它导入的其他文件（`A（B、C）` 表示 `A` 导入 `B` 与 `C`，只列本项目的文件）：

- `Section5Defs`（定义与锚点）：`LobachevskyEval`、`Proposition41`、`Section5NumericCore`、`Section5NumericN1`。
- `Section5Interior`（内部驻点）：`Section5Defs`。
- `Section5NumericCore`（求值引理）、`Section5NumericN1`（锚点处的 $\Lambda$ 界）：不依赖本节的定义。
- `Section5Numeric`（表中最紧的几行）：`Section5Interior`、`Section5NumericCore`。
- `Section5NumericN2`（边界的数值引理）、`Section5NumericN3`（新边的数值引理）：`Section5Interior`、`Section5NumericCore`。
- `Section5NumericN4`（带内的数值辅助）：`Section5NumericCore`、`Section5Defs`。
- `Section5Boundary`（边界、根的表、Taylor 余项与 $C_*$）：`Section5Interior`、`Section5Numeric`、`Section5NumericN2`。
- `Section5Strip`（窄条、新边与驻点）：`Section5Boundary`、`Section5NumericN3`。
- `Section5Band`（命题 5.1(3) 与大角分支）：`Section5Boundary`、`Section5NumericN4`。
- `Section5Prop`（命题 5.1 的三条结论与第 439 行）：`Section5Band`、`Section5Strip`。

各段的原稿位置如下：

1. 第 362 行：直线 $s+t=\pi$ 内部不是极大点。
2. 第 364 至 392 行：命题 5.1(1)，内部驻点化成四次方程、两个正根的区间、四条边界、二阶 Taylor 余项，
   以及「较大正根是唯一全局最大点」与 $C_*$ 的数值界。
3. 第 394 至 411 行：命题 5.1(2)，窄条上的原边界、内部驻点、两条新边。
4. 第 413 至 437 行：命题 5.1(3)，$b$ 关于 $s$ 的单峰性、四个固定角的表、四个带的上界、三种情形的估计。
5. 第 439 行：$S=4\pi$ 含大角分支 $\Phi<g_*$。

原稿第 5 节的数值表只给结论，没有给求值过程；表中每一行在这里写成一条有理区间的陈述。
求值要用 `LobachevskyEval.lean` 的展开式（原稿没有指定方法）。

记号：原稿第 352 行「本节暂记 $a=e^u$」与第 2、3 节的 $a$（$2$ 的幂）同名，这里叫 `aConst`；
$G$、$b$、$J$ 分别叫 `GFn`、`bFn`、`JFn`，与第 4 节的 `gFun`（$g(w)=2\Lambda(w/2)-2\Lambda(w)$）是不同的函数。

## Lean 的约定值

- `Real.log 0 = 0`、负数取 `log |x|`：导数陈述都带 $\sin\ne0$ 的前提，表达式里的对数自变量在前提下为正。
- `s+t≠π`（`IsInteriorStationaryG`、`IsInteriorStationaryB` 的一项）不能删。直线 $s+t=\pi$ 上 $\sin(s+t)=0$，对数自变量为 $0$，`Real.log 0 = 0` 使对数项取 $0$。对 `IsInteriorStationaryB`，删掉后直线上每一点都满足谓词：两条方程化为 $0=0$（$s,t\in(0,\pi)$ 时 $\sin s,\sin t\ne0$）。对 `IsInteriorStationaryG`，同样的化简给出 $\lvert2\sin s\rvert=a$ 与 $\lvert2\sin s\rvert=a^2$，两式矛盾（$a=e^u>1$），直线上没有点满足谓词，删掉这一项不增加解；这一项保留，使两个谓词的写法一致。
- `sSup` 对无上界或空集取 $0$：`cStar` 是紧集上连续函数的像的上确界，像非空有界（`cStar_eq` 等陈述的证明要用到这一点），
  不落入约定值。
- `zStar` 同样用 `sSup`：集合 $\{Z>0 : quarticZ\,Z=0\}$ 非空（`quarticZ_root_unique` 的存在部分），且以 $179174/100000$ 为上界（`quarticZ_pos_root_mem` 把每个正根放进两个开区间之一），不落入约定值。
- `Real.arccos` 在 $[-1,1]$ 外截断：`s0Of`、`t0Of` 只在正根处使用，那里自变量是三角形的余弦，在 $[-1,1]$ 内。
- `Real.sqrt` 对负数取 $0$：`edgeRatio` 里是 $\sqrt{1+y^2}$，`t0Of` 里是 $\sqrt Z$（$Z>0$），都不落入约定值。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Set Polynomial

/-! ### 定义（第 39 至 48 行、第 352 至 364 行） -/

/-- $u=97/500$（第 39 行「固定有理数 $u=97/500$」，第 352 行重述）。 -/
noncomputable def uConst : ℝ := 97 / 500

/-- $a=e^u$（第 352 行「本节暂记 $a=e^u$」）。 -/
noncomputable def aConst : ℝ := Real.exp uConst

/-- $b(s,t)=\Lambda(s)+\Lambda(t)-2\Lambda(s+t)+u(s+t)$（第 355 行）。 -/
noncomputable def bFn (s t : ℝ) : ℝ :=
  lobachevsky s + lobachevsky t - 2 * lobachevsky (s + t) + uConst * (s + t)

/-- $G(s,t)=3\Lambda(s)+2\Lambda(t)-6\Lambda(s+t)+u(3s+4t-3\pi)$（第 41 行、第 359 行）。 -/
noncomputable def GFn (s t : ℝ) : ℝ :=
  3 * lobachevsky s + 2 * lobachevsky t - 6 * lobachevsky (s + t) + uConst * (3 * s + 4 * t - 3 * π)

/-- $C_*=\max_{0\le s,t\le\pi}G(s,t)$（第 48 行），写成像集的上确界；最大值取得见 `cStar_eq`。 -/
noncomputable def cStar : ℝ :=
  sSup (Set.image2 GFn (Set.Icc 0 π) (Set.Icc 0 π))

/-- $g_*=413064/100000$（第 364 行）。 -/
noncomputable def gStar : ℝ := 413064 / 100000

/-- $\tau=\pi/12$（第 364 行）。 -/
noncomputable def tauConst : ℝ := π / 12

/-- $z_0=5\pi/6$（第 364 行）。 -/
noncomputable def zConst : ℝ := 5 * π / 6

/-! ### 定义的锚点 -/

/-- 锚点：$1.214<a<1.215$（$e^{0.194}\approx1.214096$）。 -/
theorem aConst_bounds : 1214 / 1000 < aConst ∧ aConst < 1215 / 1000 := by
  have h := s5c_exp_u_bounds
  unfold aConst uConst
  constructor <;> linarith [h.1, h.2]

/-- 锚点：$b(\pi/4,\pi/4)=2C+\pi u/2\approx1.2207$，由第 275、346 行 $4/9<C<23/50$ 可得 $1.19<b<1.23$。 -/
theorem bFn_pi_div_four : 119 / 100 < bFn (π / 4) (π / 4) ∧ bFn (π / 4) (π / 4) < 123 / 100 := by
  unfold bFn uConst
  rw [s5n1_lob_pi_div_four_double]
  have h1 := four_ninths_lt_lobachevsky_pi_div_four
  have h2 := lobachevsky_pi_div_four_lt
  have hp := s5a_pi_gt
  have hq := s5a_pi_lt
  constructor <;> linarith

/-- 锚点：$b(\pi/6,\pi/6)=2\Lambda(\pi/6)-2\Lambda(\pi/3)+\pi u/3\approx0.541470$。$s+t=\pi/3\ne\pi/2$，
$\Lambda(s+t)$ 的系数由此钉住（理由同 `GFn_pi_div_six`）。 -/
theorem bFn_pi_div_six : 5414 / 10000 < bFn (π / 6) (π / 6) ∧ bFn (π / 6) (π / 6) < 5415 / 10000 := by
  unfold bFn uConst
  rw [s5n1_lob_pi_div_six_double]
  obtain ⟨h1, h2⟩ := lobachevsky_pi_div_six_sharp
  have hp := s5a_pi_gt
  have hq := s5a_pi_lt
  constructor <;> linarith

/-- 锚点：$G(\pi/4,\pi/4)=5C-5\pi u/4\approx1.5281$，由 $4/9<C<23/50$ 可得 $1.46<G<1.54$。 -/
theorem GFn_pi_div_four : 146 / 100 < GFn (π / 4) (π / 4) ∧ GFn (π / 4) (π / 4) < 154 / 100 := by
  unfold GFn uConst
  rw [s5n1_lob_pi_div_four_double]
  have h1 := four_ninths_lt_lobachevsky_pi_div_four
  have h2 := lobachevsky_pi_div_four_lt
  have hp := s5a_pi_gt
  have hq := s5a_pi_lt
  constructor <;> linarith

/-- 锚点：$G(\pi/6,\pi/6)=5\Lambda(\pi/6)-6\Lambda(\pi/3)-11\pi u/6\approx-0.609889$。$s+t=\pi/3\ne\pi/2$，
$\Lambda(s+t)$ 的系数由此钉住（`GFn_pi_div_four` 的 $s+t=\pi/2$ 时 $\Lambda(s+t)=0$，钉不住它）。 -/
theorem GFn_pi_div_six :
    -6099 / 10000 < GFn (π / 6) (π / 6) ∧ GFn (π / 6) (π / 6) < -6098 / 10000 := by
  unfold GFn uConst
  rw [s5n1_lob_pi_div_six_double]
  obtain ⟨h1, h2⟩ := lobachevsky_pi_div_six_sharp
  have hp := s5a_pi_gt
  have hq := s5a_pi_lt
  constructor <;> linarith

/-! ### 第 362 行：直线 $s+t=\pi$ 的内部

原文：「在直线 $s+t=\pi$ 的内部，$-\Lambda(s+t)$ 沿任一坐标的导数均趋于 $-\infty$，故该线段内部既不可能是 $G$ 或 $b$ 的
二维内部极大点，也不可能是固定一坐标后的一元内部极大点。」 -/

/-! #### 直线 $s+t=\pi$ 附近的单侧判据（辅助） -/

theorem s5b_aConst_pos : 0 < aConst := Real.exp_pos _

theorem s5b_aConst_lt_three : aConst < 3 := by
  have h1 : Real.exp uConst < Real.exp 1 := Real.exp_lt_exp.mpr (by unfold uConst; norm_num)
  have h2 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h3 : aConst = Real.exp uConst := rfl
  rw [h3]
  linarith

theorem s5b_continuous_GFn_fst (t : ℝ) : Continuous (fun s' => GFn s' t) := by
  have := continuous_lobachevsky
  unfold GFn
  fun_prop

theorem s5b_continuous_GFn_snd (s : ℝ) : Continuous (fun t' => GFn s t') := by
  have := continuous_lobachevsky
  unfold GFn
  fun_prop

theorem s5b_continuous_bFn_fst (t : ℝ) : Continuous (fun s' => bFn s' t) := by
  have := continuous_lobachevsky
  unfold bFn
  fun_prop

/-- 辅助：$\Lambda(s'+t)$ 对 $s'$ 求导，前提 $\sin(s+t)\ne0$。 -/
theorem s5b_hasDerivAt_lob_add_right {s t : ℝ} (h : Real.sin (s + t) ≠ 0) :
    HasDerivAt (fun s' => lobachevsky (s' + t)) (-Real.log |2 * Real.sin (s + t)|) s := by
  have h1 := (hasDerivAt_lobachevsky h).comp s ((hasDerivAt_id s).add_const t)
  exact h1.congr_deriv (mul_one _)

/-- 辅助：$\Lambda(s+t')$ 对 $t'$ 求导，前提 $\sin(s+t)\ne0$。 -/
theorem s5b_hasDerivAt_lob_add_left {s t : ℝ} (h : Real.sin (s + t) ≠ 0) :
    HasDerivAt (fun t' => lobachevsky (s + t')) (-Real.log |2 * Real.sin (s + t)|) t := by
  have h1 : HasDerivAt (fun x => lobachevsky (s + x)) (-Real.log |2 * Real.sin (s + t)| * 1) t :=
    (hasDerivAt_lobachevsky h).comp t ((hasDerivAt_id t).const_add s)
  exact h1.congr_deriv (mul_one _)

/-- 辅助：$G$ 对 $s$ 的偏导（`hasDerivAt_GFn_fst` 的内容，供 Interior 直接引用）。 -/
theorem s5b_hasDerivAt_GFn_fst {s t : ℝ} (hs : Real.sin s ≠ 0) (hst : Real.sin (s + t) ≠ 0) :
    HasDerivAt (fun s' => GFn s' t)
      (-3 * Real.log |2 * Real.sin s| + 6 * Real.log |2 * Real.sin (s + t)| + 3 * uConst) s := by
  have hA : HasDerivAt (fun s' => 3 * lobachevsky s') (3 * (-Real.log |2 * Real.sin s|)) s :=
    (hasDerivAt_lobachevsky hs).const_mul 3
  have hL : HasDerivAt (fun s' : ℝ => uConst * (3 * s' + 4 * t - 3 * π)) (uConst * (3 * 1)) s :=
    ((((hasDerivAt_id s).const_mul 3).add_const (4 * t)).sub_const (3 * π)).const_mul uConst
  have h := ((hA.add (hasDerivAt_const s (2 * lobachevsky t))).sub
    ((s5b_hasDerivAt_lob_add_right hst).const_mul 6)).add hL
  exact h.congr_deriv (by ring)

/-- 辅助：$G$ 对 $t$ 的偏导（`hasDerivAt_GFn_snd` 的内容）。 -/
theorem s5b_hasDerivAt_GFn_snd {s t : ℝ} (ht : Real.sin t ≠ 0) (hst : Real.sin (s + t) ≠ 0) :
    HasDerivAt (fun t' => GFn s t')
      (-2 * Real.log |2 * Real.sin t| + 6 * Real.log |2 * Real.sin (s + t)| + 4 * uConst) t := by
  have hB : HasDerivAt (fun t' => 2 * lobachevsky t') (2 * (-Real.log |2 * Real.sin t|)) t :=
    (hasDerivAt_lobachevsky ht).const_mul 2
  have hL : HasDerivAt (fun t' : ℝ => uConst * (3 * s + 4 * t' - 3 * π)) (uConst * (4 * 1)) t :=
    ((((hasDerivAt_id t).const_mul 4).const_add (3 * s)).sub_const (3 * π)).const_mul uConst
  have h := ((hasDerivAt_const t (3 * lobachevsky s)).add hB |>.sub
    ((s5b_hasDerivAt_lob_add_left hst).const_mul 6)).add hL
  exact h.congr_deriv (by ring)

/-- 辅助：$b$ 对 $s$ 的偏导，前提 $\sin s\ne0$、$\sin(s+t)\ne0$。 -/
theorem s5b_hasDerivAt_bFn_fst {s t : ℝ} (hs : Real.sin s ≠ 0) (hst : Real.sin (s + t) ≠ 0) :
    HasDerivAt (fun s' => bFn s' t)
      (-Real.log |2 * Real.sin s| + 2 * Real.log |2 * Real.sin (s + t)| + uConst) s := by
  have hL : HasDerivAt (fun s' : ℝ => uConst * (s' + t)) (uConst * 1) s :=
    (((hasDerivAt_id s).add_const t).const_mul uConst)
  have h := ((((hasDerivAt_lobachevsky hs).add (hasDerivAt_const s (lobachevsky t))).sub
    ((s5b_hasDerivAt_lob_add_right hst).const_mul 2)).add hL)
  exact h.congr_deriv (by ring)

/-- 辅助：$\log(p^2a)=2\log p+u$，故 $p^2a<q$ 蕴含 $2\log p+u-\log q<0$（$a=e^u$）。 -/
theorem s5b_log_crit_two {p q : ℝ} (hp : 0 < p) (_hq : 0 < q) (h : p ^ 2 * aConst < q) :
    2 * Real.log p + uConst - Real.log q < 0 := by
  have hA : Real.log aConst = uConst := Real.log_exp _
  have h2 : Real.log (p ^ 2 * aConst) = 2 * Real.log p + uConst := by
    rw [Real.log_mul (pow_pos hp 2).ne' s5b_aConst_pos.ne', Real.log_pow, hA]
    norm_num
  have h1 := Real.log_lt_log (mul_pos (pow_pos hp 2) s5b_aConst_pos) h
  linarith

/-- 辅助：$\log(p^3a^2)=3\log p+2u$，故 $p^3a^2<q$ 蕴含 $3\log p+2u-\log q<0$。 -/
theorem s5b_log_crit_three {p q : ℝ} (hp : 0 < p) (_hq : 0 < q) (h : p ^ 3 * aConst ^ 2 < q) :
    3 * Real.log p + 2 * uConst - Real.log q < 0 := by
  have hA : Real.log aConst = uConst := Real.log_exp _
  have h2 : Real.log (p ^ 3 * aConst ^ 2) = 3 * Real.log p + 2 * uConst := by
    rw [Real.log_mul (pow_pos hp 3).ne' (pow_pos s5b_aConst_pos 2).ne', Real.log_pow,
      Real.log_pow, hA]
    norm_num
  have h1 := Real.log_lt_log (mul_pos (pow_pos hp 3) (pow_pos s5b_aConst_pos 2)) h
  linarith

/-- 辅助：$G$ 的 $s$-偏导在判据成立时为负。 -/
theorem s5b_deriv_GFn_fst_neg {x t : ℝ} (h1 : 0 < Real.sin x) (h2 : 0 < Real.sin (x + t))
    (h : (2 * Real.sin (x + t)) ^ 2 * aConst < 2 * Real.sin x) :
    -3 * Real.log |2 * Real.sin x| + 6 * Real.log |2 * Real.sin (x + t)| + 3 * uConst < 0 := by
  have hq : 0 < 2 * Real.sin x := by linarith
  have hp : 0 < 2 * Real.sin (x + t) := by linarith
  have := s5b_log_crit_two hp hq h
  rw [abs_of_pos hq, abs_of_pos hp]
  linarith

/-- 辅助：$G$ 的 $t$-偏导在判据成立时为负。 -/
theorem s5b_deriv_GFn_snd_neg {x s : ℝ} (h1 : 0 < Real.sin x) (h2 : 0 < Real.sin (s + x))
    (h : (2 * Real.sin (s + x)) ^ 3 * aConst ^ 2 < 2 * Real.sin x) :
    -2 * Real.log |2 * Real.sin x| + 6 * Real.log |2 * Real.sin (s + x)| + 4 * uConst < 0 := by
  have hq : 0 < 2 * Real.sin x := by linarith
  have hp : 0 < 2 * Real.sin (s + x) := by linarith
  have := s5b_log_crit_three hp hq h
  rw [abs_of_pos hq, abs_of_pos hp]
  linarith

/-- 辅助：$b$ 的 $s$-偏导在判据成立时为负。 -/
theorem s5b_deriv_bFn_fst_neg {x t : ℝ} (h1 : 0 < Real.sin x) (h2 : 0 < Real.sin (x + t))
    (h : (2 * Real.sin (x + t)) ^ 2 * aConst < 2 * Real.sin x) :
    -Real.log |2 * Real.sin x| + 2 * Real.log |2 * Real.sin (x + t)| + uConst < 0 := by
  have hq : 0 < 2 * Real.sin x := by linarith
  have hp : 0 < 2 * Real.sin (x + t) := by linarith
  have := s5b_log_crit_two hp hq h
  rw [abs_of_pos hq, abs_of_pos hp]
  linarith

/-- 辅助：在 $u_0$ 左侧取 $\delta=\min(\sin u_0/8,1/8)$，$x=u_0-d$（$0<d<\delta$）时，$\sin x>0$、
$\sin(x+v)>0$，且判据 $(2\sin(x+v))^2a<2\sin x$ 成立（$u_0+v=\pi$ 时 $\sin(x+v)=\sin d$）。 -/
theorem s5b_exists_delta_fst {u0 v : ℝ} (hu0 : 0 < u0) (hsum : u0 + v = π) (hv : 0 < v) :
    ∃ δ > 0, ∀ x ∈ Ioo (u0 - δ) u0,
      0 < Real.sin x ∧ 0 < Real.sin (x + v) ∧
        (2 * Real.sin (x + v)) ^ 2 * aConst < 2 * Real.sin x := by
  have hsu : 0 < Real.sin u0 := Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith)
  have ha0 := s5b_aConst_pos
  have ha3 := s5b_aConst_lt_three
  refine ⟨min (Real.sin u0 / 8) (1 / 8), lt_min (by positivity) (by norm_num), ?_⟩
  rintro x ⟨hx1, hx2⟩
  have hδ1 : min (Real.sin u0 / 8) (1 / 8) ≤ Real.sin u0 / 8 := min_le_left _ _
  have hδ2 : min (Real.sin u0 / 8) (1 / 8) ≤ 1 / 8 := min_le_right _ _
  have hd0 : 0 < u0 - x := by linarith
  have hd1 : u0 - x < Real.sin u0 / 8 := by linarith
  have hd2 : u0 - x < 1 / 8 := by linarith
  have hxv : x + v = π - (u0 - x) := by linarith
  have hsin_xv : Real.sin (x + v) = Real.sin (u0 - x) := by rw [hxv, Real.sin_pi_sub]
  have hsd_pos : 0 < Real.sin (u0 - x) :=
    Real.sin_pos_of_pos_of_lt_pi hd0 (by linarith [Real.pi_gt_three])
  have hsd_lt : Real.sin (u0 - x) < u0 - x := Real.sin_lt hd0
  have hLip : Real.sin u0 - Real.sin x ≤ u0 - x := by
    have h := Real.abs_sin_sub_sin_le u0 x
    rw [abs_of_pos hd0] at h
    exact (le_abs_self _).trans h
  have hsinx_ge : Real.sin u0 - (u0 - x) ≤ Real.sin x := by linarith
  have hsinx_pos : 0 < Real.sin x := by linarith
  have hsq : (u0 - x) ^ 2 ≤ (u0 - x) * (1 / 8) := by nlinarith
  have hkey : 6 * (u0 - x) ^ 2 ≤ Real.sin x := by linarith
  have hsd2 : Real.sin (u0 - x) ^ 2 ≤ (u0 - x) ^ 2 := by nlinarith
  refine ⟨hsinx_pos, by rw [hsin_xv]; exact hsd_pos, ?_⟩
  rw [hsin_xv]
  have e1 : (2 * Real.sin (u0 - x)) ^ 2 * aConst = 4 * (Real.sin (u0 - x) ^ 2 * aConst) := by ring
  have e2 : Real.sin (u0 - x) ^ 2 * aConst ≤ (u0 - x) ^ 2 * aConst :=
    mul_le_mul_of_nonneg_right hsd2 ha0.le
  have e3 : (u0 - x) ^ 2 * aConst < (u0 - x) ^ 2 * 3 :=
    mul_lt_mul_of_pos_left ha3 (pow_pos hd0 2)
  rw [e1]
  linarith

/-- 辅助：$u_0$ 左侧的 $t$ 型判据（`hasDerivAt_GFn_snd` 的负号所需）：$(2\sin(v+x))^3a^2<2\sin x$。 -/
theorem s5b_exists_delta_snd {u0 v : ℝ} (hu0 : 0 < u0) (hsum : u0 + v = π) (hv : 0 < v) :
    ∃ δ > 0, ∀ x ∈ Ioo (u0 - δ) u0,
      0 < Real.sin x ∧ 0 < Real.sin (v + x) ∧
        (2 * Real.sin (v + x)) ^ 3 * aConst ^ 2 < 2 * Real.sin x := by
  have hsu : 0 < Real.sin u0 := Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith)
  have ha0 := s5b_aConst_pos
  have ha3 := s5b_aConst_lt_three
  refine ⟨min (Real.sin u0 / 8) (1 / 8), lt_min (by positivity) (by norm_num), ?_⟩
  rintro x ⟨hx1, hx2⟩
  have hδ1 : min (Real.sin u0 / 8) (1 / 8) ≤ Real.sin u0 / 8 := min_le_left _ _
  have hδ2 : min (Real.sin u0 / 8) (1 / 8) ≤ 1 / 8 := min_le_right _ _
  have hd0 : 0 < u0 - x := by linarith
  have hd1 : u0 - x < Real.sin u0 / 8 := by linarith
  have hd2 : u0 - x < 1 / 8 := by linarith
  have hxv : v + x = π - (u0 - x) := by linarith
  have hsin_xv : Real.sin (v + x) = Real.sin (u0 - x) := by rw [hxv, Real.sin_pi_sub]
  have hsd_pos : 0 < Real.sin (u0 - x) :=
    Real.sin_pos_of_pos_of_lt_pi hd0 (by linarith [Real.pi_gt_three])
  have hsd_lt : Real.sin (u0 - x) < u0 - x := Real.sin_lt hd0
  have hLip : Real.sin u0 - Real.sin x ≤ u0 - x := by
    have h := Real.abs_sin_sub_sin_le u0 x
    rw [abs_of_pos hd0] at h
    exact (le_abs_self _).trans h
  have hsinx_ge : Real.sin u0 - (u0 - x) ≤ Real.sin x := by linarith
  have hsinx_pos : 0 < Real.sin x := by linarith
  have hd_sq : (u0 - x) ^ 2 ≤ 1 / 64 := by nlinarith
  have hd3 : (u0 - x) * (u0 - x) ^ 2 ≤ (u0 - x) * (1 / 64) :=
    mul_le_mul_of_nonneg_left hd_sq hd0.le
  have hkey : 36 * (u0 - x) ^ 3 ≤ Real.sin x := by nlinarith
  have hs3 : Real.sin (u0 - x) ^ 3 ≤ (u0 - x) ^ 3 := pow_le_pow_left₀ hsd_pos.le hsd_lt.le 3
  refine ⟨hsinx_pos, by rw [hsin_xv]; exact hsd_pos, ?_⟩
  rw [hsin_xv]
  have ha2 : aConst ^ 2 < 9 := by nlinarith
  have e1 : (2 * Real.sin (u0 - x)) ^ 3 * aConst ^ 2 = 8 * (Real.sin (u0 - x) ^ 3 * aConst ^ 2) := by
    ring
  have e2 : Real.sin (u0 - x) ^ 3 * aConst ^ 2 ≤ (u0 - x) ^ 3 * aConst ^ 2 :=
    mul_le_mul_of_nonneg_right hs3 (sq_nonneg _)
  have e3 : (u0 - x) ^ 3 * aConst ^ 2 < (u0 - x) ^ 3 * 9 :=
    mul_lt_mul_of_pos_left ha2 (pow_pos hd0 3)
  rw [e1]
  linarith

/-- 辅助：单侧（左侧 $(u_0-\delta,u_0)$ 内导数为负）的 $f$ 不是 $u_0$ 处的局部极大。 -/
theorem s5b_not_isLocalMax_of_deriv_neg_left {f f' : ℝ → ℝ} {u0 δ : ℝ} (hδ : 0 < δ)
    (hc : ContinuousOn f (Icc (u0 - δ) u0))
    (hd : ∀ x ∈ Ioo (u0 - δ) u0, HasDerivAt f (f' x) x)
    (hneg : ∀ x ∈ Ioo (u0 - δ) u0, f' x < 0) : ¬ IsLocalMax f u0 := by
  have key : ∀ ε, 0 < ε → ε ≤ δ → f u0 < f (u0 - ε) := by
    intro ε hε hεδ
    obtain ⟨c, hc', hceq⟩ := exists_hasDerivAt_eq_slope f f' (show u0 - ε < u0 by linarith)
      (hc.mono (Icc_subset_Icc (by linarith) le_rfl))
      (fun x hx => hd x ⟨by linarith [hx.1], hx.2⟩)
    have hcn : f' c < 0 := hneg c ⟨by linarith [hc'.1], hc'.2⟩
    rw [hceq] at hcn
    have hpos : 0 < u0 - (u0 - ε) := by linarith
    rcases div_neg_iff.mp hcn with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith
  intro hmax
  have hmax' : ∀ᶠ y in nhds u0, f y ≤ f u0 := hmax
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hmax'
  have hη0 : 0 < min ε δ / 2 := half_pos (lt_min hε hδ)
  have hηδ : min ε δ / 2 ≤ δ := by linarith [min_le_right ε δ]
  have hdist : dist (u0 - min ε δ / 2) u0 < ε := by
    rw [Real.dist_eq, abs_of_neg (by linarith [min_le_left ε δ])]
    linarith [min_le_left ε δ]
  have h1 := hball hdist
  have h2 := key (min ε δ / 2) hη0 hηδ
  linarith

/-- 固定 $t$ 时，直线 $s+t=\pi$ 内部的点不是 $s\mapsto G(s,t)$ 的局部极大点。 -/
theorem not_isLocalMax_GFn_fst {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = π) :
    ¬ IsLocalMax (fun s' => GFn s' t) s := by
  obtain ⟨δ, hδ, hyp⟩ := s5b_exists_delta_fst hs hst ht
  refine s5b_not_isLocalMax_of_deriv_neg_left (f' := fun x =>
    -3 * Real.log |2 * Real.sin x| + 6 * Real.log |2 * Real.sin (x + t)| + 3 * uConst) hδ
    (s5b_continuous_GFn_fst t).continuousOn ?_ ?_
  · intro x hx
    obtain ⟨h1, h2, -⟩ := hyp x hx
    exact s5b_hasDerivAt_GFn_fst h1.ne' h2.ne'
  · intro x hx
    obtain ⟨h1, h2, h3⟩ := hyp x hx
    exact s5b_deriv_GFn_fst_neg h1 h2 h3

/-- 固定 $s$ 时，直线 $s+t=\pi$ 内部的点不是 $t\mapsto G(s,t)$ 的局部极大点。 -/
theorem not_isLocalMax_GFn_snd {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = π) :
    ¬ IsLocalMax (fun t' => GFn s t') t := by
  obtain ⟨δ, hδ, hyp⟩ := s5b_exists_delta_snd ht (by linarith : t + s = π) hs
  refine s5b_not_isLocalMax_of_deriv_neg_left (f' := fun x =>
    -2 * Real.log |2 * Real.sin x| + 6 * Real.log |2 * Real.sin (s + x)| + 4 * uConst) hδ
    (s5b_continuous_GFn_snd s).continuousOn ?_ ?_
  · intro x hx
    obtain ⟨h1, h2, -⟩ := hyp x hx
    exact s5b_hasDerivAt_GFn_snd h1.ne' h2.ne'
  · intro x hx
    obtain ⟨h1, h2, h3⟩ := hyp x hx
    exact s5b_deriv_GFn_snd_neg h1 h2 h3

/-- 直线 $s+t=\pi$ 内部的点不是 $G$ 的二维局部极大点。 -/
theorem not_isLocalMax_GFn {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = π) :
    ¬ IsLocalMax (fun p : ℝ × ℝ => GFn p.1 p.2) (s, t) := by
  intro h
  have hg : ContinuousAt (fun s' : ℝ => (s', t)) s :=
    (continuous_id.prodMk continuous_const).continuousAt
  exact not_isLocalMax_GFn_fst hs ht hst (h.comp_continuous (g := fun s' : ℝ => (s', t)) (b := s) hg)

/-- 固定 $t$ 时，直线 $s+t=\pi$ 内部的点不是 $s\mapsto b(s,t)$ 的局部极大点。 -/
theorem not_isLocalMax_bFn_fst {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = π) :
    ¬ IsLocalMax (fun s' => bFn s' t) s := by
  obtain ⟨δ, hδ, hyp⟩ := s5b_exists_delta_fst hs hst ht
  refine s5b_not_isLocalMax_of_deriv_neg_left (f' := fun x =>
    -Real.log |2 * Real.sin x| + 2 * Real.log |2 * Real.sin (x + t)| + uConst) hδ
    (s5b_continuous_bFn_fst t).continuousOn ?_ ?_
  · intro x hx
    obtain ⟨h1, h2, -⟩ := hyp x hx
    exact s5b_hasDerivAt_bFn_fst h1.ne' h2.ne'
  · intro x hx
    obtain ⟨h1, h2, h3⟩ := hyp x hx
    exact s5b_deriv_bFn_fst_neg h1 h2 h3

/-- 固定 $s$ 时，直线 $s+t=\pi$ 内部的点不是 $t\mapsto b(s,t)$ 的局部极大点。 -/
theorem not_isLocalMax_bFn_snd {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = π) :
    ¬ IsLocalMax (fun t' => bFn s t') t := by
  have hfun : (fun t' => bFn s t') = (fun t' => bFn t' s) :=
    funext fun t' => by unfold bFn; rw [add_comm t' s]; ring
  rw [hfun]
  exact not_isLocalMax_bFn_fst ht hs (by linarith)

/-- 直线 $s+t=\pi$ 内部的点不是 $b$ 的二维局部极大点。 -/
theorem not_isLocalMax_bFn {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = π) :
    ¬ IsLocalMax (fun p : ℝ × ℝ => bFn p.1 p.2) (s, t) := by
  intro h
  have hg : ContinuousAt (fun s' : ℝ => (s', t)) s :=
    (continuous_id.prodMk continuous_const).continuousAt
  exact not_isLocalMax_bFn_fst hs ht hst (h.comp_continuous (g := fun s' : ℝ => (s', t)) (b := s) hg)

end LinearVolumeBound
