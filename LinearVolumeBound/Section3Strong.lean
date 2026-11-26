module

public import LinearVolumeBound.RacahSum
public import LinearVolumeBound.Proposition41
public import LinearVolumeBound.AbelPlana
public import LinearVolumeBound.RectContour
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# 第 3 节加强分支：交错号的抵消（原稿第 197 至 262 行）

原稿把 $S=3\pi$ 的分支拆成连续段，在每段上用相邻项比构造全纯插值 $p(z)$（有限区间 Abel–Plana 公式），
再沿矩形 $I\times[-3,3]$ 对 $(\pi/h)p(z)/\sin(\pi z/h)$ 积分，把交错和的大小归结为三类实函数上界（第 259 至 262 行）。

本文件是陈述草稿：陈述按原稿顺序排列，注释标原稿行号与原文，证明全部留 `sorry`。
有限区间 Abel–Plana 公式本身已在 `AbelPlana.lean` 证出（`abelPlana_step`、`apPrim_sum`）。

## 记号

- `foldX h c k i`、`foldY h c k j`：第 $k$ 项的八个角模 $\pi$ 归约到 $[0,\pi)$（第 191 行的 $x_i$、$y_j$）。
- `segX h c P x i`、`segY h c P x j`：连续段 $[P,Q]$ 上沿实变量 $x$ 线性延拓的角（第 201 行），在 $x=hP$ 处等于
  第 $P$ 项的折叠角。
- `fZero h c P z`：第 214 行的 $F_0$。原稿写成「式中各实角在 $x$ 处求值」的 $\log\sin(y_j-iv)$ 等；
  由 $y_j(x)-iv=y_j(hP)-(z-hP)$、$x_i(x)+h+iv=x_i(hP)+h+(z-hP)$，这里直接写成 $z$ 的全纯式，
  `fZero_eq_manuscript` 说明两种写法相同。`Complex.log` 是主值对数。
- `hFn F h z₀ z`：第 222 行的 $H$。$\int_{z_0}^z$ 沿折线 $z_0\to\operatorname{Re}z\to z$ 取（竖带是凸集，与路径无关）。
- `pFn`：第 225 行的 $p(z)=|t_P|\exp(H(z)-H(hP))$。

## 约定值

- `Real.log 0 = 0`：`fZero_lattice` 只在 $t_k,t_{k+1}\ne0$ 的范围内用（`racahTerm_ne_zero`）。
- `Complex.log` 在负实轴上取 $\arg=\pi$：陈述只在正弦落在右半平面时使用（`sin_arg_re_mem`）。
- 自然数减法 `k - P`：只在 $P\le k$ 时出现。
- 被积函数不可积时积分取 0：`hFn` 的折线积分与反常积分、`apPrim`、`rectBoundary`。`hFn_eq_apPrim` 两边对任何 $F$ 都逐项相等，不依赖可积性；`rectBoundary` 的边上没有极点，被积函数处处连续。
- `tsum` 不可和时取 0：`lobachevskyRho` 在 $\rho>1$（即 $v<0$）时。`hasDerivWithinAt_lobachevskyRho_exp_zero` 只看 `Ici 0`，`hasDerivAt_lobachevskyRho_exp` 只在 $v>0$ 取值，两者都碰不到 $\rho>1$。
- `Complex.cot` 在零点取 0：`norm_cot_sq` 带了 `hne`，零点不进入陈述。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Finset MeasureTheory Set

/-! ### 记号 -/

/-- 第 $k$ 项折叠后的角 $x_i\in[0,\pi)$（第 191 行）。 -/
noncomputable def foldX (h : ℝ) (c : Fin 6 → ℕ) (k : ℕ) (i : Fin 4) : ℝ := reducePi (xAng h c k i)

/-- 第 $k$ 项折叠后的角 $y_j\in[0,\pi)$（第 191 行）。 -/
noncomputable def foldY (h : ℝ) (c : Fin 6 → ℕ) (k : ℕ) (j : Fin 4) : ℝ := reducePi (yAng h c k j)

/-- 「任一角距 $0$ 或 $\pi$ 不超过 $\varepsilon$」（第 199 行），角已在 $[0,\pi)$ 内。 -/
def NearEdge (ε : ℝ) (x y : Fin 4 → ℝ) : Prop :=
  (∃ i, x i ≤ ε ∨ π - ε ≤ x i) ∨ (∃ j, y j ≤ ε ∨ π - ε ≤ y j)

/-- 进入连续段的指标：$S=3\pi$，且没有角距 $0$ 或 $\pi$ 不超过 $\varepsilon$（第 199 行）。 -/
def RunIdx (ε h : ℝ) (c : Fin 6 → ℕ) (k : ℕ) : Prop :=
  totalAngle (foldX h c k) (foldY h c k) = 3 * π ∧ ¬ NearEdge ε (foldX h c k) (foldY h c k)

/-- 「极大连续整数段 $[P,Q]$」（第 199 行）：段内都是 `RunIdx`，两端外侧要么出了求和范围，要么不是 `RunIdx`。 -/
def IsMaxRun (ε h : ℝ) (r : ℕ) (c : Fin 6 → ℕ) (P Q : ℕ) : Prop :=
  P ≤ Q ∧ kMin c ≤ P ∧ Q ≤ kMax r c ∧ (∀ k, P ≤ k → k ≤ Q → RunIdx ε h c k) ∧
    (P = kMin c ∨ ¬ RunIdx ε h c (P - 1)) ∧ (Q = kMax r c ∨ ¬ RunIdx ε h c (Q + 1))

/-! ### 第 197 行：配对函数与连续变动 -/

/-- 「定义配对函数 $f(s,t)=\Lambda(s)+\Lambda(t)-2\Lambda(s+t)$，则 $\Phi=\frac14\sum_{i,j}f(x_i,y_j)$」。
已有 `octaPhi_eq_sum_pairF`，这里只是按原稿位置引用。 -/
theorem s5p_octaPhi_eq_quarter (x y : Fin 4 → ℝ) :
    octaPhi x y = 1 / 4 * ∑ i, ∑ j, pairF (x i) (y j) :=
  octaPhi_eq_sum_pairF x y

/-- 「只要各角在 $k$ 连续变动时未跨越 $\pi\mathbb Z$，$x_i$ 的变化率为 $h$」。 -/
theorem foldX_succ {h : ℝ} (hh : 0 < h) (c : Fin 6 → ℕ) (k : ℕ) (i : Fin 4)
    (hlt : foldX h c k i + h < π) : foldX h c (k + 1) i = foldX h c k i + h := by
  sorry

/-- 「$y_j$ 的变化率为 $-h$」（含 $y_4=-hk$）。 -/
theorem foldY_succ {h : ℝ} (hh : 0 < h) (c : Fin 6 → ℕ) (k : ℕ) (j : Fin 4)
    (hge : h ≤ foldY h c k j) : foldY h c (k + 1) j = foldY h c k j - h := by
  sorry

/-- 「所有交叉角和 $x_i+y_j$ 保持不变」。 -/
theorem foldX_add_foldY_succ {h : ℝ} (hh : 0 < h) (c : Fin 6 → ℕ) (k : ℕ) (i j : Fin 4)
    (hlt : foldX h c k i + h < π) (hge : h ≤ foldY h c k j) :
    foldX h c (k + 1) i + foldY h c (k + 1) j = foldX h c k i + foldY h c k j := by
  rw [foldX_succ hh c k i hlt, foldY_succ hh c k j hge]
  ring

/-! ### 第 199 行：留出孤立项，分解成极大连续段 -/

open scoped Classical in
/-- 「对于 $S=3\pi$ 的分支，先将任一角距 $0$ 或 $\pi$ 不超过 $\varepsilon$ 的项单独留出，余下指标分解为若干极大
连续整数段 $[P,Q]$」：求和范围分成「非 `RunIdx` 的项」（含 $S\ne3\pi$ 的项与留出的孤立项）与至多 $r$ 个极大段。 -/
theorem racah_sum_decomp (ε h : ℝ) {r : ℕ} (hr : 1 ≤ r) (c : Fin 6 → ℕ) :
    ∃ runs : Finset (ℕ × ℕ), (∀ pq ∈ runs, IsMaxRun ε h r c pq.1 pq.2) ∧ runs.card ≤ r ∧
      ∑ k ∈ Finset.Icc (kMin c) (kMax r c), racahTerm h c k =
        ∑ k ∈ (Finset.Icc (kMin c) (kMax r c)).filter (fun k => ¬ RunIdx ε h c k), racahTerm h c k +
          ∑ pq ∈ runs, ∑ k ∈ Finset.Icc pq.1 pq.2, racahTerm h c k := by
  sorry

/-! ### 第 201 行：线性延拓与端点 -/

/-- 连续段上沿实变量 $x$ 线性延拓的 $x_i$：$x_i'(x)=1$（第 201 行）。 -/
noncomputable def segX (h : ℝ) (c : Fin 6 → ℕ) (P : ℕ) (x : ℝ) (i : Fin 4) : ℝ :=
  foldX h c P i + (x - h * P)

/-- 连续段上沿实变量 $x$ 线性延拓的 $y_j$：$y_j'(x)=-1$（第 201 行）。 -/
noncomputable def segY (h : ℝ) (c : Fin 6 → ℕ) (P : ℕ) (x : ℝ) (j : Fin 4) : ℝ :=
  foldY h c P j - (x - h * P)

/-- $I=[h(P-1/2),h(Q+1/2)]$（第 201 行）。 -/
noncomputable def segI (h : ℝ) (P Q : ℕ) : Set ℝ := Icc (h * (P - 1 / 2)) (h * (Q + 1 / 2))

/-- 段内格点上线性延拓与折叠角一致（由 `foldX_succ`、`foldY_succ` 归纳）。 -/
theorem seg_lattice {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hhε : h < ε / 8) {r : ℕ} {c : Fin 6 → ℕ}
    {P Q : ℕ} (hrun : IsMaxRun ε h r c P Q) {k : ℕ} (hPk : P ≤ k) (hkQ : k ≤ Q) :
    segX h c P (h * k) = foldX h c k ∧ segY h c P (h * k) = foldY h c k := by
  sorry

/-- 「整个 $I$ 上总角恒为 $3\pi$」。 -/
theorem totalAngle_seg {ε h : ℝ} {r : ℕ} {c : Fin 6 → ℕ} {P Q : ℕ} (hrun : IsMaxRun ε h r c P Q)
    (x : ℝ) : totalAngle (segX h c P x) (segY h c P x) = 3 * π := by
  sorry

/-- 「每个角距端点 $0,\pi$ 至少为 $\varepsilon-h/2$」。 -/
theorem seg_angles_far {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hhε : h < ε / 8) {r : ℕ}
    {c : Fin 6 → ℕ} {P Q : ℕ} (hrun : IsMaxRun ε h r c P Q) {x : ℝ} (hx : x ∈ segI h P Q) :
    (∀ i, ε - h / 2 ≤ segX h c P x i ∧ segX h c P x i ≤ π - (ε - h / 2)) ∧
      (∀ j, ε - h / 2 ≤ segY h c P x j ∧ segY h c P x j ≤ π - (ε - h / 2)) := by
  sorry

/-- 「若外侧相邻整数仍在求和支集内，因段端距边界大于 $h$，总角未变，段的终止必因外侧某角落入 $\varepsilon$ 邻域」
（左端）。 -/
theorem run_left_outer_near {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hhε : h < ε / 8) {r : ℕ}
    {c : Fin 6 → ℕ} {P Q : ℕ} (hrun : IsMaxRun ε h r c P Q) (hP : kMin c < P) :
    NearEdge ε (foldX h c (P - 1)) (foldY h c (P - 1)) := by
  sorry

/-- 同上（右端）。 -/
theorem run_right_outer_near {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hhε : h < ε / 8) {r : ℕ}
    {c : Fin 6 → ℕ} {P Q : ℕ} (hrun : IsMaxRun ε h r c P Q) (hQ : Q < kMax r c) :
    NearEdge ε (foldX h c (Q + 1)) (foldY h c (Q + 1)) := by
  sorry

/-- 「若触及自然支集端点，则 $k=k_-$ 时某 $x_i=0$」。 -/
theorem foldX_kMin_eq_zero (h : ℝ) (c : Fin 6 → ℕ) : ∃ i, foldX h c (kMin c) i = 0 := by
  sorry

/-- 「$k=k_+$ 时某 $y_j=0$ 或 $k=r-2$（此时 $y_4=2h$）」。 -/
theorem foldY_kMax {a r : ℕ} (ha : 1 ≤ a) (hr3 : 3 ≤ r) (hsmall : 2 * stepH a r < π)
    (c : Fin 6 → ℕ) :
    (∃ j : Fin 3, foldY (stepH a r) c (kMax r c) j.castSucc = 0) ∨
      (kMax r c = r - 2 ∧ foldY (stepH a r) c (r - 2) 3 = 2 * stepH a r) := by
  sorry

/-- 「$I$ 的每个端点处必有至少一角距 $0$ 或 $\pi$ 不超过 $2\varepsilon$」（左端点 $x=h(P-1/2)$）。 -/
theorem seg_left_end_near {a : ℕ} (ha : 1 ≤ a) {ε : ℝ} (hε : 0 < ε) {r : ℕ} (hr3 : 3 ≤ r)
    (hhε : stepH a r < ε / 8) {c : Fin 6 → ℕ} {P Q : ℕ} (hrun : IsMaxRun ε (stepH a r) r c P Q) :
    NearEdge (2 * ε) (segX (stepH a r) c P (stepH a r * (P - 1 / 2)))
      (segY (stepH a r) c P (stepH a r * (P - 1 / 2))) := by
  sorry

/-- 同上（右端点 $x=h(Q+1/2)$）。 -/
theorem seg_right_end_near {a : ℕ} (ha : 1 ≤ a) {ε : ℝ} (hε : 0 < ε) {r : ℕ} (hr3 : 3 ≤ r)
    (hhε : stepH a r < ε / 8) {c : Fin 6 → ℕ} {P Q : ℕ} (hrun : IsMaxRun ε (stepH a r) r c P Q) :
    NearEdge (2 * ε) (segX (stepH a r) c P (stepH a r * (Q + 1 / 2)))
      (segY (stepH a r) c P (stepH a r * (Q + 1 / 2))) := by
  sorry

/-! ### 第 203 至 209 行：相邻项比与交错号 -/

/-- 「由 (3.1) 约去公因子，得相邻项之比
$-t_{k+1}/t_k=\sin(hk+2h)\prod_j\sin(hQ_j-hk)/\prod_i\sin(hk-hT_i+h)$」。 -/
theorem racahTerm_succ_ratio {a r : ℕ} (ha : 1 ≤ a) (hr : Odd r) (hr3 : 3 ≤ r)
    (hcop : Nat.Coprime a r) {c : Fin 6 → ℕ} (hc : Admissible r c) {k : ℕ} (hk0 : kMin c ≤ k)
    (hk1 : k + 1 ≤ kMax r c) :
    -(racahTerm (stepH a r) c (k + 1) / racahTerm (stepH a r) c k) =
      Real.sin (stepH a r * k + 2 * stepH a r) *
          (∏ j : Fin 3, Real.sin (stepH a r * qHalf c j - stepH a r * k)) /
        ∏ i, Real.sin (stepH a r * k - stepH a r * tHalf c i + stepH a r) := by
  sorry

/-- 「将首因子写作 $-\sin(-hk-2h)$。八个未折叠角与对应代表之差总计为 $-3\pi$，恰好在正弦商中产生一个负号将其
抵消」：$S=3\pi$、移位后的折叠角在 $(0,\pi)$ 中时，比值等于折叠角的正弦商。 -/
theorem ratio_eq_folded {h : ℝ} {r : ℕ} {c : Fin 6 → ℕ} (hc : Admissible r c) (k : ℕ)
    (hS : totalAngle (foldX h c k) (foldY h c k) = 3 * π)
    (hx : ∀ i, foldX h c k i + h < π) (hy : 2 * h < foldY h c k 3) :
    Real.sin (h * k + 2 * h) * (∏ j : Fin 3, Real.sin (h * qHalf c j - h * k)) /
        ∏ i, Real.sin (h * k - h * tHalf c i + h) =
      Real.sin (foldY h c k 3 - 2 * h) * (∏ j : Fin 3, Real.sin (foldY h c k j.castSucc)) /
        ∏ i, Real.sin (foldX h c k i + h) := by
  sorry

/-- 「而移位后的折叠角均在 $(0,\pi)$ 中，故右端为正」。 -/
theorem folded_ratio_pos {h : ℝ} {c : Fin 6 → ℕ} {k : ℕ}
    (hx0 : ∀ i, 0 < foldX h c k i + h) (hx : ∀ i, foldX h c k i + h < π)
    (hy0 : ∀ j : Fin 3, 0 < foldY h c k j.castSucc) (hy : 2 * h < foldY h c k 3) :
    0 < Real.sin (foldY h c k 3 - 2 * h) * (∏ j : Fin 3, Real.sin (foldY h c k j.castSucc)) /
        ∏ i, Real.sin (foldX h c k i + h) := by
  sorry

/-- 「同一连续段内 $t_k$ 仅差交替符号，公共相位可整体提出」。 -/
theorem racahTerm_run_sign {a : ℕ} (ha : 1 ≤ a) {ε : ℝ} (hε : 0 < ε) {r : ℕ} (hr : Odd r)
    (hr3 : 3 ≤ r) (hcop : Nat.Coprime a r) (hhε : stepH a r < ε / 8) {c : Fin 6 → ℕ}
    (hc : Admissible r c) {P Q : ℕ} (hrun : IsMaxRun ε (stepH a r) r c P Q) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ k, P ≤ k → k ≤ Q →
      racahTerm (stepH a r) c k = σ * (-1) ^ k * |racahTerm (stepH a r) c k| := by
  sorry

/-! ### 第 211 至 217 行：$F_0$ -/

/-- $F_0$（第 214 行），写成 $z$ 的全纯式（见文件头）。 -/
noncomputable def fZero (h : ℝ) (c : Fin 6 → ℕ) (P : ℕ) (z : ℂ) : ℂ :=
  Complex.log (Complex.sin (foldY h c P 3 - 2 * h - (z - h * P))) +
    ∑ j : Fin 3, Complex.log (Complex.sin (foldY h c P j.castSucc - (z - h * P))) -
    ∑ i, Complex.log (Complex.sin (foldX h c P i + h + (z - h * P)))

/-- 与原稿第 214 行的写法一致：$z=x+iv$，各实角在 $x$ 处求值。 -/
theorem fZero_eq_manuscript (h : ℝ) (c : Fin 6 → ℕ) (P : ℕ) (z : ℂ) :
    fZero h c P z =
      Complex.log (Complex.sin (segY h c P z.re 3 - 2 * h - z.im * Complex.I)) +
        ∑ j : Fin 3, Complex.log (Complex.sin (segY h c P z.re j.castSucc - z.im * Complex.I)) -
        ∑ i, Complex.log (Complex.sin (segX h c P z.re i + h + z.im * Complex.I)) := by
  have eY : ∀ a : ℝ, ((a - (z.re - h * P) : ℝ) : ℂ) - z.im * Complex.I = (a : ℂ) - (z - h * P) := by
    intro a; apply Complex.ext <;> simp
  have eX : ∀ a : ℝ, ((a + (z.re - h * P) : ℝ) : ℂ) + z.im * Complex.I = (a : ℂ) + (z - h * P) := by
    intro a; apply Complex.ext <;> simp
  have e3 : ((segY h c P z.re 3 : ℝ) : ℂ) - 2 * h - z.im * Complex.I =
      ((foldY h c P 3 - 2 * h : ℝ) : ℂ) - (z - h * P) := by
    rw [← eY]; unfold segY; push_cast; ring
  have ej : ∀ j : Fin 3, ((segY h c P z.re j.castSucc : ℝ) : ℂ) - z.im * Complex.I =
      ((foldY h c P j.castSucc : ℝ) : ℂ) - (z - h * P) := fun j => eY _
  have ei : ∀ i : Fin 4, ((segX h c P z.re i : ℝ) : ℂ) + h + z.im * Complex.I =
      ((foldX h c P i + h : ℝ) : ℂ) + (z - h * P) := by
    intro i; rw [← eX]; unfold segX; push_cast; ring
  simp only [e3, ej, ei, fZero]
  push_cast
  ring_nf

/-- 「因各正弦实部均落于 $[\varepsilon/2,\pi-\varepsilon/2]$」：原稿说的是八个正弦的自变量的实部
（见 `docs/证明分析/推断登记.md`）。 -/
theorem sin_arg_re_mem {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hhε : h < ε / 8) {r : ℕ}
    {c : Fin 6 → ℕ} {P Q : ℕ} (hrun : IsMaxRun ε h r c P Q) {x : ℝ} (hx : x ∈ segI h P Q) :
    (segY h c P x 3 - 2 * h ∈ Icc (ε / 2) (π - ε / 2)) ∧
      (∀ j : Fin 3, segY h c P x j.castSucc ∈ Icc (ε / 2) (π - ε / 2)) ∧
      (∀ i, segX h c P x i + h ∈ Icc (ε / 2) (π - ε / 2)) := by
  obtain ⟨hX, hY⟩ := seg_angles_far hε hh hhε hrun hx
  refine ⟨⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩, fun i => ⟨?_, ?_⟩⟩
  · linarith [(hY 3).1]
  · linarith [(hY 3).2]
  · linarith [(hY j.castSucc).1]
  · linarith [(hY j.castSucc).2]
  · linarith [(hX i).1]
  · linarith [(hX i).2]

/-- $\operatorname{Re}\sin w=\sin(\operatorname{Re}w)\cosh(\operatorname{Im}w)$。 -/
theorem s3b2_sin_re (w : ℂ) : (Complex.sin w).re = Real.sin w.re * Real.cosh w.im := by
  conv_lhs => rw [← Complex.re_add_im w, Complex.sin_add_mul_I]
  simp [Complex.sin_ofReal_re, Complex.cos_ofReal_re, Complex.sinh_ofReal_re, Complex.cosh_ofReal_re,
    Complex.sin_ofReal_im, Complex.cos_ofReal_im, Complex.sinh_ofReal_im, Complex.cosh_ofReal_im]

/-- $\operatorname{Im}\sin w=\cos(\operatorname{Re}w)\sinh(\operatorname{Im}w)$。 -/
theorem s3b2_sin_im (w : ℂ) : (Complex.sin w).im = Real.cos w.re * Real.sinh w.im := by
  conv_lhs => rw [← Complex.re_add_im w, Complex.sin_add_mul_I]
  simp [Complex.sin_ofReal_re, Complex.cos_ofReal_re, Complex.sinh_ofReal_re, Complex.cosh_ofReal_re,
    Complex.sin_ofReal_im, Complex.cos_ofReal_im, Complex.sinh_ofReal_im, Complex.cosh_ofReal_im]

/-- $\|\sin(t+iv)\|^2=\sin^2t+\sinh^2v$。 -/
theorem s3b2_norm_sin_sq (w : ℂ) :
    ‖Complex.sin w‖ ^ 2 = Real.sin w.re ^ 2 + Real.sinh w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, s3b2_sin_re, s3b2_sin_im]
  have h1 := Real.cosh_sq w.im
  have h2 := Real.sin_sq_add_cos_sq w.re
  linear_combination (Real.sin w.re ^ 2) * h1 + (Real.sinh w.im ^ 2) * h2

/-- $u\in[m,\pi-m]$、$m>0$ 时 $0<\sin m\le\sin u$。 -/
theorem s3b2_sin_ge {m u : ℝ} (hm : 0 < m) (hu : u ∈ Icc m (π - m)) :
    0 < Real.sin m ∧ Real.sin m ≤ Real.sin u := by
  obtain ⟨h1, h2⟩ := hu
  have hmπ : m ≤ π / 2 := by linarith
  refine ⟨Real.sin_pos_of_pos_of_lt_pi hm (by linarith [Real.pi_pos]), ?_⟩
  by_cases hu2 : u ≤ π / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hu2 h1
  · rw [← Real.sin_pi_sub u]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- 自变量实部在 $(0,\pi)$ 中时，$\sin w$ 的实部为正，落在主值对数的可微区域内。 -/
theorem s3b2_sin_mem_slitPlane {w : ℂ} (h0 : 0 < w.re) (hπ : w.re < π) :
    Complex.sin w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  rw [s3b2_sin_re]
  exact mul_pos (Real.sin_pos_of_pos_of_lt_pi h0 hπ) (Real.cosh_pos _)

/-- 在实部 $x$ 处，$F_0$ 的八个正弦自变量的实部都落在 $[m,\pi-m]$ 中（与 `sin_arg_re_mem` 的结论同形）。 -/
def s3b2_ArgsIn (m h : ℝ) (c : Fin 6 → ℕ) (P : ℕ) (x : ℝ) : Prop :=
  segY h c P x 3 - 2 * h ∈ Icc m (π - m) ∧
    (∀ j : Fin 3, segY h c P x j.castSucc ∈ Icc m (π - m)) ∧
    (∀ i, segX h c P x i + h ∈ Icc m (π - m))

theorem s3b2_argY_re (h a : ℝ) (P : ℕ) (z : ℂ) :
    ((a : ℂ) - (z - h * P)).re = a - (z.re - h * P) := by simp

theorem s3b2_argX_re (h a : ℝ) (P : ℕ) (z : ℂ) :
    ((a : ℂ) + (z - h * P)).re = a + (z.re - h * P) := by simp

/-- `s3b2_ArgsIn` 写成 `fZero` 里八个自变量的实部。 -/
theorem s3b2_args_re {m h : ℝ} {c : Fin 6 → ℕ} {P : ℕ} {z : ℂ} (hA : s3b2_ArgsIn m h c P z.re) :
    (((foldY h c P 3 - 2 * h : ℝ) : ℂ) - (z - h * P)).re ∈ Icc m (π - m) ∧
      (∀ j : Fin 3, (((foldY h c P j.castSucc : ℝ) : ℂ) - (z - h * P)).re ∈ Icc m (π - m)) ∧
      (∀ i, (((foldX h c P i + h : ℝ) : ℂ) + (z - h * P)).re ∈ Icc m (π - m)) := by
  obtain ⟨h3, hj, hi⟩ := hA
  refine ⟨?_, fun j => ?_, fun i => ?_⟩
  · rw [s3b2_argY_re h _]; convert h3 using 1; unfold segY; ring
  · rw [s3b2_argY_re h _]; convert hj j using 1; unfold segY; ring
  · rw [s3b2_argX_re]; convert hi i using 1; unfold segX; ring

/-- `fZero` 的自变量写成「实常数 $\mp(z-hP)$」。 -/
theorem s3b2_fZero_eq_args (h : ℝ) (c : Fin 6 → ℕ) (P : ℕ) :
    fZero h c P = fun z => Complex.log (Complex.sin (((foldY h c P 3 - 2 * h : ℝ) : ℂ) - (z - h * P))) +
      ∑ j : Fin 3, Complex.log (Complex.sin (((foldY h c P j.castSucc : ℝ) : ℂ) - (z - h * P))) -
      ∑ i, Complex.log (Complex.sin (((foldX h c P i + h : ℝ) : ℂ) + (z - h * P))) := by
  funext z; unfold fZero; push_cast; rfl

/-- $F_0'$：八个余切之和（分子三项与首项取 $-\cot$，分母四项取 $-\cot$）。 -/
noncomputable def s3b2_dZero (h : ℝ) (c : Fin 6 → ℕ) (P : ℕ) (z : ℂ) : ℂ :=
  -(Complex.cos (foldY h c P 3 - 2 * h - (z - h * P)) /
      Complex.sin (foldY h c P 3 - 2 * h - (z - h * P))) +
    ∑ j : Fin 3, -(Complex.cos (foldY h c P j.castSucc - (z - h * P)) /
      Complex.sin (foldY h c P j.castSucc - (z - h * P))) -
    ∑ i, Complex.cos (foldX h c P i + h + (z - h * P)) /
      Complex.sin (foldX h c P i + h + (z - h * P))

theorem s3b2_dZero_eq_args (h : ℝ) (c : Fin 6 → ℕ) (P : ℕ) :
    s3b2_dZero h c P = fun z =>
      -(Complex.cos (((foldY h c P 3 - 2 * h : ℝ) : ℂ) - (z - h * P)) /
        Complex.sin (((foldY h c P 3 - 2 * h : ℝ) : ℂ) - (z - h * P))) +
      ∑ j : Fin 3, -(Complex.cos (((foldY h c P j.castSucc : ℝ) : ℂ) - (z - h * P)) /
        Complex.sin (((foldY h c P j.castSucc : ℝ) : ℂ) - (z - h * P))) +
      ∑ i, -(Complex.cos (((foldX h c P i + h : ℝ) : ℂ) + (z - h * P)) /
        Complex.sin (((foldX h c P i + h : ℝ) : ℂ) + (z - h * P))) := by
  funext z; unfold s3b2_dZero; push_cast; simp only [Finset.sum_neg_distrib]; ring

theorem s3b2_hasDerivAt_logSin_sub {a z : ℂ} {h : ℝ} {P : ℕ}
    (h0 : 0 < (a - (z - h * P)).re) (hπ : (a - (z - h * P)).re < π) :
    HasDerivAt (fun z => Complex.log (Complex.sin (a - (z - h * P))))
      (-(Complex.cos (a - (z - h * P)) / Complex.sin (a - (z - h * P)))) z := by
  have hA : HasDerivAt (fun z : ℂ => a - (z - h * P)) (-1) z := by
    simpa using ((hasDerivAt_id z).sub_const ((h : ℂ) * P)).const_sub a
  have := (hA.csin).clog (s3b2_sin_mem_slitPlane h0 hπ)
  convert this using 1
  ring

theorem s3b2_hasDerivAt_logSin_add {a z : ℂ} {h : ℝ} {P : ℕ}
    (h0 : 0 < (a + (z - h * P)).re) (hπ : (a + (z - h * P)).re < π) :
    HasDerivAt (fun z => Complex.log (Complex.sin (a + (z - h * P))))
      (Complex.cos (a + (z - h * P)) / Complex.sin (a + (z - h * P))) z := by
  have hA : HasDerivAt (fun z : ℂ => a + (z - h * P)) 1 z := by
    simpa using ((hasDerivAt_id z).sub_const ((h : ℂ) * P)).const_add a
  have := (hA.csin).clog (s3b2_sin_mem_slitPlane h0 hπ)
  convert this using 1
  ring

/-- 八个自变量的实部在 $[m,\pi-m]$ 中时，$F_0$ 在 $z$ 处可导，导数为 `s3b2_dZero`。 -/
theorem s3b2_hasDerivAt_fZero {m h : ℝ} (hm : 0 < m) {c : Fin 6 → ℕ} {P : ℕ} {z : ℂ}
    (hA : s3b2_ArgsIn m h c P z.re) : HasDerivAt (fZero h c P) (s3b2_dZero h c P z) z := by
  obtain ⟨h3, hj, hi⟩ := s3b2_args_re hA
  rw [s3b2_fZero_eq_args, s3b2_dZero_eq_args]
  have hpos : ∀ {u : ℝ}, u ∈ Icc m (π - m) → 0 < u ∧ u < π := fun hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  refine ((s3b2_hasDerivAt_logSin_sub (hpos h3).1 (hpos h3).2).add
    (HasDerivAt.fun_sum fun j _ => s3b2_hasDerivAt_logSin_sub (hpos (hj j)).1 (hpos (hj j)).2)).sub
    (HasDerivAt.fun_sum fun i _ => s3b2_hasDerivAt_logSin_add (hpos (hi i)).1 (hpos (hi i)).2)
    |>.congr_deriv ?_
  simp only [Finset.sum_neg_distrib]; ring

/-- 「$F_0$ 可从实轴上的实对数唯一解析延拓至该竖带的开邻域」：$w\mapsto F_0(hw)$ 在包含闭竖带
$\{P\le\operatorname{Re}w\le Q\}$ 的开竖带上全纯（`AbelPlana.lean` 的前提形式）。 -/
theorem fZero_apHolo {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hhε : h < ε / 8) {r : ℕ}
    {c : Fin 6 → ℕ} {P Q : ℕ} (hrun : IsMaxRun ε h r c P Q) :
    ApHolo (fun w => fZero h c P (h * w)) P Q := by
  refine ⟨P - 1 / 2, Q + 1 / 2, by linarith, by linarith, fun w hw => ?_⟩
  have hx : (↑h * w).re ∈ segI h P Q := by
    obtain ⟨h1, h2⟩ := hw
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact ⟨by nlinarith, by nlinarith⟩
  have hd := s3b2_hasDerivAt_fZero (by linarith : 0 < ε / 2) (sin_arg_re_mem hε hh hhε hrun hx)
  exact ((hd.differentiableAt.comp w ((differentiableAt_id).const_mul (h : ℂ)))).differentiableWithinAt

/-- 实轴上（$\operatorname{Im}w=0$）自变量实部在 $(0,\pi)$ 中时，$\log\sin w$ 取实值。 -/
theorem s3b2_log_sin_im_eq_zero {w : ℂ} (h0 : 0 < w.re) (hπ : w.re < π) (him : w.im = 0) :
    (Complex.log (Complex.sin w)).im = 0 := by
  rw [Complex.log_im, Complex.arg_eq_zero_iff, s3b2_sin_re, s3b2_sin_im, him, Real.sinh_zero,
    Real.cosh_zero]
  exact ⟨by nlinarith [Real.sin_pos_of_pos_of_lt_pi h0 hπ], by ring⟩

/-- 实轴上 $F_0$ 取实值（主值对数在正实数上就是实对数）。 -/
theorem fZero_im_real {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hhε : h < ε / 8) {r : ℕ}
    {c : Fin 6 → ℕ} {P Q : ℕ} (hrun : IsMaxRun ε h r c P Q) {x : ℝ} (hx : x ∈ segI h P Q) :
    (fZero h c P x).im = 0 := by
  have hA : s3b2_ArgsIn (ε / 2) h c P (x : ℂ).re := by
    rw [Complex.ofReal_re]; exact sin_arg_re_mem hε hh hhε hrun hx
  obtain ⟨h3, hj, hi⟩ := s3b2_args_re hA
  have key : ∀ w : ℂ, w.re ∈ Icc (ε / 2) (π - ε / 2) → w.im = 0 →
      (Complex.log (Complex.sin w)).im = 0 := fun w hw him =>
    s3b2_log_sin_im_eq_zero (by linarith [hw.1]) (by linarith [hw.2]) him
  rw [s3b2_fZero_eq_args]
  simp only [Complex.add_im, Complex.sub_im, Complex.im_sum]
  rw [key _ h3 (by simp), Finset.sum_eq_zero fun j _ => key _ (hj j) (by simp),
    Finset.sum_eq_zero fun i _ => key _ (hi i) (by simp)]
  ring

/-- $\operatorname{Re}\cos w=\cos(\operatorname{Re}w)\cosh(\operatorname{Im}w)$。 -/
theorem s3b2_cos_re (w : ℂ) : (Complex.cos w).re = Real.cos w.re * Real.cosh w.im := by
  conv_lhs => rw [← Complex.re_add_im w, Complex.cos_add_mul_I]
  simp [Complex.sin_ofReal_re, Complex.cos_ofReal_re, Complex.sinh_ofReal_re, Complex.cosh_ofReal_re,
    Complex.sin_ofReal_im, Complex.cos_ofReal_im, Complex.sinh_ofReal_im, Complex.cosh_ofReal_im]

/-- $\operatorname{Im}\cos w=-\sin(\operatorname{Re}w)\sinh(\operatorname{Im}w)$。 -/
theorem s3b2_cos_im (w : ℂ) : (Complex.cos w).im = -(Real.sin w.re * Real.sinh w.im) := by
  conv_lhs => rw [← Complex.re_add_im w, Complex.cos_add_mul_I]
  simp [Complex.sin_ofReal_re, Complex.cos_ofReal_re, Complex.sinh_ofReal_re, Complex.cosh_ofReal_re,
    Complex.sin_ofReal_im, Complex.cos_ofReal_im, Complex.sinh_ofReal_im, Complex.cosh_ofReal_im]

/-- $\|\cos(t+iv)\|^2=\cos^2t+\sinh^2v$。 -/
theorem s3b2_norm_cos_sq (w : ℂ) :
    ‖Complex.cos w‖ ^ 2 = Real.cos w.re ^ 2 + Real.sinh w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, s3b2_cos_re, s3b2_cos_im]
  have h1 := Real.cosh_sq w.im
  have h2 := Real.sin_sq_add_cos_sq w.re
  linear_combination (Real.cos w.re ^ 2) * h1 + (Real.sinh w.im ^ 2) * h2

/-- 「由 $|\cot(t+iv)|^2=(\cos^2t+\sinh^2v)/(\sin^2t+\sinh^2v)$」。 -/
theorem norm_cot_sq (t v : ℝ) (hne : Real.sin t ^ 2 + Real.sinh v ^ 2 ≠ 0) :
    ‖Complex.cot (t + v * Complex.I)‖ ^ 2 =
      (Real.cos t ^ 2 + Real.sinh v ^ 2) / (Real.sin t ^ 2 + Real.sinh v ^ 2) := by
  rw [Complex.cot_eq_cos_div_sin, norm_div, div_pow, s3b2_norm_sin_sq, s3b2_norm_cos_sq]
  simp

/-- 自变量实部在 $[m,\pi-m]$ 中时 $\|\sin w\|\ge\sin m$。 -/
theorem s3b2_norm_sin_ge {m : ℝ} (hm : 0 < m) {w : ℂ} (hw : w.re ∈ Icc m (π - m)) :
    Real.sin m ≤ ‖Complex.sin w‖ := by
  obtain ⟨hs0, hs⟩ := s3b2_sin_ge hm hw
  have h2 : Real.sin m ^ 2 ≤ ‖Complex.sin w‖ ^ 2 := by
    rw [s3b2_norm_sin_sq]
    nlinarith [sq_nonneg (Real.sinh w.im)]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h2

/-- 自变量实部在 $[m,\pi-m]$ 中时 $\|\cot w\|\le1/\sin m$：由 `norm_cot_sq`，
$(\cos^2t+s)/(\sin^2t+s)\le1/\sin^2t$（$s=\sinh^2v\ge0$）。 -/
theorem s3b2_norm_cot_le {m : ℝ} (hm : 0 < m) {w : ℂ} (hw : w.re ∈ Icc m (π - m)) :
    ‖Complex.cos w / Complex.sin w‖ ≤ 1 / Real.sin m := by
  obtain ⟨hs0, hs⟩ := s3b2_sin_ge hm hw
  have hS : 0 < Real.sin w.re := lt_of_lt_of_le hs0 hs
  have hne : Real.sin w.re ^ 2 + Real.sinh w.im ^ 2 ≠ 0 := by positivity
  have hcot := norm_cot_sq w.re w.im hne
  rw [Complex.re_add_im, Complex.cot_eq_cos_div_sin] at hcot
  have hsq : ‖Complex.cos w / Complex.sin w‖ ^ 2 ≤ (1 / Real.sin w.re) ^ 2 := by
    rw [hcot, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have := Real.sin_sq_add_cos_sq w.re
    have h1 : Real.sin w.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.cos w.re)]
    nlinarith [sq_nonneg (Real.sinh w.im), sq_nonneg (Real.cos w.re), sq_nonneg (Real.sin w.re)]
  have h1 := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  exact h1.trans (one_div_le_one_div_of_le hs0 hs)

/-- 八项和的三角不等式（`fZero` 及其导数的形状：首项、三项和、四项和）。 -/
theorem s3b2_norm8_le {E : Type*} [SeminormedAddCommGroup E] (a b0 b1 b2 c0 c1 c2 c3 : E) :
    ‖a + (b0 + b1 + b2) + (c0 + c1 + c2 + c3)‖ ≤
      ‖a‖ + ‖b0‖ + ‖b1‖ + ‖b2‖ + ‖c0‖ + ‖c1‖ + ‖c2‖ + ‖c3‖ := by
  calc _ ≤ ‖a‖ + ‖b0 + b1 + b2‖ + ‖c0 + c1 + c2 + c3‖ := norm_add₃_le
    _ ≤ ‖a‖ + (‖b0‖ + ‖b1‖ + ‖b2‖) + (‖c0‖ + ‖c1‖ + ‖c2‖ + ‖c3‖) := by
        gcongr
        · exact norm_add₃_le
        · exact norm_add₄_le
    _ = _ := by ring

/-- 同上，四项和取减号。 -/
theorem s3b2_norm8_sub_le {E : Type*} [SeminormedAddCommGroup E] (a b0 b1 b2 c0 c1 c2 c3 : E) :
    ‖a + (b0 + b1 + b2) - (c0 + c1 + c2 + c3)‖ ≤
      ‖a‖ + ‖b0‖ + ‖b1‖ + ‖b2‖ + ‖c0‖ + ‖c1‖ + ‖c2‖ + ‖c3‖ := by
  have := s3b2_norm8_le a b0 b1 b2 (-c0) (-c1) (-c2) (-c3)
  simp only [norm_neg] at this
  convert this using 2
  abel

/-- 八个自变量的实部在 $[m,\pi-m]$ 中时 $\|F_0'\|\le8/\sin m$。 -/
theorem s3b2_norm_dZero_le {m h : ℝ} (hm : 0 < m) {c : Fin 6 → ℕ} {P : ℕ} {z : ℂ}
    (hA : s3b2_ArgsIn m h c P z.re) : ‖s3b2_dZero h c P z‖ ≤ 8 * (1 / Real.sin m) := by
  obtain ⟨h3, hj, hi⟩ := s3b2_args_re hA
  rw [s3b2_dZero_eq_args]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four]
  have b3 := s3b2_norm_cot_le hm h3
  have b0 := s3b2_norm_cot_le hm (hj 0)
  have b1 := s3b2_norm_cot_le hm (hj 1)
  have b2 := s3b2_norm_cot_le hm (hj 2)
  have c0 := s3b2_norm_cot_le hm (hi 0)
  have c1 := s3b2_norm_cot_le hm (hi 1)
  have c2 := s3b2_norm_cot_le hm (hi 2)
  have c3 := s3b2_norm_cot_le hm (hi 3)
  refine (s3b2_norm8_le _ _ _ _ _ _ _ _).trans ?_
  simp only [norm_neg]
  linarith

/-- 「知 $F_0'$ 在竖带内一致有界」：常数只依赖 $\varepsilon$。 -/
theorem fZero_deriv_bounded {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (h : ℝ) (r : ℕ) (c : Fin 6 → ℕ) (P Q : ℕ), 0 < h → h < ε / 8 →
      IsMaxRun ε h r c P Q → ∀ z : ℂ, z.re ∈ segI h P Q →
        ∃ d : ℂ, HasDerivAt (fZero h c P) d z ∧ ‖d‖ ≤ M := by
  refine ⟨max 0 (8 * (1 / Real.sin (ε / 2))), le_max_left _ _, fun h r c P Q hh hhε hrun z hz => ?_⟩
  have hA := sin_arg_re_mem hε hh hhε hrun hz
  exact ⟨_, s3b2_hasDerivAt_fZero (by linarith) hA,
    (s3b2_norm_dZero_le (by linarith) hA).trans (le_max_right _ _)⟩

theorem s3b2_clog_sin_ofReal {u : ℝ} (hu : 0 < Real.sin u) :
    Complex.log (Complex.sin (u : ℂ)) = (Real.log (Real.sin u) : ℂ) := by
  rw [← Complex.ofReal_sin, Complex.ofReal_log hu.le]

theorem s3b2_stepH_pos {a r : ℕ} (ha : 1 ≤ a) (hr3 : 3 ≤ r) : 0 < stepH a r := by
  unfold stepH
  have : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  positivity

/-- 格点处的计算：段内格点上线性延拓等于折叠角，相邻项比等于折叠角的正弦商且为正时，
$F_0(hk)=\log|t_{k+1}/t_k|$。 -/
theorem s3b2_fZero_lattice_of_ratio {h : ℝ} {c : Fin 6 → ℕ} {P k : ℕ} {t t' : ℝ}
    (hseg : segX h c P (h * k) = foldX h c k ∧ segY h c P (h * k) = foldY h c k)
    (s3 : 0 < Real.sin (foldY h c k 3 - 2 * h))
    (sj : ∀ j : Fin 3, 0 < Real.sin (foldY h c k j.castSucc))
    (si : ∀ i, 0 < Real.sin (foldX h c k i + h))
    (hratio : -(t' / t) = Real.sin (foldY h c k 3 - 2 * h) *
      (∏ j : Fin 3, Real.sin (foldY h c k j.castSucc)) / ∏ i, Real.sin (foldX h c k i + h))
    (hRpos : 0 < Real.sin (foldY h c k 3 - 2 * h) *
      (∏ j : Fin 3, Real.sin (foldY h c k j.castSucc)) / ∏ i, Real.sin (foldX h c k i + h)) :
    fZero h c P (h * k) = (Real.log |t' / t| : ℂ) := by
  have habs : |t' / t| = Real.sin (foldY h c k 3 - 2 * h) *
      (∏ j : Fin 3, Real.sin (foldY h c k j.castSucc)) / ∏ i, Real.sin (foldX h c k i + h) := by
    rw [← hratio] at hRpos ⊢
    rw [abs_of_neg (by linarith)]
  have hz : ((h : ℂ) * k) = ((h * k : ℝ) : ℂ) := by push_cast; ring
  rw [hz, fZero_eq_manuscript, Complex.ofReal_re, Complex.ofReal_im, hseg.1, hseg.2, habs,
    Real.log_div (mul_pos s3 (Finset.prod_pos fun j _ => sj j)).ne'
      (Finset.prod_ne_zero_iff.mpr fun i _ => (si i).ne'),
    Real.log_mul s3.ne' (Finset.prod_ne_zero_iff.mpr fun j _ => (sj j).ne'),
    Real.log_prod (fun j _ => (sj j).ne'), Real.log_prod (fun i _ => (si i).ne')]
  simp only [Complex.ofReal_zero, zero_mul, sub_zero, add_zero]
  have e3 : (foldY h c k 3 : ℂ) - 2 * h = ((foldY h c k 3 - 2 * h : ℝ) : ℂ) := by push_cast; ring
  have ei : ∀ i, (foldX h c k i : ℂ) + h = ((foldX h c k i + h : ℝ) : ℂ) := fun i => by
    push_cast; ring
  simp only [e3, ei, s3b2_clog_sin_ofReal s3, s3b2_clog_sin_ofReal (sj _),
    s3b2_clog_sin_ofReal (si _)]
  push_cast
  ring

/-- 「且在格点处有 $F_0(hk)=\log|t_{k+1}/t_k|$」。 -/
theorem fZero_lattice {a : ℕ} (ha : 1 ≤ a) {ε : ℝ} (hε : 0 < ε) {r : ℕ} (hr : Odd r)
    (hr3 : 3 ≤ r) (hcop : Nat.Coprime a r) (hhε : stepH a r < ε / 8) {c : Fin 6 → ℕ}
    (hc : Admissible r c) {P Q : ℕ} (hrun : IsMaxRun ε (stepH a r) r c P Q) {k : ℕ} (hPk : P ≤ k)
    (hkQ : k < Q) :
    fZero (stepH a r) c P (stepH a r * k) =
      (Real.log |racahTerm (stepH a r) c (k + 1) / racahTerm (stepH a r) c k| : ℂ) := by
  have hh := s3b2_stepH_pos ha hr3
  have hminP := hrun.2.1
  have hQmax := hrun.2.2.1
  obtain ⟨hS, hnear⟩ := hrun.2.2.2.1 k hPk hkQ.le
  -- 段内指标 k 不在 ε 邻域里：八个折叠角都在 (ε, π-ε) 中
  have hX : ∀ i, ε < foldX (stepH a r) c k i ∧ foldX (stepH a r) c k i < π - ε := by
    intro i
    by_contra hcon
    apply hnear
    left; refine ⟨i, ?_⟩
    by_cases h1 : foldX (stepH a r) c k i ≤ ε
    · exact Or.inl h1
    · right; push Not at h1; by_contra h2; push Not at h2; exact hcon ⟨h1, h2⟩
  have hY : ∀ j, ε < foldY (stepH a r) c k j ∧ foldY (stepH a r) c k j < π - ε := by
    intro j
    by_contra hcon
    apply hnear
    right; refine ⟨j, ?_⟩
    by_cases h1 : foldY (stepH a r) c k j ≤ ε
    · exact Or.inl h1
    · right; push Not at h1; by_contra h2; push Not at h2; exact hcon ⟨h1, h2⟩
  have hratio := racahTerm_succ_ratio ha hr hr3 hcop hc (hminP.trans hPk) (by omega)
  rw [ratio_eq_folded hc k hS (fun i => by linarith [(hX i).2]) (by linarith [(hY 3).1])] at hratio
  have hRpos := folded_ratio_pos (h := stepH a r) (c := c) (k := k)
    (fun i => by linarith [(hX i).1]) (fun i => by linarith [(hX i).2])
    (fun j => by linarith [(hY j.castSucc).1]) (by linarith [(hY 3).1])
  have s3 : 0 < Real.sin (foldY (stepH a r) c k 3 - 2 * stepH a r) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [(hY 3).1]) (by linarith [(hY 3).2])
  have sj : ∀ j : Fin 3, 0 < Real.sin (foldY (stepH a r) c k j.castSucc) := fun j =>
    Real.sin_pos_of_pos_of_lt_pi (by linarith [(hY j.castSucc).1]) (by linarith [(hY j.castSucc).2])
  have si : ∀ i, 0 < Real.sin (foldX (stepH a r) c k i + stepH a r) := fun i =>
    Real.sin_pos_of_pos_of_lt_pi (by linarith [(hX i).1]) (by linarith [(hX i).2])
  exact s3b2_fZero_lattice_of_ratio (seg_lattice hε hh hhε hrun hPk hkQ.le) s3 sj si hratio hRpos

/-! ### 第 219 至 225 行：$H$、Abel–Plana、$p(z)$ -/

/-- $H(z)=\frac1h\int_{z_0}^zF(w)\,dw-\frac12F(z)-\frac ih\int_0^\infty\frac{F(z+iv)-F(z-iv)}{e^{2\pi v/h}-1}dv$
（第 222 行），$\int_{z_0}^z$ 沿折线 $z_0\to\operatorname{Re}z\to z$。 -/
noncomputable def hFn (F : ℂ → ℂ) (h z₀ : ℝ) (z : ℂ) : ℂ :=
  (1 / h) * ((∫ t in z₀..z.re, F t) + Complex.I * ∫ s in (0 : ℝ)..z.im, F (z.re + s * Complex.I)) -
    F z / 2 - Complex.I / h * ∫ v in Ioi (0 : ℝ),
      (F (z + v * Complex.I) - F (z - v * Complex.I)) / (Real.exp (2 * π * v / h) - 1)

/-- 「由 $|F_0(z+iv)-F_0(z-iv)|\le2v\sup|F_0'|$」：竖线上导数不超过 $M$ 时成立。 -/
theorem norm_sub_conj_le {F : ℂ → ℂ} {M : ℝ} {z : ℂ}
    (hF : ∀ s : ℝ, ∃ d, HasDerivAt F d (z + s * Complex.I) ∧ ‖d‖ ≤ M) {v : ℝ} (hv : 0 ≤ v) :
    ‖F (z + v * Complex.I) - F (z - v * Complex.I)‖ ≤ 2 * v * M := by
  choose d hd hdM using hF
  have hg : ∀ s : ℝ, HasDerivAt (fun s : ℝ => F (z + s * Complex.I)) (d s * Complex.I) s := by
    intro s
    have hl : HasDerivAt (fun w : ℂ => z + w * Complex.I) Complex.I (s : ℂ) := by
      simpa using ((hasDerivAt_id (s : ℂ)).mul_const Complex.I).const_add z
    exact ((hd s).comp (s : ℂ) hl).comp_ofReal
  -- 中值不等式：沿竖直线 s ↦ F(z+is) 的导数模不超过 M
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (s := univ)
    (f := fun s : ℝ => F (z + s * Complex.I)) (fun s _ => (hg s).hasDerivWithinAt)
    (fun s _ => by rw [norm_mul, Complex.norm_I, mul_one]; exact hdM s) convex_univ
    (mem_univ (-v)) (mem_univ v)
  have e : z - v * Complex.I = z + ((-v : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e]
  refine key.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, show v - -v = 2 * v by ring, abs_of_nonneg (by linarith)]
  ring

/-- 末项被积函数的界：$\|(F(z+iv)-F(z-iv))/(e^{2\pi v/h}-1)\|\le(Mh/\pi)e^{-\pi v/h}$（$v>0$）。
由 `norm_sub_conj_le` 与 $e^x-1\ge xe^{x/2}$（即 $2\sinh(x/2)\ge x$）。 -/
theorem s3b2_tail_integrand_le {F : ℂ → ℂ} {M h : ℝ} (hh : 0 < h) {z : ℂ}
    (hF : ∀ s : ℝ, ∃ d, HasDerivAt F d (z + s * Complex.I) ∧ ‖d‖ ≤ M) {v : ℝ} (hv : 0 < v) :
    ‖(F (z + v * Complex.I) - F (z - v * Complex.I)) / (Real.exp (2 * π * v / h) - 1)‖ ≤
      M * h / π * Real.exp (-(π / h) * v) := by
  have hM : 0 ≤ M := by
    obtain ⟨d, -, hd⟩ := hF 0
    exact (norm_nonneg d).trans hd
  have hnum := norm_sub_conj_le hF hv.le
  set E := Real.exp (π * v / h) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hx : Real.exp (2 * π * v / h) = E ^ 2 := by
    rw [hE, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hEinv : Real.exp (-(π / h) * v) = E⁻¹ := by
    rw [hE, ← Real.exp_neg]; congr 1; ring
  have hsinh : π * v / h ≤ (E - E⁻¹) / 2 := by
    have h1 := (Real.self_le_sinh_iff (x := π * v / h)).mpr (by positivity)
    rwa [Real.sinh_eq, Real.exp_neg, ← hE] at h1
  have hgap : 2 * (π * v / h) * E ≤ E ^ 2 - 1 := by
    have : E * E⁻¹ = 1 := mul_inv_cancel₀ hE0.ne'
    nlinarith
  have hD : 0 < E ^ 2 - 1 := lt_of_lt_of_le (by positivity) hgap
  have hden : ‖((Real.exp (2 * π * v / h) : ℂ) - 1)‖ = E ^ 2 - 1 := by
    rw [hx, show ((E ^ 2 : ℝ) : ℂ) - 1 = ((E ^ 2 - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD]
  rw [norm_div, hden, div_le_iff₀ hD, hEinv]
  refine hnum.trans ?_
  have key : M * h / π * E⁻¹ * (2 * (π * v / h) * E) = 2 * v * M := by
    field_simp
  calc 2 * v * M = M * h / π * E⁻¹ * (2 * (π * v / h) * E) := key.symm
    _ ≤ M * h / π * E⁻¹ * (E ^ 2 - 1) := by gcongr

/-- 「及换元 $v=hu$，末尾积分绝对收敛……且一致为 $O(h)$」：末项不超过 $Mh/\pi^2$。
由 $|F(z+iv)-F(z-iv)|\le2vM$ 与 $e^x-1\ge xe^{x/2}$ 得 $\int_0^\infty u/(e^{2\pi u}-1)\,du\le1/(2\pi^2)$。
精确值 $\int_0^\infty u/(e^{2\pi u}-1)\,du=1/24$ 给出更紧的 $Mh/12$，证明需要 $\zeta(2)$，这里不用。 -/
theorem hFn_tail_le {F : ℂ → ℂ} {M h : ℝ} (hh : 0 < h) {z : ℂ}
    (hF : ∀ s : ℝ, ∃ d, HasDerivAt F d (z + s * Complex.I) ∧ ‖d‖ ≤ M) :
    ‖Complex.I / h * ∫ v in Ioi (0 : ℝ),
        (F (z + v * Complex.I) - F (z - v * Complex.I)) / (Real.exp (2 * π * v / h) - 1)‖ ≤
      M * h / π ^ 2 := by
  have hint : IntegrableOn (fun v : ℝ => M * h / π * Real.exp (-(π / h) * v)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (by positivity : 0 < π / h)).const_mul _
  have hbound := norm_integral_le_of_norm_le hint
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall
      fun v (hv : 0 < v) => s3b2_tail_integrand_le hh hF hv))
  rw [integral_const_mul, integral_exp_mul_Ioi (by
    have : 0 < π / h := by positivity
    linarith) 0] at hbound
  rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  calc 1 / h * _ ≤ 1 / h * (M * h / π * (-Real.exp (-(π / h) * 0) / -(π / h))) := by gcongr
    _ = M * h / π ^ 2 := by
        rw [mul_zero, Real.exp_zero]
        field_simp

/-- 自变量实部在 $[m,\pi-m]$ 中时 $\|1/\sin^2w\|\le1/\sin^2m$。 -/
theorem s3b2_norm_inv_sin_sq_le {m : ℝ} (hm : 0 < m) {w : ℂ} (hw : w.re ∈ Icc m (π - m)) :
    ‖1 / Complex.sin w ^ 2‖ ≤ 1 / Real.sin m ^ 2 := by
  obtain ⟨hs0, -⟩ := s3b2_sin_ge hm hw
  rw [norm_div, norm_one, norm_pow]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hs0.le (s3b2_norm_sin_ge hm hw) 2)

theorem s3b2_sin_ne_zero_of_re {m : ℝ} (hm : 0 < m) {w : ℂ} (hw : w.re ∈ Icc m (π - m)) :
    Complex.sin w ≠ 0 := by
  intro h0
  have := s3b2_norm_sin_ge hm hw
  rw [h0, norm_zero] at this
  linarith [(s3b2_sin_ge hm hw).1]

theorem s3b2_hasDerivAt_cot_sub {a z : ℂ} {h : ℝ} {P : ℕ}
    (hne : Complex.sin (a - (z - h * P)) ≠ 0) :
    HasDerivAt (fun z => -(Complex.cos (a - (z - h * P)) / Complex.sin (a - (z - h * P))))
      (-(1 / Complex.sin (a - (z - h * P)) ^ 2)) z := by
  have hA : HasDerivAt (fun z : ℂ => a - (z - h * P)) (-1) z := by
    simpa using ((hasDerivAt_id z).sub_const ((h : ℂ) * P)).const_sub a
  have := ((hA.ccos).div (hA.csin) hne).neg
  convert this using 1
  have h1 := Complex.sin_sq_add_cos_sq (a - (z - h * P))
  field_simp
  linear_combination h1

theorem s3b2_hasDerivAt_cot_add {a z : ℂ} {h : ℝ} {P : ℕ}
    (hne : Complex.sin (a + (z - h * P)) ≠ 0) :
    HasDerivAt (fun z => -(Complex.cos (a + (z - h * P)) / Complex.sin (a + (z - h * P))))
      (1 / Complex.sin (a + (z - h * P)) ^ 2) z := by
  have hA : HasDerivAt (fun z : ℂ => a + (z - h * P)) 1 z := by
    simpa using ((hasDerivAt_id z).sub_const ((h : ℂ) * P)).const_add a
  have := ((hA.ccos).div (hA.csin) hne).neg
  convert this using 1
  have h1 := Complex.sin_sq_add_cos_sq (a + (z - h * P))
  field_simp
  linear_combination -h1

/-- $F_0''$：八个 $\pm1/\sin^2$ 之和。 -/
noncomputable def s3b2_d2Zero (h : ℝ) (c : Fin 6 → ℕ) (P : ℕ) (z : ℂ) : ℂ :=
  -(1 / Complex.sin (foldY h c P 3 - 2 * h - (z - h * P)) ^ 2) +
    ∑ j : Fin 3, -(1 / Complex.sin (foldY h c P j.castSucc - (z - h * P)) ^ 2) +
    ∑ i, 1 / Complex.sin (foldX h c P i + h + (z - h * P)) ^ 2

theorem s3b2_d2Zero_eq_args (h : ℝ) (c : Fin 6 → ℕ) (P : ℕ) :
    s3b2_d2Zero h c P = fun z =>
      -(1 / Complex.sin (((foldY h c P 3 - 2 * h : ℝ) : ℂ) - (z - h * P)) ^ 2) +
      ∑ j : Fin 3, -(1 / Complex.sin (((foldY h c P j.castSucc : ℝ) : ℂ) - (z - h * P)) ^ 2) +
      ∑ i, 1 / Complex.sin (((foldX h c P i + h : ℝ) : ℂ) + (z - h * P)) ^ 2 := by
  funext z; unfold s3b2_d2Zero; push_cast; rfl

/-- 八个自变量的实部在 $[m,\pi-m]$ 中时，$F_0'$ 在 $z$ 处可导，导数为 `s3b2_d2Zero`。 -/
theorem s3b2_hasDerivAt_dZero {m h : ℝ} (hm : 0 < m) {c : Fin 6 → ℕ} {P : ℕ} {z : ℂ}
    (hA : s3b2_ArgsIn m h c P z.re) : HasDerivAt (s3b2_dZero h c P) (s3b2_d2Zero h c P z) z := by
  obtain ⟨h3, hj, hi⟩ := s3b2_args_re hA
  rw [s3b2_dZero_eq_args, s3b2_d2Zero_eq_args]
  exact ((s3b2_hasDerivAt_cot_sub (s3b2_sin_ne_zero_of_re hm h3)).add
    (HasDerivAt.fun_sum fun j _ => s3b2_hasDerivAt_cot_sub (s3b2_sin_ne_zero_of_re hm (hj j)))).add
    (HasDerivAt.fun_sum fun i _ => s3b2_hasDerivAt_cot_add (s3b2_sin_ne_zero_of_re hm (hi i)))

/-- 八个自变量的实部在 $[m,\pi-m]$ 中时 $\|F_0''\|\le8/\sin^2m$。 -/
theorem s3b2_norm_d2Zero_le {m h : ℝ} (hm : 0 < m) {c : Fin 6 → ℕ} {P : ℕ} {z : ℂ}
    (hA : s3b2_ArgsIn m h c P z.re) : ‖s3b2_d2Zero h c P z‖ ≤ 8 * (1 / Real.sin m ^ 2) := by
  obtain ⟨h3, hj, hi⟩ := s3b2_args_re hA
  rw [s3b2_d2Zero_eq_args]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four]
  have b3 := s3b2_norm_inv_sin_sq_le hm h3
  have b0 := s3b2_norm_inv_sin_sq_le hm (hj 0)
  have b1 := s3b2_norm_inv_sin_sq_le hm (hj 1)
  have b2 := s3b2_norm_inv_sin_sq_le hm (hj 2)
  have c0 := s3b2_norm_inv_sin_sq_le hm (hi 0)
  have c1 := s3b2_norm_inv_sin_sq_le hm (hi 1)
  have c2 := s3b2_norm_inv_sin_sq_le hm (hi 2)
  have c3 := s3b2_norm_inv_sin_sq_le hm (hi 3)
  refine (s3b2_norm8_le _ _ _ _ _ _ _ _).trans ?_
  simp only [norm_neg]
  linarith

/-- `segI` 两侧各放宽 $\varepsilon/4$ 的开区间。 -/
noncomputable def s3b2_band (ε h : ℝ) (P Q : ℕ) : Set ℝ :=
  Ioo (h * (P - 1 / 2) - ε / 4) (h * (Q + 1 / 2) + ε / 4)

theorem s3b2_exists_near_segI {ε h : ℝ} {P Q : ℕ} (hε : 0 < ε) (hPQ : P ≤ Q) (hh : 0 < h)
    {x : ℝ} (hx : x ∈ s3b2_band ε h P Q) : ∃ x' ∈ segI h P Q, |x - x'| < ε / 4 := by
  obtain ⟨hx1, hx2⟩ := hx
  have hPQ' : (P : ℝ) ≤ Q := by exact_mod_cast hPQ
  have hlohi : h * (P - 1 / 2) ≤ h * (Q + 1 / 2) := by nlinarith
  by_cases hlo : x < h * (P - 1 / 2)
  · refine ⟨h * (P - 1 / 2), ⟨le_rfl, hlohi⟩, ?_⟩
    rw [abs_lt]; constructor <;> linarith
  by_cases hhi : h * (Q + 1 / 2) < x
  · refine ⟨h * (Q + 1 / 2), ⟨hlohi, le_rfl⟩, ?_⟩
    rw [abs_lt]; constructor <;> linarith
  push Not at hlo hhi
  refine ⟨x, ⟨hlo, hhi⟩, ?_⟩
  simp; linarith

/-- 放宽的竖带上八个自变量的实部都在 $[\varepsilon/4,\pi-\varepsilon/4]$ 中（由 `sin_arg_re_mem`）。 -/
theorem s3b2_argsIn_band {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hhε : h < ε / 8) {r : ℕ}
    {c : Fin 6 → ℕ} {P Q : ℕ} (hrun : IsMaxRun ε h r c P Q) {x : ℝ}
    (hx : x ∈ s3b2_band ε h P Q) : s3b2_ArgsIn (ε / 4) h c P x := by
  obtain ⟨x', hx', hd⟩ := s3b2_exists_near_segI hε hrun.1 hh hx
  obtain ⟨h3, hj, hi⟩ := sin_arg_re_mem hε hh hhε hrun hx'
  rw [abs_lt] at hd
  have eY : ∀ j, segY h c P x j = segY h c P x' j - (x - x') := by
    intro j; unfold segY; ring
  have eX : ∀ i, segX h c P x i = segX h c P x' i + (x - x') := by
    intro i; unfold segX; ring
  refine ⟨?_, fun j => ?_, fun i => ?_⟩
  · rw [eY]; obtain ⟨a, b⟩ := h3; constructor <;> linarith
  · rw [eY]; obtain ⟨a, b⟩ := hj j; constructor <;> linarith
  · rw [eX]; obtain ⟨a, b⟩ := hi i; constructor <;> linarith

theorem s3b2_segI_subset_band {ε h : ℝ} (hε : 0 < ε) {P Q : ℕ} :
    segI h P Q ⊆ s3b2_band ε h P Q :=
  fun _ hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- $G$ 在竖直线上连续时，$v\mapsto(G(z+iv)-G(z-iv))/(e^{2\pi v/h}-1)$ 在 $(0,\infty)$ 上可测。 -/
theorem s3b2_tail_aesm {G : ℂ → ℂ} {h : ℝ} (hh : 0 < h) {z : ℂ}
    (hG : ∀ t : ℝ, ContinuousAt G (z + t * Complex.I)) :
    AEStronglyMeasurable (fun v : ℝ => (G (z + v * Complex.I) - G (z - v * Complex.I)) /
      (Real.exp (2 * π * v / h) - 1)) (volume.restrict (Ioi 0)) := by
  have hc1 : Continuous fun v : ℝ => G (z + v * Complex.I) :=
    continuous_iff_continuousAt.mpr fun t =>
      ContinuousAt.comp (g := G) (hG t)
        (by fun_prop : ContinuousAt (fun v : ℝ => z + (v : ℂ) * Complex.I) t)
  have hc2 : Continuous fun v : ℝ => G (z - v * Complex.I) := by
    have : (fun v : ℝ => G (z - v * Complex.I)) =
        fun v : ℝ => G (z + ((-v : ℝ) : ℂ) * Complex.I) := by
      funext v; congr 1; push_cast; ring
    rw [this]; exact hc1.comp continuous_neg
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  refine ((hc1.sub hc2).continuousOn).div (by fun_prop) fun v (hv : 0 < v) => ?_
  rw [sub_ne_zero, ← Complex.ofReal_one, Ne, Complex.ofReal_inj]
  exact (Real.one_lt_exp_iff.mpr (by positivity)).ne'

/-- 「末尾积分……全纯」：末项作为 $z$ 的函数在竖带内部全纯。 -/
theorem hFn_tail_differentiableAt {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hhε : h < ε / 8) {r : ℕ}
    {c : Fin 6 → ℕ} {P Q : ℕ} (hrun : IsMaxRun ε h r c P Q) {z : ℂ} (hz : z.re ∈ segI h P Q) :
    DifferentiableAt ℂ (fun z => ∫ v in Ioi (0 : ℝ),
      (fZero h c P (z + v * Complex.I) - fZero h c P (z - v * Complex.I)) /
        (Real.exp (2 * π * v / h) - 1)) z := by
  have hm : 0 < ε / 4 := by linarith
  set S : Set ℂ := {w | w.re ∈ s3b2_band ε h P Q} with hS
  have hSopen : IsOpen S := isOpen_Ioo.preimage Complex.continuous_re
  have hzS : z ∈ S := s3b2_segI_subset_band hε hz
  have hA : ∀ w ∈ S, ∀ t : ℝ, s3b2_ArgsIn (ε / 4) h c P (w + t * Complex.I).re ∧
      s3b2_ArgsIn (ε / 4) h c P (w - t * Complex.I).re := by
    intro w hw t
    have := s3b2_argsIn_band hε hh hhε hrun hw
    simpa using this
  have hA0 : ∀ w ∈ S, ∀ t : ℝ, s3b2_ArgsIn (ε / 4) h c P (w + t * Complex.I).re :=
    fun w hw t => (hA w hw t).1
  set M1 := 8 * (1 / Real.sin (ε / 4))
  set M2 := 8 * (1 / Real.sin (ε / 4) ^ 2)
  have hF1 : ∀ w ∈ S, ∀ t : ℝ,
      ∃ d, HasDerivAt (fZero h c P) d (w + t * Complex.I) ∧ ‖d‖ ≤ M1 :=
    fun w hw t => ⟨_, s3b2_hasDerivAt_fZero hm (hA0 w hw t), s3b2_norm_dZero_le hm (hA0 w hw t)⟩
  have hF2 : ∀ w ∈ S, ∀ t : ℝ,
      ∃ d, HasDerivAt (s3b2_dZero h c P) d (w + t * Complex.I) ∧ ‖d‖ ≤ M2 :=
    fun w hw t => ⟨_, s3b2_hasDerivAt_dZero hm (hA0 w hw t), s3b2_norm_d2Zero_le hm (hA0 w hw t)⟩
  have hint : ∀ K : ℝ, Integrable (fun v : ℝ => K * h / π * Real.exp (-(π / h) * v))
      (volume.restrict (Ioi 0)) := fun K =>
    (exp_neg_integrableOn_Ioi 0 (by positivity : 0 < π / h)).const_mul _
  -- 积分号下求导：被积函数对 z 的导数由 F₀″ 有界控制，与 F₀ 本身同一种指数界
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun w v => (fZero h c P (w + v * Complex.I) - fZero h c P (w - v * Complex.I)) /
      (Real.exp (2 * π * v / h) - 1))
    (F' := fun w v =>
      (s3b2_dZero h c P (w + v * Complex.I) - s3b2_dZero h c P (w - v * Complex.I)) /
        (Real.exp (2 * π * v / h) - 1))
    (bound := fun v => M2 * h / π * Real.exp (-(π / h) * v))
    (hSopen.mem_nhds hzS)
    (Filter.eventually_of_mem (hSopen.mem_nhds hzS) fun w hw =>
      s3b2_tail_aesm hh fun t => (s3b2_hasDerivAt_fZero hm (hA0 w hw t)).continuousAt)
    ((hint M1).mono'
      (s3b2_tail_aesm hh fun t => (s3b2_hasDerivAt_fZero hm (hA0 z hzS t)).continuousAt)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall
        fun v (hv : 0 < v) => s3b2_tail_integrand_le hh (hF1 z hzS) hv)))
    (s3b2_tail_aesm hh fun t => (s3b2_hasDerivAt_dZero hm (hA0 z hzS t)).continuousAt)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall
        fun v (hv : 0 < v) w hw => s3b2_tail_integrand_le hh (hF2 w hw) hv))
    (hint M2)
    (Filter.Eventually.of_forall fun v w hw => by
      have e1 := (s3b2_hasDerivAt_fZero hm (hA0 w hw v)).comp_add_const w (v * Complex.I)
      have e2 := (s3b2_hasDerivAt_fZero hm (by simpa using (hA w hw v).2)).comp_sub_const w
        (v * Complex.I)
      exact (e1.sub e2).div_const _)
  exact key.2.differentiableAt

theorem s3b2_cosh_le_exp_abs (y : ℝ) : Real.cosh y ≤ Real.exp |y| := by
  rw [Real.cosh_eq]
  have h1 : Real.exp y ≤ Real.exp |y| := Real.exp_le_exp.mpr (le_abs_self y)
  have h2 : Real.exp (-y) ≤ Real.exp |y| := Real.exp_le_exp.mpr (neg_le_abs y)
  linarith

/-- 自变量实部在 $[m,\pi-m]$ 中时 $|\log\|\sin w\||\le|\operatorname{Im}w|+|\log\sin m|$：
$\sin m\le\|\sin w\|\le\cosh(\operatorname{Im}w)\le e^{|\operatorname{Im}w|}$。 -/
theorem s3b2_abs_log_norm_sin_le {m : ℝ} (hm : 0 < m) {w : ℂ} (hw : w.re ∈ Icc m (π - m)) :
    |Real.log ‖Complex.sin w‖| ≤ |w.im| + |Real.log (Real.sin m)| := by
  have hs0 := (s3b2_sin_ge hm hw).1
  have hge := s3b2_norm_sin_ge hm hw
  have hpos : 0 < ‖Complex.sin w‖ := lt_of_lt_of_le hs0 hge
  have hle : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
    have h2 : ‖Complex.sin w‖ ^ 2 ≤ Real.cosh w.im ^ 2 := by
      rw [s3b2_norm_sin_sq, Real.cosh_sq]
      nlinarith [Real.sin_sq_le_one w.re]
    exact (le_of_pow_le_pow_left₀ two_ne_zero (Real.cosh_pos _).le h2).trans
      (s3b2_cosh_le_exp_abs _)
  have hlo : Real.log (Real.sin m) ≤ Real.log ‖Complex.sin w‖ := Real.log_le_log hs0 hge
  have hhi : Real.log ‖Complex.sin w‖ ≤ |w.im| := (Real.log_le_iff_le_exp hpos).mpr hle
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log (Real.sin m)), abs_nonneg w.im]
  · linarith [abs_nonneg (Real.log (Real.sin m))]

/-- 自变量实部在 $[m,\pi-m]$ 中时 $\|\log\sin w\|\le|\operatorname{Im}w|+|\log\sin m|+\pi$。 -/
theorem s3b2_norm_log_sin_le {m : ℝ} (hm : 0 < m) {w : ℂ} (hw : w.re ∈ Icc m (π - m)) :
    ‖Complex.log (Complex.sin w)‖ ≤ |w.im| + |Real.log (Real.sin m)| + π := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.log_re, Complex.log_im]
  linarith [s3b2_abs_log_norm_sin_le hm hw, Complex.abs_arg_le_pi (Complex.sin w)]

/-- Abel–Plana 的增长条件（原稿没有核对，见 `docs/证明分析/推断登记.md`）：
$|F_0(hw)|\le C(1+|\operatorname{Im}w|)$。 -/
theorem fZero_apGrowth {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hhε : h < ε / 8) {r : ℕ}
    {c : Fin 6 → ℕ} {P Q : ℕ} (hrun : IsMaxRun ε h r c P Q) :
    ApGrowth (fun w => fZero h c P (h * w)) P Q := by
  set K := |Real.log (Real.sin (ε / 2))| + π with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨8 * (h + K), fun w hw => ?_⟩
  have hm : 0 < ε / 2 := by linarith
  have hre : (↑h * w).re = h * w.re := by simp
  have hx : (↑h * w).re ∈ segI h P Q := by
    rw [hre]; obtain ⟨h1, h2⟩ := hw
    exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨h3, hj, hi⟩ := s3b2_args_re (sin_arg_re_mem hε hh hhε hrun hx)
  have key : ∀ w' : ℂ, w'.re ∈ Icc (ε / 2) (π - ε / 2) → |w'.im| = h * |w.im| →
      ‖Complex.log (Complex.sin w')‖ ≤ h * |w.im| + K := by
    intro w' hw' hi'
    have := s3b2_norm_log_sin_le hm hw'
    rw [hi'] at this; linarith
  have e : ∀ a : ℝ, |(((a : ℝ) : ℂ) - ((↑h * w) - h * P)).im| = h * |w.im| := fun a => by
    simp [abs_mul, abs_of_pos hh]
  have e' : ∀ a : ℝ, |(((a : ℝ) : ℂ) + ((↑h * w) - h * P)).im| = h * |w.im| := fun a => by
    simp [abs_mul, abs_of_pos hh]
  show ‖fZero h c P (↑h * w)‖ ≤ _
  rw [s3b2_fZero_eq_args]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four]
  refine (s3b2_norm8_sub_le _ _ _ _ _ _ _ _).trans ?_
  have hw0 := abs_nonneg w.im
  nlinarith [key _ h3 (e _), key _ (hj 0) (e _), key _ (hj 1) (e _), key _ (hj 2) (e _),
    key _ (hi 0) (e' _), key _ (hi 1) (e' _), key _ (hi 2) (e' _), key _ (hi 3) (e' _)]

/-- 换元 $w=z/h$、$v=hy$：实轴上 $H$ 就是 `apPrim` 套在 $w\mapsto F(hw)$ 上。 -/
theorem hFn_eq_apPrim {F : ℂ → ℂ} {h : ℝ} (hh : 0 < h) (z₀ x : ℝ) :
    hFn F h z₀ x = apPrim (fun w => F (h * w)) (z₀ / h) (x / h) := by
  have hne : h ≠ 0 := hh.ne'
  have hneC : (h : ℂ) ≠ 0 := by exact_mod_cast hne
  unfold hFn apPrim
  simp only [Complex.ofReal_re, Complex.ofReal_im, intervalIntegral.integral_same, mul_zero,
    add_zero]
  -- 首项：换元 t ↦ h t
  have h1 : (∫ t in z₀ / h..x / h, F (↑h * ↑t)) = (1 / h : ℂ) * ∫ t in z₀..x, F ↑t := by
    have := intervalIntegral.integral_comp_mul_left (f := fun t : ℝ => F ↑t) (a := z₀ / h)
      (b := x / h) hne
    simp only [Complex.ofReal_mul, mul_div_cancel₀ _ hne] at this
    rw [this, Complex.real_smul]
    push_cast; ring
  have h2 : F (↑h * ↑(x / h)) = F ↑x := by
    congr 1; push_cast; field_simp
  -- 末项：换元 v = h y，核 1/(e^{2πy}-1) 变成 1/(e^{2πv/h}-1)
  have h3 : (∫ y in Ioi (0 : ℝ), (F (↑h * (↑(x / h) + ↑y * Complex.I)) -
        F (↑h * (↑(x / h) - ↑y * Complex.I))) * ↑(apKernel y)) =
      (1 / h : ℂ) * ∫ v in Ioi (0 : ℝ),
        (F (↑x + ↑v * Complex.I) - F (↑x - ↑v * Complex.I)) /
          (↑(Real.exp (2 * π * v / h)) - 1) := by
    have := integral_comp_mul_left_Ioi (fun v : ℝ =>
      (F (↑x + ↑v * Complex.I) - F (↑x - ↑v * Complex.I)) /
        (↑(Real.exp (2 * π * v / h)) - 1)) 0 hh
    rw [mul_zero] at this
    rw [show ∀ w : ℂ, (1 / (h : ℂ)) * w = h⁻¹ • w from fun w => by
      rw [Complex.real_smul]; push_cast; ring, ← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [apKernel]
    have e1 : (↑h : ℂ) * (↑(x / h) + ↑y * Complex.I) = ↑x + ↑(h * y) * Complex.I := by
      push_cast; field_simp
    have e2 : (↑h : ℂ) * (↑(x / h) - ↑y * Complex.I) = ↑x - ↑(h * y) * Complex.I := by
      push_cast; field_simp
    have e3 : 2 * π * (h * y) / h = 2 * Real.pi * y := by field_simp
    rw [e1, e2, e3]
    push_cast
    ring
  rw [h1, h2, h3]
  ring

/-- 「对 $w\mapsto F_0(hw)$ 应用有限区间 Abel–Plana 公式并平移端点，得 $H(hk)-H(hP)=\sum_{j=P}^{k-1}F_0(hj)$」。
由 `hFn_eq_apPrim` 与 `apPrim_sum`（`AbelPlana.lean`，已证）。 -/
theorem hFn_lattice_sum {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hhε : h < ε / 8) {r : ℕ}
    {c : Fin 6 → ℕ} {P Q : ℕ} (hrun : IsMaxRun ε h r c P Q) {k : ℕ} (hPk : P ≤ k) (hkQ : k ≤ Q) :
    hFn (fZero h c P) h (h * P) (h * k : ℝ) - hFn (fZero h c P) h (h * P) (h * P : ℝ) =
      ∑ j ∈ Finset.Ico P k, fZero h c P (h * j : ℝ) := by
  have hne : h ≠ 0 := hh.ne'
  have hk : ((P : ℝ) + ((k - P : ℕ) : ℝ)) = k := by
    rw [Nat.cast_sub hPk]; ring
  have hQ : ((k : ℕ) : ℝ) ≤ Q := by exact_mod_cast hkQ
  have hholo : ApHolo (fun w => fZero h c P (h * w)) P (P + ((k - P : ℕ) : ℝ)) := by
    rw [hk]; exact s5p_holo_mono (fZero_apHolo hε hh hhε hrun) le_rfl hQ
  have hgrow : ApGrowth (fun w => fZero h c P (h * w)) P (P + ((k - P : ℕ) : ℝ)) := by
    rw [hk]; exact s5p_growth_mono (fZero_apGrowth hε hh hhε hrun) le_rfl hQ
  have hsum := apPrim_sum (w₀ := P) (k - P) hholo hgrow IntervalIntegrable.refl
  rw [hk] at hsum
  rw [hFn_eq_apPrim hh, hFn_eq_apPrim hh, mul_div_cancel_left₀ _ hne, mul_div_cancel_left₀ _ hne,
    hsum, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring_nf

/-- $p(z)=|t_P|\exp(H(z)-H(hP))$（第 225 行）。 -/
noncomputable def pFn (h : ℝ) (c : Fin 6 → ℕ) (P : ℕ) (z : ℂ) : ℂ :=
  |racahTerm h c P| * Complex.exp (hFn (fZero h c P) h (h * P) z - hFn (fZero h c P) h (h * P) (h * P : ℝ))

/-- 「即有精确恒等式 $p(hk)=|t_k|$」。 -/
theorem pFn_lattice {a : ℕ} (ha : 1 ≤ a) {ε : ℝ} (hε : 0 < ε) {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r)
    (hcop : Nat.Coprime a r) (hhε : stepH a r < ε / 8) {c : Fin 6 → ℕ} (hc : Admissible r c)
    {P Q : ℕ} (hrun : IsMaxRun ε (stepH a r) r c P Q) {k : ℕ} (hPk : P ≤ k) (hkQ : k ≤ Q) :
    pFn (stepH a r) c P (stepH a r * k : ℝ) = ((|racahTerm (stepH a r) c k| : ℝ) : ℂ) := by
  sorry

/-- 「原连续段之和的模等于 $\left|\sum_{k=P}^Q(-1)^kp(hk)\right|$」。 -/
theorem run_sum_abs_eq {a : ℕ} (ha : 1 ≤ a) {ε : ℝ} (hε : 0 < ε) {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r)
    (hcop : Nat.Coprime a r) (hhε : stepH a r < ε / 8) {c : Fin 6 → ℕ} (hc : Admissible r c)
    {P Q : ℕ} (hrun : IsMaxRun ε (stepH a r) r c P Q) :
    |∑ k ∈ Finset.Icc P Q, racahTerm (stepH a r) c k| =
      ‖∑ k ∈ Finset.Icc P Q, (-1 : ℂ) ^ k * pFn (stepH a r) c P (stepH a r * k : ℝ)‖ := by
  sorry

/-- 原稿第 225 行末：「$F_0$ 在实轴上有界」。界只依赖 $\varepsilon$：八个对数的自变量都在
$[\varepsilon/2,\pi-\varepsilon/2]$ 中（`sin_arg_re_mem`），正弦取值在 $[\sin(\varepsilon/2),1]$ 内，实轴上 $F_0$ 取实值（`fZero_im_real`）。 -/
theorem fZero_real_bounded {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (h : ℝ) (r : ℕ) (c : Fin 6 → ℕ) (P Q : ℕ), 0 < h → h < ε / 8 →
      IsMaxRun ε h r c P Q → ∀ x ∈ segI h P Q, ‖fZero h c P (x : ℂ)‖ ≤ C := by
  refine ⟨8 * |Real.log (Real.sin (ε / 2))|, fun h r c P Q hh hhε hrun x hx => ?_⟩
  have him : (fZero h c P x).im = 0 := fZero_im_real hε hh hhε hrun hx
  have hA : s3b2_ArgsIn (ε / 2) h c P (x : ℂ).re := by
    rw [Complex.ofReal_re]; exact sin_arg_re_mem hε hh hhε hrun hx
  obtain ⟨h3, hj, hi⟩ := s3b2_args_re hA
  have hm : 0 < ε / 2 := by linarith
  -- 实轴上每个 log sin 的实部是 log ‖sin‖，正弦值落在 [sin(ε/2), 1]
  have key : ∀ w : ℂ, w.re ∈ Icc (ε / 2) (π - ε / 2) → |w.im| = 0 →
      ‖(Complex.log (Complex.sin w)).re‖ ≤ |Real.log (Real.sin (ε / 2))| := by
    intro w hw him
    rw [Complex.log_re, Real.norm_eq_abs]
    have := s3b2_abs_log_norm_sin_le hm hw
    linarith
  rw [← (Complex.abs_re_eq_norm).mpr him, ← Real.norm_eq_abs, s3b2_fZero_eq_args]
  simp only [Complex.add_re, Complex.sub_re, Fin.sum_univ_three, Fin.sum_univ_four]
  refine (s3b2_norm8_sub_le _ _ _ _ _ _ _ _).trans ?_
  have e : ∀ a : ℝ, |(((a : ℝ) : ℂ) - ((x : ℂ) - h * P)).im| = 0 := fun a => by simp
  have e' : ∀ a : ℝ, |(((a : ℝ) : ℂ) + ((x : ℂ) - h * P)).im| = 0 := fun a => by simp
  linarith [key _ h3 (e _), key _ (hj 0) (e _), key _ (hj 1) (e _), key _ (hj 2) (e _),
    key _ (hi 0) (e' _), key _ (hi 1) (e' _), key _ (hi 2) (e' _), key _ (hi 3) (e' _)]

/-- 「由于 $F_0$ 在实轴上有界且各角远离奇点、交叉角和不变，式 (3.2) 的估计对整个实区间 $I$ 上的 $p(x)$ 均成立」。
原稿没写中间步骤（见 `docs/证明分析/推断登记.md`）。证明经过 `fZero_real_bounded` 与 `hFn_tail_le`。 -/
theorem pFn_real_estimate (a : ℕ) (ha : 1 ≤ a) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ r : ℕ, Odd r → 3 ≤ r → Nat.Coprime a r → stepH a r < ε / 8 →
      ∀ c : Fin 6 → ℕ, Admissible r c → ∀ P Q : ℕ, IsMaxRun ε (stepH a r) r c P Q →
        ∀ x ∈ segI (stepH a r) P Q,
          |stepH a r * Real.log ‖pFn (stepH a r) c P x‖ -
              octaPhi (segX (stepH a r) c P x) (segY (stepH a r) c P x)| ≤
            C * stepH a r * Real.log r := by
  sorry

/-! ### 第 227 至 243 行：径向正则化与 $-\operatorname{Im}F_0$ -/

/-- 「$\arg\sin(t+iv)=\frac\pi2-t+\arg(1-e^{-2v+2it})$」（$0<t<\pi$，$v\ge0$）。 -/
theorem arg_sin_eq {t v : ℝ} (ht0 : 0 < t) (htπ : t < π) (hv : 0 ≤ v) :
    Complex.arg (Complex.sin (t + v * Complex.I)) =
      π / 2 - t + Complex.arg (1 - Complex.exp (-2 * v + 2 * t * Complex.I)) := by
  sorry

/-- 「$\frac{d}{dv}\Lambda_{e^{-2v}}(t)=\arg(1-e^{-2v+2it})$」（$v>0$）。 -/
theorem hasDerivAt_lobachevskyRho_exp {t v : ℝ} (ht0 : 0 < t) (htπ : t < π) (hv : 0 < v) :
    HasDerivAt (fun v => lobachevskyRho (Real.exp (-2 * v)) t)
      (Complex.arg (1 - Complex.exp (-2 * v + 2 * t * Complex.I))) v := by
  sorry

/-- 「（$v=0$ 处取右极限）」：在 $v=0$ 处取右导数。 -/
theorem hasDerivWithinAt_lobachevskyRho_exp_zero {t : ℝ} (ht0 : 0 < t) (htπ : t < π) :
    HasDerivWithinAt (fun v => lobachevskyRho (Real.exp (-2 * v)) t)
      (Complex.arg (1 - Complex.exp (2 * t * Complex.I))) (Ici 0) 0 := by
  sorry

/-- 「$F_0$ 分子各角虚部为负、分母各角虚部为正，故 $-\operatorname{Im}F_0(x+iv)$ 等于八个正虚部正弦的辐角之和」
（$v\ge0$）。 -/
theorem neg_im_fZero_eq_sum_arg {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hhε : h < ε / 8) {r : ℕ}
    {c : Fin 6 → ℕ} {P Q : ℕ} (hrun : IsMaxRun ε h r c P Q) {x : ℝ} (hx : x ∈ segI h P Q) {v : ℝ}
    (hv : 0 ≤ v) :
    -(fZero h c P (x + v * Complex.I)).im =
      Complex.arg (Complex.sin ((segY h c P x 3 - 2 * h : ℝ) + v * Complex.I)) +
        ∑ j : Fin 3, Complex.arg (Complex.sin ((segY h c P x j.castSucc : ℝ) + v * Complex.I)) +
        ∑ i, Complex.arg (Complex.sin ((segX h c P x i + h : ℝ) + v * Complex.I)) := by
  sorry

/-- 「恢复移位角仅引入 $O(h)$ 误差。代入总角 $S=3\pi$，得
$-\operatorname{Im}F_0(x+iv)=\pi+\sum_\theta\frac{d}{dv}\Lambda_{e^{-2v}}(\theta)+O(h)$」（式 (3.3) 之前），
$0\le v\le3$，常数只依赖 $\varepsilon$。 -/
theorem neg_im_fZero_approx {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (h : ℝ) (r : ℕ) (c : Fin 6 → ℕ) (P Q : ℕ), 0 < h → h < ε / 8 →
      IsMaxRun ε h r c P Q → ∀ x ∈ segI h P Q, ∀ v : ℝ, 0 ≤ v → v ≤ 3 →
        |-(fZero h c P (x + v * Complex.I)).im -
            (π + ∑ i, Complex.arg (1 - Complex.exp (-2 * v + 2 * segX h c P x i * Complex.I)) +
              ∑ j, Complex.arg (1 - Complex.exp (-2 * v + 2 * segY h c P x j * Complex.I)))| ≤
          C * h := by
  sorry

/-! ### 第 245 至 255 行：式 (3.3) -/

/-- 「下半平面由共轭对称性给出」：$H(\bar z)=\overline{H(z)}$。 -/
theorem hFn_conj {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hhε : h < ε / 8) {r : ℕ}
    {c : Fin 6 → ℕ} {P Q : ℕ} (hrun : IsMaxRun ε h r c P Q) {z : ℂ} (hz : z.re ∈ segI h P Q) :
    hFn (fZero h c P) h (h * P) ((starRingEnd ℂ) z) =
      (starRingEnd ℂ) (hFn (fZero h c P) h (h * P) z) := by
  sorry

/-- 原稿第 245 行：「沿竖直线对 $H$ 的首项积分，余下两项在 $|v|\le3$ 上对 $h\log|p|$ 的贡献均为 $O(h)$」。
首项 $\frac1h\int F$ 沿竖直段 $x\to x+iv$ 的贡献是 $\frac ih\int_0^vF(x+is)\,ds$，乘 $h$ 取实部得 $-\int_0^v\operatorname{Im}F_0(x+is)\,ds$；
$-\frac12F$ 与末项的贡献是 $O(h)$（`hFn_tail_le`）。$h\log|p(x+iv)|-h\log|p(x)|=h\operatorname{Re}(H(x+iv)-H(x))$ 在 $|t_P|>0$ 时成立（见 `pFn`）。 -/
theorem hFn_re_vertical_increment {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (h : ℝ) (r : ℕ) (c : Fin 6 → ℕ) (P Q : ℕ), 0 < h → h < ε / 8 →
      IsMaxRun ε h r c P Q → ∀ x ∈ segI h P Q, ∀ v : ℝ, |v| ≤ 3 →
        |h * (hFn (fZero h c P) h (h * P) (x + v * Complex.I)).re -
            h * (hFn (fZero h c P) h (h * P) (x : ℂ)).re -
            ∫ s in (0 : ℝ)..v, -(fZero h c P (x + s * Complex.I)).im| ≤ C * h := by
  sorry

/-- 式 (3.3)：「于是在矩形 $I\times[-3,3]$ 上一致成立
$h\log|p(x+iv)|-\pi|v|=E_\rho(x)+O_a(h\log r)$，$\rho=e^{-2|v|}$」。
依赖：`hFn_re_vertical_increment`、`neg_im_fZero_approx`、`hFn_conj`。 -/
theorem eq_3_3 (a : ℕ) (ha : 1 ≤ a) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ r : ℕ, Odd r → 3 ≤ r → Nat.Coprime a r → stepH a r < ε / 8 →
      ∀ c : Fin 6 → ℕ, Admissible r c → ∀ P Q : ℕ, IsMaxRun ε (stepH a r) r c P Q →
        ∀ x ∈ segI (stepH a r) P Q, ∀ v : ℝ, |v| ≤ 3 →
          |stepH a r * Real.log ‖pFn (stepH a r) c P (x + v * Complex.I)‖ - π * |v| -
              eRho (Real.exp (-2 * |v|)) (segX (stepH a r) c P x) (segY (stepH a r) c P x)| ≤
            C * stepH a r * Real.log r := by
  sorry

/-! ### 第 257 行：矩形围道 -/

/-- 「沿矩形 $I\times[-3,3]$ 的边界正向积分 $(\pi/h)p(z)/\sin(\pi z/h)$……积分除以 $2\pi i$ 恰好恢复交替和」。
由 `rectBoundary_alternating_sum`（`RectContour.lean`）。 -/
theorem run_contour_identity {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hhε : h < ε / 8) {r : ℕ}
    {c : Fin 6 → ℕ} {P Q : ℕ} (hrun : IsMaxRun ε h r c P Q) :
    rectBoundary (fun z => (π / h) * pFn h c P z / Complex.sin (π * z / h))
        (h * (P - 1 / 2) - 3 * Complex.I) (h * (Q + 1 / 2) + 3 * Complex.I) =
      2 * π * Complex.I * ∑ k ∈ Finset.Icc P Q, (-1 : ℂ) ^ k * pFn h c P (h * k : ℝ) := by
  sorry

/-- 「两条竖边位于半整数格线上，核分母满足 $|\sin(\pi z/h)|^{-1}=1/\cosh(\pi v/h)\le2e^{-\pi|v|/h}$」。 -/
theorem kernel_vertical_edge {h : ℝ} (hh : 0 < h) (m : ℤ) (v : ℝ) :
    ‖Complex.sin (π * ((h * (m + 1 / 2) : ℝ) + v * Complex.I) / h)‖⁻¹ = 1 / Real.cosh (π * v / h) ∧
      1 / Real.cosh (π * v / h) ≤ 2 * Real.exp (-(π * |v|) / h) := by
  sorry

/-- 「两条水平边 $v=\pm3$ 上则不超过 $1/\sinh(3\pi/h)=O(e^{-3\pi/h})$」。
前提 $h\le\pi$：第二个不等式等价于 $\sinh b\ge e^b/4$（$b=3\pi/h$），而这当且仅当 $b\ge\frac12\ln2$，
即 $h\le6\pi/\ln2\approx27.19$；$h\le\pi$ 时它成立。下游满足：段的 `IsMaxRun` 要求段内每个指标都是 `RunIdx`，
故所有角都落在 $(\varepsilon,\pi-\varepsilon)$ 中，得 $\varepsilon<\pi/2$，再由 $h<\varepsilon/8$ 得 $h<\pi/16$。 -/
theorem kernel_horizontal_edge {h : ℝ} (hh : 0 < h) (hh_pi : h ≤ π) (x : ℝ) (s : ℝ)
    (hs : s = 3 ∨ s = -3) :
    ‖Complex.sin (π * (x + s * Complex.I) / h)‖⁻¹ ≤ 1 / Real.sinh (3 * π / h) ∧
      1 / Real.sinh (3 * π / h) ≤ 4 * Real.exp (-(3 * π) / h) := by
  sorry

/-- 「积分轮廓总长不超过 $12+2rh=12+4\pi a$」：段长 $h(Q-P+1)\le rh$。 -/
theorem contour_length_le {a r : ℕ} (hr : 1 ≤ r) {P Q : ℕ} (hPQ : P ≤ Q) (hlen : Q - P + 1 ≤ r) :
    2 * (stepH a r * (Q + 1 / 2) - stepH a r * (P - 1 / 2)) + 12 ≤ 12 + 2 * r * stepH a r ∧
      12 + 2 * r * stepH a r = 12 + 4 * π * a := by
  sorry

/-- 「这些衰减因子正好抵消 (3.3) 中的 $\pi|v|$，使指数主部仅余 $E_\rho$……连同核中的 $1/h$ 一并归入多项式前因子」：
竖边（端点处 $\rho\in[e^{-6},1]$）与水平边（$\rho=e^{-6}$）上 $E_\rho\le c$ 时，段的交错和不超过 $C r^b e^{c/h}$。 -/
theorem run_sum_le (a : ℕ) (ha : 1 ≤ a) {ε : ℝ} (hε : 0 < ε) :
    ∃ C b : ℝ, ∀ cc : ℝ, ∀ r : ℕ, Odd r → 3 ≤ r → Nat.Coprime a r → stepH a r < ε / 8 →
      ∀ c : Fin 6 → ℕ, Admissible r c → ∀ P Q : ℕ, IsMaxRun ε (stepH a r) r c P Q →
        (∀ x ∈ ({stepH a r * (P - 1 / 2), stepH a r * (Q + 1 / 2)} : Set ℝ),
          ∀ ρ ∈ Icc (Real.exp (-6)) 1,
            eRho ρ (segX (stepH a r) c P x) (segY (stepH a r) c P x) ≤ cc) →
        (∀ x ∈ segI (stepH a r) P Q,
          eRho (Real.exp (-6)) (segX (stepH a r) c P x) (segY (stepH a r) c P x) ≤ cc) →
        |∑ k ∈ Finset.Icc P Q, racahTerm (stepH a r) c k| ≤ C * (r : ℝ) ^ b * Real.exp (cc / stepH a r) := by
  sorry

/-! ### 第 259 至 262 行：归结为三类实函数上界 -/

/-- 「至此，命题 3.1 归结为如下三类实函数上界：1. $S\ne3\pi$ 时的 $\Phi=E_1$；2. $S=3\pi$、$\rho=e^{-6}$ 时
水平边上的 $E_\rho$；3. $S=3\pi$、$0\le\rho\le1$ 且至少一角距 $0$ 或 $\pi$ 不超过 $2\varepsilon$ 时竖边（及
$\rho=1$ 时孤立实轴项）上的 $E_\rho$」。$\varepsilon$ 先固定；三类上界都不超过 $c$ 时，
$|\{6j\}|\le C_ar^{b_a}e^{c/h}$。 -/
theorem sixjAbs_le_of_three_bounds (a : ℕ) (ha : 1 ≤ a) {ε : ℝ} (hε : 0 < ε) {cc : ℝ} (hcc : 0 ≤ cc)
    (h1 : ∀ x y : Fin 4 → ℝ, Reduced x y → ∀ N : ℕ, totalAngle x y = N * π → N ≠ 3 →
      octaPhi x y ≤ cc)
    (h2 : ∀ x y : Fin 4 → ℝ, Reduced x y → totalAngle x y = 3 * π →
      eRho (Real.exp (-6)) x y ≤ cc)
    (h3 : ∀ x y : Fin 4 → ℝ, Reduced x y → totalAngle x y = 3 * π → NearEdge (2 * ε) x y →
      ∀ ρ ∈ Icc (0 : ℝ) 1, eRho ρ x y ≤ cc) :
    ∃ Ca ba : ℝ, ∀ r : ℕ, Odd r → 3 ≤ r → Nat.Coprime a r → ∀ c : Fin 6 → ℕ, Admissible r c →
      sixjAbs a r c ≤ Ca * (r : ℝ) ^ ba * Real.exp (cc / stepH a r) := by
  sorry

/-! ### 锚点与见证

具体数据：$a=2$，$r=401$，$h=4\pi/401$，$\varepsilon=3/10$，$c=(272,114,210,298,154,300)$。
由此 $T=(298,363,356,331)$，$Q=(389,540,419)$，$k_-=363$，$k_+=389$；在 $[k_-,k_+]$ 内 `RunIdx` 恰在 $373$ 至 $379$ 成立，
$[373,379]$ 是唯一的极大连续段。角度以 $\pi/401$ 为单位精确给出；数值锚点由 mpmath 实算，端点取到小数点后六位。 -/

/-- 见证：该着色满足 `Admissible`。 -/
theorem admissible_witness : Admissible 401 ![272, 114, 210, 298, 154, 300] := by
  sorry

/-- 见证：$[373,379]$ 是极大连续段，`IsMaxRun` 可满足。 -/
theorem isMaxRun_witness :
    IsMaxRun (3 / 10) (stepH 2 401) 401 ![272, 114, 210, 298, 154, 300] 373 379 := by
  sorry

/-- 锚点（假向）：$[373,378]$ 不是极大段，因 $379$ 仍是 `RunIdx`。 -/
theorem not_isMaxRun_witness :
    ¬ IsMaxRun (3 / 10) (stepH 2 401) 401 ![272, 114, 210, 298, 154, 300] 373 378 := by
  sorry

/-- 锚点：$k=373$ 时 `RunIdx` 成立。 -/
theorem runIdx_anchor_true : RunIdx (3 / 10) (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373 := by
  sorry

/-- 锚点（假向）：$k=372$ 时 `RunIdx` 不成立，因 $x_1=36\pi/401<\varepsilon$。 -/
theorem runIdx_anchor_false : ¬ RunIdx (3 / 10) (stepH 2 401) ![272, 114, 210, 298, 154, 300] 372 := by
  sorry

/-- 锚点：$k=373$ 的折叠角 $x_i$，依次为 $300\pi/401,\ 40\pi/401,\ 68\pi/401,\ 168\pi/401$。 -/
theorem foldX_anchor :
    foldX (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373 0 = 300 * π / 401 ∧
    foldX (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373 1 = 40 * π / 401 ∧
    foldX (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373 2 = 68 * π / 401 ∧
    foldX (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373 3 = 168 * π / 401 := by
  sorry

/-- 锚点：$k=373$ 的折叠角 $y_j$，依次为 $64\pi/401,\ 267\pi/401,\ 184\pi/401,\ 112\pi/401$。 -/
theorem foldY_anchor :
    foldY (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373 0 = 64 * π / 401 ∧
    foldY (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373 1 = 267 * π / 401 ∧
    foldY (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373 2 = 184 * π / 401 ∧
    foldY (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373 3 = 112 * π / 401 := by
  sorry

/-- 锚点：左端点 $x=h(P-\frac12)$ 处 $\mathrm{segX}$ 为 $(298,38,66,166)\cdot\pi/401$。 -/
theorem segX_anchor :
    segX (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373 (stepH 2 401 * (((373 : ℕ) : ℝ) - 1 / 2)) 0
        = 298 * π / 401 ∧
    segX (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373 (stepH 2 401 * (((373 : ℕ) : ℝ) - 1 / 2)) 1
        = 38 * π / 401 ∧
    segX (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373 (stepH 2 401 * (((373 : ℕ) : ℝ) - 1 / 2)) 2
        = 66 * π / 401 ∧
    segX (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373 (stepH 2 401 * (((373 : ℕ) : ℝ) - 1 / 2)) 3
        = 166 * π / 401 := by
  sorry

/-- 锚点：左端点 $x=h(P-\frac12)$ 处 $\mathrm{segY}$ 为 $(66,269,186,114)\cdot\pi/401$。 -/
theorem segY_anchor :
    segY (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373 (stepH 2 401 * (((373 : ℕ) : ℝ) - 1 / 2)) 0
        = 66 * π / 401 ∧
    segY (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373 (stepH 2 401 * (((373 : ℕ) : ℝ) - 1 / 2)) 1
        = 269 * π / 401 ∧
    segY (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373 (stepH 2 401 * (((373 : ℕ) : ℝ) - 1 / 2)) 2
        = 186 * π / 401 ∧
    segY (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373 (stepH 2 401 * (((373 : ℕ) : ℝ) - 1 / 2)) 3
        = 114 * π / 401 := by
  sorry

/-- 锚点（真向）：左端点处 $x_1=38\pi/401<\varepsilon$，故 `NearEdge` 成立。 -/
theorem nearEdge_anchor_left :
    NearEdge (3 / 10) (segX (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373
        (stepH 2 401 * (((373 : ℕ) : ℝ) - 1 / 2)))
      (segY (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373
        (stepH 2 401 * (((373 : ℕ) : ℝ) - 1 / 2))) := by
  sorry

/-- 锚点（假向）：$k=373$ 的八个折叠角都离 $0,\pi$ 超过 $\varepsilon$，故 `NearEdge` 不成立。 -/
theorem nearEdge_anchor_interior :
    ¬ NearEdge (3 / 10) (foldX (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373)
      (foldY (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373) := by
  sorry

/-- 锚点：$373h\in I=[372.5h,\,379.5h]$，$380h\notin I$（见 `segI`）。 -/
theorem segI_anchor :
    stepH 2 401 * ((373 : ℕ) : ℝ) ∈ segI (stepH 2 401) 373 379 ∧
      stepH 2 401 * ((380 : ℕ) : ℝ) ∉ segI (stepH 2 401) 373 379 := by
  sorry

/-- 锚点：$F_0(373h)$ 为实数，且 $\in[0.907563,\,0.907565]$（即 $\log|t_{374}/t_{373}|$，见 `fZero_lattice`）。 -/
theorem fZero_anchor :
    0.907563 ≤ (fZero (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373
        ((stepH 2 401 * ((373 : ℕ) : ℝ) : ℝ) : ℂ)).re ∧
      (fZero (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373
        ((stepH 2 401 * ((373 : ℕ) : ℝ) : ℝ) : ℂ)).re ≤ 0.907565 := by
  sorry

/-- 锚点：$H(373h)$ 的实部在 $[-0.469093,\,-0.469092]$ 内。 -/
theorem hFn_anchor :
    -0.469093 ≤ (hFn (fZero (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373) (stepH 2 401)
        (stepH 2 401 * ((373 : ℕ) : ℝ)) ((stepH 2 401 * ((373 : ℕ) : ℝ) : ℝ) : ℂ)).re ∧
      (hFn (fZero (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373) (stepH 2 401)
        (stepH 2 401 * ((373 : ℕ) : ℝ)) ((stepH 2 401 * ((373 : ℕ) : ℝ) : ℝ) : ℂ)).re ≤ -0.469092 := by
  sorry

/-- 锚点：$p(373h)=|t_{373}|$，且 $\in[3.328654\cdot10^{18},\,3.328655\cdot10^{18}]$。 -/
theorem pFn_anchor :
    3.328654e18 ≤ ‖pFn (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373
        ((stepH 2 401 * ((373 : ℕ) : ℝ) : ℝ) : ℂ)‖ ∧
      ‖pFn (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373
        ((stepH 2 401 * ((373 : ℕ) : ℝ) : ℝ) : ℂ)‖ ≤ 3.328655e18 := by
  sorry

/-- 见证：真实段左端点 $x=h(P-\frac12)$ 处的八个角满足 $h_3$ 的前提：Reduced、$S=3\pi$、`NearEdge (2 * ε)`。 -/
theorem sixjAbs_premise_realRun_witness :
    Reduced (segX (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373
        (stepH 2 401 * (((373 : ℕ) : ℝ) - 1 / 2)))
      (segY (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373
        (stepH 2 401 * (((373 : ℕ) : ℝ) - 1 / 2))) ∧
    totalAngle (segX (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373
        (stepH 2 401 * (((373 : ℕ) : ℝ) - 1 / 2)))
      (segY (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373
        (stepH 2 401 * (((373 : ℕ) : ℝ) - 1 / 2))) = 3 * π ∧
    NearEdge (2 * (3 / 10))
      (segX (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373
        (stepH 2 401 * (((373 : ℕ) : ℝ) - 1 / 2)))
      (segY (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373
        (stepH 2 401 * (((373 : ℕ) : ℝ) - 1 / 2))) := by
  sorry

/-- 见证：`sixjAbs_le_of_three_bounds` 的三个前提可同时满足（取某个 $cc\ge0$）。
前提对所有约化组态陈述，与具体数据无关。 -/
theorem sixjAbs_premises_witness (ε : ℝ) (hε : 0 < ε) :
    ∃ cc : ℝ, 0 ≤ cc ∧
      (∀ x y : Fin 4 → ℝ, Reduced x y → ∀ N : ℕ, totalAngle x y = N * π → N ≠ 3 →
        octaPhi x y ≤ cc) ∧
      (∀ x y : Fin 4 → ℝ, Reduced x y → totalAngle x y = 3 * π → eRho (Real.exp (-6)) x y ≤ cc) ∧
      (∀ x y : Fin 4 → ℝ, Reduced x y → totalAngle x y = 3 * π → NearEdge (2 * ε) x y →
        ∀ ρ ∈ Icc (0 : ℝ) 1, eRho ρ x y ≤ cc) := by
  sorry

end LinearVolumeBound
