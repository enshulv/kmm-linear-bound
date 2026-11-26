module

public import LinearVolumeBound.RacahSum
public import LinearVolumeBound.Proposition41
public import LinearVolumeBound.AbelPlana
public import LinearVolumeBound.RectContour
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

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
          ∏ j : Fin 3, Real.sin (stepH a r * qHalf c j - stepH a r * k) /
        ∏ i, Real.sin (stepH a r * k - stepH a r * tHalf c i + stepH a r) := by
  sorry

/-- 「将首因子写作 $-\sin(-hk-2h)$。八个未折叠角与对应代表之差总计为 $-3\pi$，恰好在正弦商中产生一个负号将其
抵消」：$S=3\pi$、移位后的折叠角在 $(0,\pi)$ 中时，比值等于折叠角的正弦商。 -/
theorem ratio_eq_folded {h : ℝ} {r : ℕ} {c : Fin 6 → ℕ} (hc : Admissible r c) (k : ℕ)
    (hS : totalAngle (foldX h c k) (foldY h c k) = 3 * π)
    (hx : ∀ i, foldX h c k i + h < π) (hy : 2 * h < foldY h c k 3) :
    Real.sin (h * k + 2 * h) * ∏ j : Fin 3, Real.sin (h * qHalf c j - h * k) /
        ∏ i, Real.sin (h * k - h * tHalf c i + h) =
      Real.sin (foldY h c k 3 - 2 * h) * ∏ j : Fin 3, Real.sin (foldY h c k j.castSucc) /
        ∏ i, Real.sin (foldX h c k i + h) := by
  sorry

/-- 「而移位后的折叠角均在 $(0,\pi)$ 中，故右端为正」。 -/
theorem folded_ratio_pos {h : ℝ} {c : Fin 6 → ℕ} {k : ℕ}
    (hx0 : ∀ i, 0 < foldX h c k i + h) (hx : ∀ i, foldX h c k i + h < π)
    (hy0 : ∀ j : Fin 3, 0 < foldY h c k j.castSucc) (hy : 2 * h < foldY h c k 3) :
    0 < Real.sin (foldY h c k 3 - 2 * h) * ∏ j : Fin 3, Real.sin (foldY h c k j.castSucc) /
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
  sorry

/-- 「因各正弦实部均落于 $[\varepsilon/2,\pi-\varepsilon/2]$」：原稿说的是八个正弦的自变量的实部
（见 `docs/证明分析/推断登记.md`）。 -/
theorem sin_arg_re_mem {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hhε : h < ε / 8) {r : ℕ}
    {c : Fin 6 → ℕ} {P Q : ℕ} (hrun : IsMaxRun ε h r c P Q) {x : ℝ} (hx : x ∈ segI h P Q) :
    (segY h c P x 3 - 2 * h ∈ Icc (ε / 2) (π - ε / 2)) ∧
      (∀ j : Fin 3, segY h c P x j.castSucc ∈ Icc (ε / 2) (π - ε / 2)) ∧
      (∀ i, segX h c P x i + h ∈ Icc (ε / 2) (π - ε / 2)) := by
  sorry

/-- 「$F_0$ 可从实轴上的实对数唯一解析延拓至该竖带的开邻域」：$w\mapsto F_0(hw)$ 在包含闭竖带
$\{P\le\operatorname{Re}w\le Q\}$ 的开竖带上全纯（`AbelPlana.lean` 的前提形式）。 -/
theorem fZero_apHolo {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hhε : h < ε / 8) {r : ℕ}
    {c : Fin 6 → ℕ} {P Q : ℕ} (hrun : IsMaxRun ε h r c P Q) :
    ApHolo (fun w => fZero h c P (h * w)) P Q := by
  sorry

/-- 实轴上 $F_0$ 取实值（主值对数在正实数上就是实对数）。 -/
theorem fZero_im_real {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hhε : h < ε / 8) {r : ℕ}
    {c : Fin 6 → ℕ} {P Q : ℕ} (hrun : IsMaxRun ε h r c P Q) {x : ℝ} (hx : x ∈ segI h P Q) :
    (fZero h c P x).im = 0 := by
  sorry

/-- 「由 $|\cot(t+iv)|^2=(\cos^2t+\sinh^2v)/(\sin^2t+\sinh^2v)$」。 -/
theorem norm_cot_sq (t v : ℝ) (hne : Real.sin t ^ 2 + Real.sinh v ^ 2 ≠ 0) :
    ‖Complex.cot (t + v * Complex.I)‖ ^ 2 =
      (Real.cos t ^ 2 + Real.sinh v ^ 2) / (Real.sin t ^ 2 + Real.sinh v ^ 2) := by
  sorry

/-- 「知 $F_0'$ 在竖带内一致有界」：常数只依赖 $\varepsilon$。 -/
theorem fZero_deriv_bounded {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (h : ℝ) (r : ℕ) (c : Fin 6 → ℕ) (P Q : ℕ), 0 < h → h < ε / 8 →
      IsMaxRun ε h r c P Q → ∀ z : ℂ, z.re ∈ segI h P Q →
        ∃ d : ℂ, HasDerivAt (fZero h c P) d z ∧ ‖d‖ ≤ M := by
  sorry

/-- 「且在格点处有 $F_0(hk)=\log|t_{k+1}/t_k|$」。 -/
theorem fZero_lattice {a : ℕ} (ha : 1 ≤ a) {ε : ℝ} (hε : 0 < ε) {r : ℕ} (hr : Odd r)
    (hr3 : 3 ≤ r) (hcop : Nat.Coprime a r) (hhε : stepH a r < ε / 8) {c : Fin 6 → ℕ}
    (hc : Admissible r c) {P Q : ℕ} (hrun : IsMaxRun ε (stepH a r) r c P Q) {k : ℕ} (hPk : P ≤ k)
    (hkQ : k < Q) :
    fZero (stepH a r) c P (stepH a r * k) =
      (Real.log |racahTerm (stepH a r) c (k + 1) / racahTerm (stepH a r) c k| : ℂ) := by
  sorry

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
  sorry

/-- 「及换元 $v=hu$，末尾积分绝对收敛……且一致为 $O(h)$」：末项不超过 $Mh/\pi^2$。
由 $|F(z+iv)-F(z-iv)|\le2vM$ 与 $e^x-1\ge xe^{x/2}$ 得 $\int_0^\infty u/(e^{2\pi u}-1)\,du\le1/(2\pi^2)$。
精确值 $\int_0^\infty u/(e^{2\pi u}-1)\,du=1/24$ 给出更紧的 $Mh/12$，证明需要 $\zeta(2)$，这里不用。 -/
theorem hFn_tail_le {F : ℂ → ℂ} {M h : ℝ} (hh : 0 < h) {z : ℂ}
    (hF : ∀ s : ℝ, ∃ d, HasDerivAt F d (z + s * Complex.I) ∧ ‖d‖ ≤ M) :
    ‖Complex.I / h * ∫ v in Ioi (0 : ℝ),
        (F (z + v * Complex.I) - F (z - v * Complex.I)) / (Real.exp (2 * π * v / h) - 1)‖ ≤
      M * h / π ^ 2 := by
  sorry

/-- 「末尾积分……全纯」：末项作为 $z$ 的函数在竖带内部全纯。 -/
theorem hFn_tail_differentiableAt {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hhε : h < ε / 8) {r : ℕ}
    {c : Fin 6 → ℕ} {P Q : ℕ} (hrun : IsMaxRun ε h r c P Q) {z : ℂ} (hz : z.re ∈ segI h P Q) :
    DifferentiableAt ℂ (fun z => ∫ v in Ioi (0 : ℝ),
      (fZero h c P (z + v * Complex.I) - fZero h c P (z - v * Complex.I)) /
        (Real.exp (2 * π * v / h) - 1)) z := by
  sorry

/-- Abel–Plana 的增长条件（原稿没有核对，见 `docs/证明分析/推断登记.md`）：
$|F_0(hw)|\le C(1+|\operatorname{Im}w|)$。 -/
theorem fZero_apGrowth {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hhε : h < ε / 8) {r : ℕ}
    {c : Fin 6 → ℕ} {P Q : ℕ} (hrun : IsMaxRun ε h r c P Q) :
    ApGrowth (fun w => fZero h c P (h * w)) P Q := by
  sorry

/-- 换元 $w=z/h$、$v=hy$：实轴上 $H$ 就是 `apPrim` 套在 $w\mapsto F(hw)$ 上。 -/
theorem hFn_eq_apPrim {F : ℂ → ℂ} {h : ℝ} (hh : 0 < h) (z₀ x : ℝ) :
    hFn F h z₀ x = apPrim (fun w => F (h * w)) (z₀ / h) (x / h) := by
  sorry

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
  sorry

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

/-- 竖带 $\{L<\operatorname{Re}z<R\}$ 上全纯的 $F$，折线原函数
$G(w)=\int_{z_0}^{\operatorname{Re}w}F+i\int_0^{\operatorname{Im}w}F(\operatorname{Re}w+is)\,ds$（$z_0$ 为带内实数）
在带内每点的复导数是 $F$。 -/
theorem s3e_hasDerivAt_polyline {F : ℂ → ℂ} {L R z₀ : ℝ}
    (hF : DifferentiableOn ℂ F {z : ℂ | z.re ∈ Ioo L R}) (hz₀ : z₀ ∈ Ioo L R) {z : ℂ}
    (hz : z.re ∈ Ioo L R) :
    HasDerivAt (fun w : ℂ => (∫ t in z₀..w.re, F t) +
      Complex.I * ∫ s in (0 : ℝ)..w.im, F (w.re + s * Complex.I)) (F z) z := by
  set S : Set ℂ := {z : ℂ | z.re ∈ Ioo L R} with hS
  have hSo : IsOpen S := s5p_isOpen_strip L R
  have hFc : ContinuousOn F S := hF.continuousOn
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hSo z hz
  have hcons : Complex.IsConservativeOn F (Metric.ball z δ) := (hF.mono hball).isConservativeOn
  have hd := hcons.hasDerivAt_wedgeIntegral (hFc.mono hball) (Metric.mem_ball_self hδ)
  set G : ℂ → ℂ := fun w : ℂ => (∫ t in z₀..w.re, F t) +
      Complex.I * ∫ s in (0 : ℝ)..w.im, F (w.re + s * Complex.I) with hG
  have hhor : ∀ a b : ℝ, a ∈ Ioo L R → b ∈ Ioo L R →
      IntervalIntegrable (fun t : ℝ => F t) volume a b := by
    intro a b ha hb
    refine ContinuousOn.intervalIntegrable ?_
    refine hFc.comp Complex.continuous_ofReal.continuousOn fun t ht => ?_
    simp only [hS, mem_ofPred_eq, Complex.ofReal_re]
    rcases le_total a b with hab | hab
    · rw [uIcc_of_le hab] at ht; exact ⟨by linarith [ha.1, ht.1], by linarith [hb.2, ht.2]⟩
    · rw [uIcc_of_ge hab] at ht; exact ⟨by linarith [hb.1, ht.1], by linarith [ha.2, ht.2]⟩
  have hver : ∀ x : ℝ, x ∈ Ioo L R → ∀ a b : ℝ,
      IntervalIntegrable (fun s : ℝ => F (x + s * Complex.I)) volume a b := by
    intro x hx a b
    refine ContinuousOn.intervalIntegrable ?_
    refine hFc.comp (by fun_prop : Continuous fun s : ℝ => (x : ℂ) + s * Complex.I).continuousOn
      fun s _ => ?_
    simpa [hS] using hx
  -- 起点到 $w$ 的折线与「起点到 $z$ 的折线再接 $z$ 到 $w$ 的折线」相差一个矩形的边界积分，
  -- 矩形的对角是 $\operatorname{Re}z$ 与 $\operatorname{Re}w+i\operatorname{Im}z$，由 Cauchy–Goursat 为零
  have hstep : ∀ w ∈ Metric.ball z δ, G w = G z + Complex.wedgeIntegral z w F := by
    intro w hw
    have hwS : w.re ∈ Ioo L R := hball hw
    have hrect : DifferentiableOn ℂ F (uIcc z.re w.re ×ℂ uIcc 0 z.im) := by
      refine hF.mono fun u hu => ?_
      rw [Complex.mem_reProdIm] at hu
      simp only [hS, mem_ofPred_eq]
      rcases le_total z.re w.re with hab | hab
      · rw [uIcc_of_le hab] at hu
        exact ⟨by linarith [hz.1, hu.1.1], by linarith [hwS.2, hu.1.2]⟩
      · rw [uIcc_of_ge hab] at hu
        exact ⟨by linarith [hwS.1, hu.1.1], by linarith [hz.2, hu.1.2]⟩
    have hCG := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F (z.re : ℂ)
      ((w.re : ℂ) + z.im * Complex.I) (by simpa using hrect)
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add, Complex.ofReal_zero, zero_mul, smul_eq_mul] at hCG
    have e1 := intervalIntegral.integral_add_adjacent_intervals (hhor z₀ z.re hz₀ hz)
      (hhor z.re w.re hz hwS)
    have e2 := intervalIntegral.integral_add_adjacent_intervals (hver w.re hwS 0 z.im)
      (hver w.re hwS z.im w.im)
    simp only [hG, Complex.wedgeIntegral, smul_eq_mul]
    rw [← e1, ← e2]
    linear_combination hCG
  have hev : G =ᶠ[nhds z] fun w => G z + Complex.wedgeIntegral z w F :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds z hδ) hstep
  exact (hd.const_add (G z)).congr_of_eventuallyEq hev

/-- $0<\operatorname{Re}g(z)<\pi$ 时 $\sin g(z)$ 落在右半平面，$\log\sin g$ 在 $z$ 处全纯。 -/
theorem s3e_differentiableAt_log_sin {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z)
    (h0 : 0 < (g z).re) (hπ : (g z).re < π) :
    DifferentiableAt ℂ (fun w => Complex.log (Complex.sin (g w))) z := by
  have hre : (Complex.sin (g z)).re = Real.sin (g z).re * Real.cosh (g z).im := by
    conv_lhs => rw [← Complex.re_add_im (g z)]
    rw [Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh]
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hpos : 0 < (Complex.sin (g z)).re := by
    rw [hre]
    exact mul_pos (Real.sin_pos_of_pos_of_lt_pi h0 hπ) (Real.cosh_pos _)
  exact (Complex.differentiableAt_sin.comp z hg).clog (Complex.mem_slitPlane_iff.2 (Or.inl hpos))

theorem s3e_mem_Ioo_of_near {ε a d : ℝ} (ha : a ∈ Icc (ε / 2) (π - ε / 2)) (hd : |d| < ε / 2) :
    a + d ∈ Ioo 0 π := by
  rw [abs_lt] at hd
  exact ⟨by linarith [ha.1], by linarith [ha.2]⟩

/-- 闭竖带 `segI` 向两侧各放宽 $\varepsilon/2$ 后，$F_0$ 的八个正弦自变量的实部仍在 $(0,\pi)$ 中
（由 `sin_arg_re_mem`）。 -/
theorem s3e_fZero_args_mem {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hhε : h < ε / 8) {r : ℕ}
    {c : Fin 6 → ℕ} {P Q : ℕ} (hrun : IsMaxRun ε h r c P Q) {x : ℝ}
    (hx : x ∈ Ioo (h * (P - 1 / 2) - ε / 2) (h * (Q + 1 / 2) + ε / 2)) :
    (segY h c P x 3 - 2 * h ∈ Ioo 0 π) ∧ (∀ j : Fin 3, segY h c P x j.castSucc ∈ Ioo 0 π) ∧
      (∀ i, segX h c P x i + h ∈ Ioo 0 π) := by
  have hPQ : (P : ℝ) ≤ Q := by exact_mod_cast hrun.1
  have hLR : h * (P - 1 / 2) ≤ h * (Q + 1 / 2) := by nlinarith
  obtain ⟨x', hx', hd⟩ : ∃ x' ∈ segI h P Q, |x - x'| < ε / 2 := by
    rcases lt_or_ge x (h * (P - 1 / 2)) with h1 | h1
    · refine ⟨h * (P - 1 / 2), ⟨le_rfl, hLR⟩, ?_⟩
      rw [abs_lt]; constructor <;> linarith [hx.1]
    rcases le_or_gt x (h * (Q + 1 / 2)) with h2 | h2
    · exact ⟨x, ⟨h1, h2⟩, by simp; linarith⟩
    · refine ⟨h * (Q + 1 / 2), ⟨hLR, le_rfl⟩, ?_⟩
      rw [abs_lt]; constructor <;> linarith [hx.2]
  have hd' : |-(x - x')| < ε / 2 := by rwa [abs_neg]
  obtain ⟨m3, mj, mi⟩ := sin_arg_re_mem hε hh hhε hrun hx'
  refine ⟨?_, fun j => ?_, fun i => ?_⟩
  · have := s3e_mem_Ioo_of_near m3 hd'
    convert this using 1; simp only [segY]; ring
  · have := s3e_mem_Ioo_of_near (mj j) hd'
    convert this using 1; simp only [segY]; ring
  · have := s3e_mem_Ioo_of_near (mi i) hd
    convert this using 1; simp only [segX]; ring

/-- $F_0$ 在开竖带 $\{h(P-\frac12)-\frac\varepsilon2<\operatorname{Re}z<h(Q+\frac12)+\frac\varepsilon2\}$ 上全纯。 -/
theorem s3e_fZero_differentiableOn {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hhε : h < ε / 8) {r : ℕ}
    {c : Fin 6 → ℕ} {P Q : ℕ} (hrun : IsMaxRun ε h r c P Q) :
    DifferentiableOn ℂ (fZero h c P)
      {z : ℂ | z.re ∈ Ioo (h * (P - 1 / 2) - ε / 2) (h * (Q + 1 / 2) + ε / 2)} := by
  intro z hz
  obtain ⟨m3, mj, mi⟩ := s3e_fZero_args_mem hε hh hhε hrun hz
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold fZero
  refine DifferentiableAt.sub (DifferentiableAt.add ?_ ?_) ?_
  · refine s3e_differentiableAt_log_sin (by fun_prop) ?_ ?_ <;>
      · simp only [segY] at m3
        simp
        linarith [m3.1, m3.2]
  · refine DifferentiableAt.fun_sum fun j _ => ?_
    refine s3e_differentiableAt_log_sin (by fun_prop) ?_ ?_ <;>
      · have m := mj j
        simp only [segY] at m
        simp
        linarith [m.1, m.2]
  · refine DifferentiableAt.fun_sum fun i _ => ?_
    refine s3e_differentiableAt_log_sin (by fun_prop) ?_ ?_ <;>
      · have m := mi i
        simp only [segX] at m
        simp
        linarith [m.1, m.2]

/-- $p$ 在闭竖带 $\{\operatorname{Re}z\in I\}$ 的每一点全纯：折线原函数用 `s3e_hasDerivAt_polyline`，
末项用 `hFn_tail_differentiableAt`。 -/
theorem s3e_pFn_differentiableAt {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hhε : h < ε / 8) {r : ℕ}
    {c : Fin 6 → ℕ} {P Q : ℕ} (hrun : IsMaxRun ε h r c P Q) {z : ℂ} (hz : z.re ∈ segI h P Q) :
    DifferentiableAt ℂ (pFn h c P) z := by
  have hPQ : (P : ℝ) ≤ Q := by exact_mod_cast hrun.1
  have hF := s3e_fZero_differentiableOn hε hh hhε hrun
  have hz' : z.re ∈ Ioo (h * (P - 1 / 2) - ε / 2) (h * (Q + 1 / 2) + ε / 2) :=
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hz₀ : h * P ∈ Ioo (h * (P - 1 / 2) - ε / 2) (h * (Q + 1 / 2) + ε / 2) :=
    ⟨by nlinarith, by nlinarith⟩
  have hG := s3e_hasDerivAt_polyline hF hz₀ hz'
  have hFz : DifferentiableAt ℂ (fZero h c P) z :=
    hF.differentiableAt ((s5p_isOpen_strip _ _).mem_nhds hz')
  have htail := hFn_tail_differentiableAt hε hh hhε hrun hz
  have hH : DifferentiableAt ℂ (hFn (fZero h c P) h (h * P)) z := by
    unfold hFn
    exact ((hG.differentiableAt.const_mul _).sub (hFz.div_const 2)).sub (htail.const_mul _)
  unfold pFn
  exact (hH.sub_const _).cexp.const_mul _

/-- 「沿矩形 $I\times[-3,3]$ 的边界正向积分 $(\pi/h)p(z)/\sin(\pi z/h)$……积分除以 $2\pi i$ 恰好恢复交替和」。
由 `rectBoundary_alternating_sum`（`RectContour.lean`）。 -/
theorem run_contour_identity {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hhε : h < ε / 8) {r : ℕ}
    {c : Fin 6 → ℕ} {P Q : ℕ} (hrun : IsMaxRun ε h r c P Q) :
    rectBoundary (fun z => (π / h) * pFn h c P z / Complex.sin (π * z / h))
        (h * (P - 1 / 2) - 3 * Complex.I) (h * (Q + 1 / 2) + 3 * Complex.I) =
      2 * π * Complex.I * ∑ k ∈ Finset.Icc P Q, (-1 : ℂ) ^ k * pFn h c P (h * k : ℝ) := by
  have hPQ' : (P : ℝ) ≤ Q := by exact_mod_cast hrun.1
  have hLR : h * (P - 1 / 2) ≤ h * (Q + 1 / 2) := by nlinarith
  have hp : ∀ z ∈ (uIcc (h * (P - 1 / 2)) (h * (Q + 1 / 2)) ×ℂ uIcc (-(3 : ℝ)) 3),
      DifferentiableAt ℂ (pFn h c P) z := by
    intro z hz
    rw [Complex.mem_reProdIm, uIcc_of_le hLR] at hz
    exact s3e_pFn_differentiableAt hε hh hhε hrun hz.1
  have := rectBoundary_alternating_sum hh (by norm_num : (0 : ℝ) < 3) hrun.1 hp
  push_cast at this ⊢
  exact this

/-- $|\sin(a+ib)|^2=\sin^2a+\sinh^2b$。 -/
theorem s3e_norm_sin_sq (a b : ℝ) :
    ‖Complex.sin (a + b * Complex.I)‖ ^ 2 = Real.sin a ^ 2 + Real.sinh b ^ 2 := by
  rw [Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, add_zero, Complex.add_im, Complex.mul_im,
    zero_add, sub_zero]
  nlinarith [Real.sin_sq_add_cos_sq a, Real.cosh_sq b]

/-- 「两条竖边位于半整数格线上，核分母满足 $|\sin(\pi z/h)|^{-1}=1/\cosh(\pi v/h)\le2e^{-\pi|v|/h}$」。 -/
theorem kernel_vertical_edge {h : ℝ} (hh : 0 < h) (m : ℤ) (v : ℝ) :
    ‖Complex.sin (π * ((h * (m + 1 / 2) : ℝ) + v * Complex.I) / h)‖⁻¹ = 1 / Real.cosh (π * v / h) ∧
      1 / Real.cosh (π * v / h) ≤ 2 * Real.exp (-(π * |v|) / h) := by
  have hz : (π : ℂ) * ((h * (m + 1 / 2) : ℝ) + v * Complex.I) / h =
      ((π * (m + 1 / 2) : ℝ) : ℂ) + ((π * v / h : ℝ) : ℂ) * Complex.I := by
    have : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    push_cast
    field_simp
  have hcos : Real.cos (π * (m + 1 / 2)) = 0 := by
    rw [Real.cos_eq_zero_iff]
    exact ⟨m, by ring⟩
  have hsin : Real.sin (π * (m + 1 / 2)) ^ 2 = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (π * (m + 1 / 2))]
  have hcosh : 0 < Real.cosh (π * v / h) := Real.cosh_pos _
  have hnorm : ‖Complex.sin (π * ((h * (m + 1 / 2) : ℝ) + v * Complex.I) / h)‖ =
      Real.cosh (π * v / h) := by
    have hsq := s3e_norm_sin_sq (π * (m + 1 / 2)) (π * v / h)
    rw [← hz, hsin, ← Real.cosh_sq'] at hsq
    have h0 := norm_nonneg (Complex.sin (π * ((h * (m + 1 / 2) : ℝ) + v * Complex.I) / h))
    nlinarith [sq_nonneg (‖Complex.sin (π * ((h * (m + 1 / 2) : ℝ) + v * Complex.I) / h)‖ -
      Real.cosh (π * v / h)), sq_nonneg (‖Complex.sin (π * ((h * (m + 1 / 2) : ℝ) + v * Complex.I) / h)‖ +
      Real.cosh (π * v / h))]
  refine ⟨by rw [hnorm, one_div], ?_⟩
  have habs : |π * v / h| = π * |v| / h := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hh]
  have hge : Real.exp (π * |v| / h) / 2 ≤ Real.cosh (π * v / h) := by
    rw [← Real.cosh_abs, habs, Real.cosh_eq]
    have := Real.exp_pos (-(π * |v| / h))
    linarith
  have hE := Real.exp_pos (π * |v| / h)
  rw [neg_div, Real.exp_neg, div_le_iff₀ hcosh]
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)] at hge
  have : 2 * (Real.exp (π * |v| / h))⁻¹ * Real.cosh (π * v / h) ≥
      2 * (Real.exp (π * |v| / h))⁻¹ * (Real.exp (π * |v| / h) / 2) := by
    gcongr; linarith
  rw [show 2 * (Real.exp (π * |v| / h))⁻¹ * (Real.exp (π * |v| / h) / 2) = 1 by field_simp] at this
  linarith

/-- 「两条水平边 $v=\pm3$ 上则不超过 $1/\sinh(3\pi/h)=O(e^{-3\pi/h})$」。
前提 $h\le\pi$：第二个不等式等价于 $\sinh b\ge e^b/4$（$b=3\pi/h$），而这当且仅当 $b\ge\frac12\ln2$，
即 $h\le6\pi/\ln2\approx27.19$；$h\le\pi$ 时它成立。下游满足：段的 `IsMaxRun` 要求段内每个指标都是 `RunIdx`，
故所有角都落在 $(\varepsilon,\pi-\varepsilon)$ 中，得 $\varepsilon<\pi/2$，再由 $h<\varepsilon/8$ 得 $h<\pi/16$。 -/
theorem kernel_horizontal_edge {h : ℝ} (hh : 0 < h) (hh_pi : h ≤ π) (x : ℝ) (s : ℝ)
    (hs : s = 3 ∨ s = -3) :
    ‖Complex.sin (π * (x + s * Complex.I) / h)‖⁻¹ ≤ 1 / Real.sinh (3 * π / h) ∧
      1 / Real.sinh (3 * π / h) ≤ 4 * Real.exp (-(3 * π) / h) := by
  have hz : (π : ℂ) * (x + s * Complex.I) / h =
      ((π * x / h : ℝ) : ℂ) + ((π * s / h : ℝ) : ℂ) * Complex.I := by
    have : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    push_cast
    field_simp
  have hB3 : 3 ≤ 3 * π / h := by
    rw [le_div_iff₀ hh]; nlinarith [Real.pi_pos]
  have hBpos : 0 < 3 * π / h := by linarith
  have hsinhpos : 0 < Real.sinh (3 * π / h) := by
    rw [Real.sinh_eq]
    have := Real.exp_lt_exp.2 (show -(3 * π / h) < 3 * π / h by linarith)
    linarith
  have hsq_s : Real.sinh (π * s / h) ^ 2 = Real.sinh (3 * π / h) ^ 2 := by
    rcases hs with rfl | rfl
    · ring_nf
    · rw [show π * (-3) / h = -(3 * π / h) by ring, Real.sinh_neg, neg_sq]
  have hsq := s3e_norm_sin_sq (π * x / h) (π * s / h)
  rw [← hz, hsq_s] at hsq
  have hle : Real.sinh (3 * π / h) ≤ ‖Complex.sin (π * (x + s * Complex.I) / h)‖ := by
    have h0 := norm_nonneg (Complex.sin (π * (x + s * Complex.I) / h))
    nlinarith [sq_nonneg (Real.sin (π * x / h))]
  refine ⟨?_, ?_⟩
  · rw [one_div]; exact inv_anti₀ hsinhpos hle
  · set B := 3 * π / h with hB
    have hE4 : 4 ≤ Real.exp B := by
      have := Real.add_one_le_exp B; linarith
    have hprod : Real.exp B * Real.exp (-B) = 1 := by rw [← Real.exp_add]; simp
    have hsinh : Real.sinh B = (Real.exp B - Real.exp (-B)) / 2 := Real.sinh_eq B
    rw [show -(3 * π) / h = -B by rw [hB]; ring, div_le_iff₀ hsinhpos, hsinh]
    nlinarith [Real.exp_pos (-B)]

/-- 「积分轮廓总长不超过 $12+2rh=12+4\pi a$」：段长 $h(Q-P+1)\le rh$。 -/
theorem contour_length_le {a r : ℕ} (hr : 1 ≤ r) {P Q : ℕ} (hPQ : P ≤ Q) (hlen : Q - P + 1 ≤ r) :
    2 * (stepH a r * (Q + 1 / 2) - stepH a r * (P - 1 / 2)) + 12 ≤ 12 + 2 * r * stepH a r ∧
      12 + 2 * r * stepH a r = 12 + 4 * π * a := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have hh : 0 ≤ stepH a r := by unfold stepH; positivity
  have hlen' : (Q : ℝ) - P + 1 ≤ r := by
    have : ((Q - P + 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast hlen
    rwa [Nat.cast_add, Nat.cast_sub hPQ, Nat.cast_one] at this
  refine ⟨?_, ?_⟩
  · nlinarith
  · unfold stepH; field_simp; ring

/-- 极大段非空，段内首项的角都离 $0,\pi$ 超过 $\varepsilon$，故 $2\varepsilon<\pi$。 -/
theorem s3e_two_eps_lt_pi {ε h : ℝ} {r : ℕ} {c : Fin 6 → ℕ} {P Q : ℕ}
    (hrun : IsMaxRun ε h r c P Q) : 2 * ε < π := by
  have hP := (hrun.2.2.2.1 P le_rfl hrun.1).2
  simp only [NearEdge, not_or, not_exists] at hP
  have h0 := hP.1 0
  push Not at h0
  linarith [h0.1, h0.2]

/-- 竖边：$|\sin(\pi z/h)|^{-1}\le2e^{-\pi|v|/h}$，竖边写成 $x=h(m+\frac12)$。 -/
theorem s3e_kernel_vertical {h : ℝ} (hh : 0 < h) {x : ℝ} (m : ℤ) (hx : x = h * (m + 1 / 2))
    (v : ℝ) :
    ‖Complex.sin (π * ((x : ℂ) + v * Complex.I) / h)‖⁻¹ ≤ 2 * Real.exp (-(π * |v|) / h) := by
  obtain ⟨e, le⟩ := kernel_vertical_edge hh m v
  rw [hx, e]
  exact le

/-- 被积函数 $(\pi/h)p(z)/\sin(\pi z/h)$ 在 $z=x+iv$ 处的模：$p$ 的界取自式 (3.3)，核的界为 $Ke^{-\pi|v|/h}$。 -/
theorem s3e_integrand_le {h C3 cc E logr : ℝ} (hh : 0 < h) {p s : ℂ} {v K : ℝ}
    (hp : |h * Real.log ‖p‖ - π * |v| - E| ≤ C3 * h * logr) (hE : E ≤ cc)
    (hs : ‖s‖⁻¹ ≤ K * Real.exp (-(π * |v|) / h)) :
    ‖(π / h : ℂ) * p / s‖ ≤ π / h * K * Real.exp (C3 * logr) * Real.exp (cc / h) := by
  have hpb : ‖p‖ ≤ Real.exp ((π * |v| + cc) / h + C3 * logr) := by
    rcases (norm_nonneg p).eq_or_lt with h0 | h0
    · rw [← h0]; exact (Real.exp_pos _).le
    rw [← Real.log_le_iff_le_exp h0]
    have h1 := (abs_le.1 hp).2
    have h2 : h * Real.log ‖p‖ ≤ h * ((π * |v| + cc) / h + C3 * logr) := by
      rw [mul_add, mul_div_cancel₀ _ hh.ne']; nlinarith
    exact le_of_mul_le_mul_left h2 hh
  have hK : 0 ≤ K * Real.exp (-(π * |v|) / h) := (inv_nonneg.2 (norm_nonneg s)).trans hs
  have hnorm : ‖(π / h : ℂ) * p / s‖ = π / h * ‖p‖ * ‖s‖⁻¹ := by
    rw [norm_div, norm_mul, div_eq_mul_inv, Complex.norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hh.le]
  have hπh : 0 ≤ π / h := div_nonneg Real.pi_pos.le hh.le
  rw [hnorm]
  calc π / h * ‖p‖ * ‖s‖⁻¹
      ≤ π / h * Real.exp ((π * |v| + cc) / h + C3 * logr) * (K * Real.exp (-(π * |v|) / h)) := by
        gcongr
    _ = π / h * K * Real.exp (C3 * logr) * Real.exp (cc / h) := by
        rw [show (π * |v| + cc) / h + C3 * logr = π * |v| / h + C3 * logr + cc / h by ring,
          Real.exp_add, Real.exp_add, neg_div, Real.exp_neg]
        field_simp

/-- 围道积分四条边之和的模不超过四条边的模之和。 -/
theorem s3e_norm_rect_le (A B C D : ℂ) :
    ‖A - B + Complex.I * C - Complex.I * D‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ := by
  have h1 := norm_sub_le (A - B + Complex.I * C) (Complex.I * D)
  have h2 := norm_add_le (A - B) (Complex.I * C)
  have h3 := norm_sub_le A B
  simp only [norm_mul, Complex.norm_I, one_mul] at h1 h2
  linarith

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
  obtain ⟨C3, hC3⟩ := eq_3_3 a ha hε
  refine ⟨(12 + 4 * π * a) / (π * a), C3 + 1, fun cc r hr hr3 hcop hhε c hc P Q hrun hvert hhor => ?_⟩
  set h := stepH a r with hdef
  have hh : 0 < h := s3a_stepH_pos ha hr3
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hhπ : h ≤ π := by linarith [s3e_two_eps_lt_pi hrun]
  have hPQ : (P : ℝ) ≤ Q := by exact_mod_cast hrun.1
  have hLR : h * (P - 1 / 2) ≤ h * (Q + 1 / 2) := by nlinarith
  have hlen : Q - P + 1 ≤ r := by
    have h1 := hrun.2.2.1
    have h2 : kMax r c ≤ r - 2 := min_le_left _ _
    omega
  obtain ⟨hcl, hcl'⟩ := contour_length_le (a := a) (by omega : 1 ≤ r) hrun.1 hlen
  set M := π / h * 4 * Real.exp (C3 * Real.log r) * Real.exp (cc / h) with hM
  have hM0 : 0 ≤ M := by positivity
  set f : ℂ → ℂ := fun z => (π / h) * pFn h c P z / Complex.sin (π * z / h) with hf
  -- 竖边：$x$ 为两端点，$\rho=e^{-2|v|}\in[e^{-6},1]$
  have hvb : ∀ x ∈ ({h * (P - 1 / 2), h * (Q + 1 / 2)} : Set ℝ), ∀ y ∈ uIoc (-3 : ℝ) 3,
      ‖f (x + y * Complex.I)‖ ≤ M := by
    intro x hx y hy
    have hy3 : |y| ≤ 3 := by
      rw [uIoc_of_le (by norm_num)] at hy; rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    have hxI : x ∈ segI h P Q := by
      rcases hx with rfl | rfl
      · exact ⟨le_rfl, hLR⟩
      · exact ⟨hLR, le_rfl⟩
    have hρ : Real.exp (-2 * |y|) ∈ Icc (Real.exp (-6)) 1 :=
      ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_one_iff.2 (by linarith [abs_nonneg y])⟩
    have hker : ‖Complex.sin (π * ((x : ℂ) + y * Complex.I) / h)‖⁻¹ ≤
        2 * Real.exp (-(π * |y|) / h) := by
      rcases hx with rfl | rfl
      · exact s3e_kernel_vertical hh ((P : ℤ) - 1) (by push_cast; ring) y
      · exact s3e_kernel_vertical hh (Q : ℤ) (by push_cast; ring) y
    have := s3e_integrand_le hh (hC3 r hr hr3 hcop hhε c hc P Q hrun x hxI y hy3)
      (hvert x hx _ hρ) hker
    refine this.trans ?_
    rw [hM]
    gcongr
    norm_num
  -- 水平边：$v=\pm3$，$\rho=e^{-6}$
  have hhb : ∀ s : ℝ, (s = 3 ∨ s = -3) → ∀ x ∈ uIoc (h * (P - 1 / 2)) (h * (Q + 1 / 2)),
      ‖f (x + s * Complex.I)‖ ≤ M := by
    intro s hs x hx
    have hxI : x ∈ segI h P Q := by
      rw [uIoc_of_le hLR] at hx; exact ⟨hx.1.le, hx.2⟩
    have hs3 : |s| = 3 := by rcases hs with rfl | rfl <;> norm_num
    have hρ : Real.exp (-2 * |s|) = Real.exp (-6) := by rw [hs3]; norm_num
    have hker : ‖Complex.sin (π * ((x : ℂ) + s * Complex.I) / h)‖⁻¹ ≤
        4 * Real.exp (-(π * |s|) / h) := by
      obtain ⟨k1, k2⟩ := kernel_horizontal_edge hh hhπ x s hs
      rw [hs3, mul_comm π 3]
      exact k1.trans k2
    have hE := hhor x hxI
    rw [← hρ] at hE
    exact s3e_integrand_le hh (hC3 r hr hr3 hcop hhε c hc P Q hrun x hxI s (le_of_eq hs3)) hE hker
  -- 围道积分的模
  have hrect : ‖rectBoundary f (h * (P - 1 / 2) - 3 * Complex.I) (h * (Q + 1 / 2) + 3 * Complex.I)‖ ≤
      M * (2 * (h * (Q + 1 / 2) - h * (P - 1 / 2)) + 12) := by
    unfold rectBoundary
    have e1 : ((h : ℂ) * (P - 1 / 2) - 3 * Complex.I).re = h * (P - 1 / 2) := by simp
    have e2 : ((h : ℂ) * (P - 1 / 2) - 3 * Complex.I).im = -3 := by simp
    have e3 : ((h : ℂ) * (Q + 1 / 2) + 3 * Complex.I).re = h * (Q + 1 / 2) := by simp
    have e4 : ((h : ℂ) * (Q + 1 / 2) + 3 * Complex.I).im = 3 := by simp
    rw [e1, e2, e3, e4]
    have b1 := intervalIntegral.norm_integral_le_of_norm_le_const
      (hhb (-3) (Or.inr rfl))
    have b2 := intervalIntegral.norm_integral_le_of_norm_le_const
      (hhb 3 (Or.inl rfl))
    have b3 := intervalIntegral.norm_integral_le_of_norm_le_const
      (hvb (h * (Q + 1 / 2)) (Or.inr rfl))
    have b4 := intervalIntegral.norm_integral_le_of_norm_le_const
      (hvb (h * (P - 1 / 2)) (Or.inl rfl))
    push_cast at b1 b2 b3 b4
    rw [abs_of_nonneg (by linarith)] at b1 b2
    rw [abs_of_nonneg (by norm_num)] at b3 b4
    refine (s3e_norm_rect_le _ _ _ _).trans ?_
    simp only [neg_mul] at b1
    norm_num at b3 b4 ⊢
    nlinarith [b1, b2, b3, b4]
  have hid := run_contour_identity hε hh hhε hrun
  have habs := run_sum_abs_eq ha hε hr hr3 hcop hhε hc hrun
  rw [habs]
  have hS : ‖∑ k ∈ Finset.Icc P Q, (-1 : ℂ) ^ k * pFn h c P (h * k : ℝ)‖ =
      ‖rectBoundary f (h * (P - 1 / 2) - 3 * Complex.I) (h * (Q + 1 / 2) + 3 * Complex.I)‖ /
        (2 * π) := by
    rw [hf, hid, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    norm_num
  rw [hS, div_le_iff₀ (by positivity)]
  refine hrect.trans ?_
  have hlen12 : 2 * (h * (Q + 1 / 2) - h * (P - 1 / 2)) + 12 ≤ 12 + 4 * π * a := by linarith
  have hrp : (r : ℝ) ^ (C3 + 1) = Real.exp (C3 * Real.log r) * r := by
    rw [Real.rpow_add hrpos, Real.rpow_one, Real.rpow_def_of_pos hrpos, mul_comm (Real.log r)]
  have hhr : h = 2 * π * a / r := rfl
  calc M * (2 * (h * (Q + 1 / 2) - h * (P - 1 / 2)) + 12)
      ≤ M * (12 + 4 * π * a) := mul_le_mul_of_nonneg_left hlen12 hM0
    _ = (12 + 4 * π * a) / (π * a) * (r : ℝ) ^ (C3 + 1) * Real.exp (cc / h) * (2 * π) := by
        rw [hrp, hM, hhr]
        field_simp
        ring

/-! ### 第 259 至 262 行：归结为三类实函数上界 -/

/-- 第 259 至 262 行归结出的三类实函数上界，上界常数为 $c$（`cc`）：
1. $S\ne3\pi$ 时 $\Phi\le c$；2. $S=3\pi$ 时 $E_{e^{-6}}\le c$；
3. $S=3\pi$ 且至少一角距 $0$ 或 $\pi$ 不超过 $2\varepsilon$ 时，$0\le\rho\le1$ 上 $E_\rho\le c$。 -/
def ThreeRealBounds (ε cc : ℝ) : Prop :=
  (∀ x y : Fin 4 → ℝ, Reduced x y → ∀ N : ℕ, totalAngle x y = N * π → N ≠ 3 →
    octaPhi x y ≤ cc) ∧
  (∀ x y : Fin 4 → ℝ, Reduced x y → totalAngle x y = 3 * π →
    eRho (Real.exp (-6)) x y ≤ cc) ∧
  (∀ x y : Fin 4 → ℝ, Reduced x y → totalAngle x y = 3 * π → NearEdge (2 * ε) x y →
    ∀ ρ ∈ Icc (0 : ℝ) 1, eRho ρ x y ≤ cc)

theorem s3e_nearEdge_mono {ε ε' : ℝ} (hle : ε ≤ ε') {x y : Fin 4 → ℝ} (h : NearEdge ε x y) :
    NearEdge ε' x y := by
  rcases h with ⟨i, hi | hi⟩ | ⟨j, hj | hj⟩
  · exact Or.inl ⟨i, Or.inl (by linarith)⟩
  · exact Or.inl ⟨i, Or.inr (by linarith)⟩
  · exact Or.inr ⟨j, Or.inl (by linarith)⟩
  · exact Or.inr ⟨j, Or.inr (by linarith)⟩

/-- 由 $h\log|t|\le c+C h\log r$ 得 $|t|\le r^Ce^{c/h}$（$t=0$ 时显然）。 -/
theorem s3e_abs_le_of_log_le {t h cc C : ℝ} {r : ℕ} (hh : 0 < h) (hr : 0 < r)
    (hlog : h * Real.log |t| ≤ cc + C * h * Real.log r) :
    |t| ≤ (r : ℝ) ^ C * Real.exp (cc / h) := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  rcases (abs_nonneg t).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  have h1 : Real.log |t| ≤ cc / h + C * Real.log r := by
    refine le_of_mul_le_mul_left ?_ hh
    rw [mul_add, mul_div_cancel₀ _ hh.ne']
    linarith
  calc |t| ≤ Real.exp (cc / h + C * Real.log r) := (Real.log_le_iff_le_exp h0).1 h1
    _ = (r : ℝ) ^ C * Real.exp (cc / h) := by
        rw [Real.exp_add, Real.rpow_def_of_pos hrpos, mul_comm (Real.log r), mul_comm]

/-- 段内（含端点）的线性延拓角都在 $[0,\pi)$ 中（由 `seg_angles_far`）。 -/
theorem s3e_seg_reduced {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hhε : h < ε / 8) {r : ℕ}
    {c : Fin 6 → ℕ} {P Q : ℕ} (hrun : IsMaxRun ε h r c P Q) {x : ℝ} (hx : x ∈ segI h P Q) :
    Reduced (segX h c P x) (segY h c P x) := by
  obtain ⟨hX, hY⟩ := seg_angles_far hε hh hhε hrun hx
  exact ⟨fun i => ⟨by linarith [(hX i).1], by linarith [(hX i).2]⟩,
    fun j => ⟨by linarith [(hY j).1], by linarith [(hY j).2]⟩⟩

/-- 「至此，命题 3.1 归结为如下三类实函数上界：1. $S\ne3\pi$ 时的 $\Phi=E_1$；2. $S=3\pi$、$\rho=e^{-6}$ 时
水平边上的 $E_\rho$；3. $S=3\pi$、$0\le\rho\le1$ 且至少一角距 $0$ 或 $\pi$ 不超过 $2\varepsilon$ 时竖边（及
$\rho=1$ 时孤立实轴项）上的 $E_\rho$」。$\varepsilon$ 先固定；三类上界都不超过 $c$ 时，
$|\{6j\}|\le C_ar^{b_a}e^{c/h}$。 -/
theorem sixjAbs_le_of_three_bounds (a : ℕ) (ha : 1 ≤ a) {ε : ℝ} (hε : 0 < ε) {cc : ℝ} (hcc : 0 ≤ cc)
    (hb : ThreeRealBounds ε cc) :
    ∃ Ca ba : ℝ, ∀ r : ℕ, Odd r → 3 ≤ r → Nat.Coprime a r → ∀ c : Fin 6 → ℕ, Admissible r c →
      sixjAbs a r c ≤ Ca * (r : ℝ) ^ ba * Real.exp (cc / stepH a r) := by
  classical
  obtain ⟨h1, h2, h3⟩ := hb
  obtain ⟨C0, b0, hC0⟩ := sixjAbs_le a ha
  obtain ⟨C1, hC1⟩ := log_racahTerm_estimate_reduced a ha
  obtain ⟨C2, b2, hC2⟩ := run_sum_le a ha hε
  set ba := max b0 (max (C1 + 1) (b2 + 1)) with hba
  refine ⟨|C0| * Real.exp (8 * |cAbs| / ε) + 1 + |C2|, ba,
    fun r hr hr3 hcop c hc => ?_⟩
  set h := stepH a r with hdef
  have hh : 0 < h := s3a_stepH_pos ha hr3
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hrpos : (0 : ℝ) < r := by linarith
  have hexp1 : 1 ≤ Real.exp (cc / h) := Real.one_le_exp (div_nonneg hcc hh.le)
  have hrb : ∀ b, b ≤ ba → (r : ℝ) ^ b ≤ (r : ℝ) ^ ba := fun b hb =>
    Real.rpow_le_rpow_of_exponent_le hr1 hb
  have hE0 : 0 ≤ Real.exp (cc / h) := (Real.exp_pos _).le
  have hrba0 : 0 ≤ (r : ℝ) ^ ba := Real.rpow_nonneg hrpos.le _
  rcases le_or_gt (ε / 8) h with hsmall | hhε
  · -- 较小的阶数（$h\ge\varepsilon/8$）：并入常数，用短版界 `sixjAbs_le`
    have hb0 := hC0 r hr hr3 hcop c hc
    have hexpA : Real.exp (cAbs / h) ≤ Real.exp (8 * |cAbs| / ε) := by
      refine Real.exp_le_exp.2 ?_
      calc cAbs / h ≤ |cAbs| / h := by gcongr; exact le_abs_self _
        _ ≤ |cAbs| / (ε / 8) := by gcongr
        _ = 8 * |cAbs| / ε := by field_simp
    calc sixjAbs a r c ≤ C0 * (r : ℝ) ^ b0 * Real.exp (cAbs / h) := hb0
      _ ≤ |C0| * (r : ℝ) ^ ba * Real.exp (8 * |cAbs| / ε) :=
          mul_le_mul (mul_le_mul (le_abs_self C0) (hrb b0 (le_max_left _ _))
            (Real.rpow_nonneg hrpos.le _) (abs_nonneg _)) hexpA (Real.exp_pos _).le
            (mul_nonneg (abs_nonneg _) hrba0)
      _ ≤ |C0| * (r : ℝ) ^ ba * Real.exp (8 * |cAbs| / ε) * Real.exp (cc / h) :=
          le_mul_of_one_le_right (by positivity) hexp1
      _ ≤ (|C0| * Real.exp (8 * |cAbs| / ε) + 1 + |C2|) * (r : ℝ) ^ ba * Real.exp (cc / h) := by
          nlinarith [mul_nonneg hrba0 hE0, abs_nonneg C2]
  -- $h<\varepsilon/8$：拆成孤立项与极大段
  obtain ⟨runs, hruns, hcard, hsum⟩ := racah_sum_decomp ε h (by omega : 1 ≤ r) c
  set R := Finset.Icc (kMin c) (kMax r c) with hR
  -- 孤立项与 $S\ne3\pi$ 的项：式 (3.2)，$\Phi=E_1\le c$
  have hiso : ∀ k ∈ R.filter (fun k => ¬ RunIdx ε h c k),
      |racahTerm h c k| ≤ (r : ℝ) ^ C1 * Real.exp (cc / h) := by
    intro k hk
    rw [Finset.mem_filter, hR, Finset.mem_Icc] at hk
    obtain ⟨⟨hk0, hk1⟩, hnrun⟩ := hk
    obtain ⟨-, hRed⟩ := octaPhi_reducePi (xAng h c k) (yAng h c k)
    obtain ⟨N, hN⟩ := totalAngle_reducePi (sum_angles_eq_zero hc h k)
    have hΦ : octaPhi (fun i => reducePi (xAng h c k i)) (fun j => reducePi (yAng h c k j)) ≤ cc := by
      by_cases hN3 : N = 3
      · subst hN3
        have hS : totalAngle (foldX h c k) (foldY h c k) = 3 * π := by
          rw [show foldX h c k = fun i => reducePi (xAng h c k i) from rfl,
            show foldY h c k = fun j => reducePi (yAng h c k j) from rfl, hN]
          norm_num
        have hnear : NearEdge ε (foldX h c k) (foldY h c k) := by
          by_contra hne
          exact hnrun ⟨hS, hne⟩
        rw [← eRho_one]
        exact h3 _ _ hRed hS (s3e_nearEdge_mono (by linarith) hnear) 1 ⟨zero_le_one, le_rfl⟩
      · exact h1 _ _ hRed N hN hN3
    have hlog := (abs_le.1 (hC1 r hr hr3 hcop c hc k hk0 hk1)).2
    exact s3e_abs_le_of_log_le hh (by omega) (by linarith)
  -- 极大段：`run_sum_le`，前提由三类上界的第 2、3 类给出
  have hrun_le : ∀ pq ∈ runs, |∑ k ∈ Finset.Icc pq.1 pq.2, racahTerm h c k| ≤
      C2 * (r : ℝ) ^ b2 * Real.exp (cc / h) := by
    intro pq hpq
    have hrun := hruns pq hpq
    have hPQ : (pq.1 : ℝ) ≤ pq.2 := by exact_mod_cast hrun.1
    have hLR : h * (pq.1 - 1 / 2) ≤ h * (pq.2 + 1 / 2) := by nlinarith
    refine hC2 cc r hr hr3 hcop hhε c hc pq.1 pq.2 hrun ?_ ?_
    · intro x hx ρ hρ
      have hxI : x ∈ segI h pq.1 pq.2 := by
        rcases hx with rfl | rfl
        · exact ⟨le_rfl, hLR⟩
        · exact ⟨hLR, le_rfl⟩
      have hnear : NearEdge (2 * ε) (segX h c pq.1 x) (segY h c pq.1 x) := by
        rcases hx with rfl | rfl
        · exact seg_left_end_near ha hε hr3 hhε hrun
        · exact seg_right_end_near ha hε hr3 hhε hrun
      exact h3 _ _ (s3e_seg_reduced hε hh hhε hrun hxI) (totalAngle_seg hrun x) hnear ρ
        ⟨(Real.exp_pos _).le.trans hρ.1, hρ.2⟩
    · intro x hx
      exact h2 _ _ (s3e_seg_reduced hε hh hhε hrun hx) (totalAngle_seg hrun x)
  -- 合计：项数与段数都不超过 $r$
  have hA : ∑ k ∈ R.filter (fun k => ¬ RunIdx ε h c k), |racahTerm h c k| ≤
      (r : ℝ) ^ (C1 + 1) * Real.exp (cc / h) := by
    calc ∑ k ∈ R.filter (fun k => ¬ RunIdx ε h c k), |racahTerm h c k|
        ≤ ∑ k ∈ R.filter (fun k => ¬ RunIdx ε h c k), (r : ℝ) ^ C1 * Real.exp (cc / h) :=
          Finset.sum_le_sum hiso
      _ = ((R.filter (fun k => ¬ RunIdx ε h c k)).card : ℝ) * ((r : ℝ) ^ C1 * Real.exp (cc / h)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (r : ℝ) * ((r : ℝ) ^ C1 * Real.exp (cc / h)) := by
          gcongr
          exact (Finset.card_filter_le R _).trans (card_range_le (c := c) (by omega : 1 ≤ r))
      _ = (r : ℝ) ^ (C1 + 1) * Real.exp (cc / h) := by
          rw [Real.rpow_add hrpos, Real.rpow_one]; ring
  have hB : ∑ pq ∈ runs, |∑ k ∈ Finset.Icc pq.1 pq.2, racahTerm h c k| ≤
      |C2| * (r : ℝ) ^ (b2 + 1) * Real.exp (cc / h) := by
    have hC2abs : ∀ pq ∈ runs, |∑ k ∈ Finset.Icc pq.1 pq.2, racahTerm h c k| ≤
        |C2| * (r : ℝ) ^ b2 * Real.exp (cc / h) := fun pq hpq =>
      (hrun_le pq hpq).trans (by gcongr; exact le_abs_self _)
    calc ∑ pq ∈ runs, |∑ k ∈ Finset.Icc pq.1 pq.2, racahTerm h c k|
        ≤ ∑ pq ∈ runs, |C2| * (r : ℝ) ^ b2 * Real.exp (cc / h) := Finset.sum_le_sum hC2abs
      _ = (runs.card : ℝ) * (|C2| * (r : ℝ) ^ b2 * Real.exp (cc / h)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (r : ℝ) * (|C2| * (r : ℝ) ^ b2 * Real.exp (cc / h)) := by
          gcongr
      _ = |C2| * (r : ℝ) ^ (b2 + 1) * Real.exp (cc / h) := by
          rw [Real.rpow_add hrpos, Real.rpow_one]; ring
  have hmain : sixjAbs a r c ≤
      (r : ℝ) ^ (C1 + 1) * Real.exp (cc / h) + |C2| * (r : ℝ) ^ (b2 + 1) * Real.exp (cc / h) := by
    unfold sixjAbs
    rw [← hdef, ← hR, hsum]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (Finset.abs_sum_le_sum_abs _ _).trans hA
    · exact (Finset.abs_sum_le_sum_abs _ _).trans hB
  have hr1' : (r : ℝ) ^ (C1 + 1) ≤ (r : ℝ) ^ ba := hrb _ ((le_max_left _ _).trans (le_max_right _ _))
  have hr2' : (r : ℝ) ^ (b2 + 1) ≤ (r : ℝ) ^ ba := hrb _ ((le_max_right _ _).trans (le_max_right _ _))
  refine hmain.trans ?_
  have hC0' : 0 ≤ |C0| * Real.exp (8 * |cAbs| / ε) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hr1' hE0, mul_le_mul_of_nonneg_right hr2' hE0,
    mul_nonneg (abs_nonneg C2) (mul_nonneg hrba0 hE0), mul_nonneg hC0' (mul_nonneg hrba0 hE0),
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr2' hE0) (abs_nonneg C2)]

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
  obtain ⟨x0, x1, x2, x3⟩ := segX_anchor
  obtain ⟨y0, y1, y2, y3⟩ := segY_anchor
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  have hmem : ∀ m : ℝ, 0 ≤ m → m < 401 → m * π / 401 ∈ Ico 0 π := fun m h0 h1 =>
    ⟨by positivity, by rw [div_lt_iff₀ (by norm_num)]; nlinarith⟩
  refine ⟨⟨fun i => ?_, fun j => ?_⟩, ?_, ?_⟩
  · fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]; rw [x0]; exact hmem _ (by norm_num) (by norm_num)
    · simp only [Fin.mk_one, Fin.isValue]; rw [x1]; exact hmem _ (by norm_num) (by norm_num)
    · simp only [Fin.reduceFinMk, Fin.isValue]; rw [x2]; exact hmem _ (by norm_num) (by norm_num)
    · simp only [Fin.reduceFinMk, Fin.isValue]; rw [x3]; exact hmem _ (by norm_num) (by norm_num)
  · fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue]; rw [y0]; exact hmem _ (by norm_num) (by norm_num)
    · simp only [Fin.mk_one, Fin.isValue]; rw [y1]; exact hmem _ (by norm_num) (by norm_num)
    · simp only [Fin.reduceFinMk, Fin.isValue]; rw [y2]; exact hmem _ (by norm_num) (by norm_num)
    · simp only [Fin.reduceFinMk, Fin.isValue]; rw [y3]; exact hmem _ (by norm_num) (by norm_num)
  · unfold totalAngle
    rw [Fin.sum_univ_four, Fin.sum_univ_four, x0, x1, x2, x3, y0, y1, y2, y3]
    ring
  · refine Or.inl ⟨1, Or.inl ?_⟩
    rw [x1, div_le_iff₀ (by norm_num)]
    nlinarith

/-- $0\le\rho\le1$ 时 $|\Lambda_\rho(t)|\le\frac12\sum_{n\ge1}n^{-2}$。 -/
theorem s3e_abs_lobachevskyRho_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (t : ℝ) :
    |lobachevskyRho ρ t| ≤ 1 / 2 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 := by
  have hsum : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    simpa using this
  have hterm : ∀ n : ℕ, ‖ρ ^ (n + 1) * Real.sin (2 * ((n : ℝ) + 1) * t) / ((n : ℝ) + 1) ^ 2‖ ≤
      1 / ((n : ℝ) + 1) ^ 2 := by
    intro n
    have hs : |Real.sin (2 * ((n : ℝ) + 1) * t)| ≤ 1 := Real.abs_sin_le_one _
    have hp : 0 ≤ ρ ^ (n + 1) := pow_nonneg h0 _
    have hp1 : ρ ^ (n + 1) ≤ 1 := pow_le_one₀ h0 h1
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hp,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 2)]
    gcongr
    nlinarith [abs_nonneg (Real.sin (2 * ((n : ℝ) + 1) * t))]
  have hnorm : Summable (fun n : ℕ =>
      ‖ρ ^ (n + 1) * Real.sin (2 * ((n : ℝ) + 1) * t) / ((n : ℝ) + 1) ^ 2‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hterm hsum
  unfold lobachevskyRho
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← Real.norm_eq_abs]
  gcongr
  exact (norm_tsum_le_tsum_norm hnorm).trans (Summable.tsum_le_tsum hterm hnorm hsum)

/-- 见证：`sixjAbs_le_of_three_bounds` 的三个前提可同时满足（取某个 $cc\ge0$）。
前提对所有约化组态陈述，与具体数据无关。 -/
theorem sixjAbs_premises_witness (ε : ℝ) (hε : 0 < ε) :
    ∃ cc : ℝ, 0 ≤ cc ∧ ThreeRealBounds ε cc := by
  set B := 1 / 2 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 with hB
  have hB0 : 0 ≤ B := by
    rw [hB]; exact mul_nonneg (by norm_num) (tsum_nonneg fun n => by positivity)
  have hA0 : 0 ≤ lobachevsky (π / 6) := (abs_nonneg _).trans (abs_lobachevsky_le 0)
  have hall : ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ x y : Fin 4 → ℝ,
      eRho ρ x y ≤ 8 * B + 8 * lobachevsky (π / 6) := by
    intro ρ hρ x y
    have hl : ∀ t, lobachevskyRho ρ t ≤ B := fun t =>
      (le_abs_self _).trans (s3e_abs_lobachevskyRho_le hρ.1 hρ.2 t)
    have hx : ∑ i, lobachevskyRho ρ (x i) ≤ ∑ _i : Fin 4, B := Finset.sum_le_sum fun i _ => hl _
    have hy : ∑ j, lobachevskyRho ρ (y j) ≤ ∑ _j : Fin 4, B := Finset.sum_le_sum fun j _ => hl _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hx hy
    have hc := cross_terms_le x y
    unfold eRho
    push_cast at hx hy
    linarith
  refine ⟨8 * B + 8 * lobachevsky (π / 6), by positivity, ?_, ?_, ?_⟩
  · intro x y _ N _ _
    rw [← eRho_one]
    exact hall 1 ⟨zero_le_one, le_rfl⟩ x y
  · intro x y _ _
    exact hall _ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by norm_num)⟩ x y
  · intro x y _ _ _ ρ hρ
    exact hall ρ hρ x y

end LinearVolumeBound
