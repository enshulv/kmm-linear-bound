module

public import LinearVolumeBound.RacahSum
public import LinearVolumeBound.Proposition41
public import LinearVolumeBound.AbelPlana
public import LinearVolumeBound.RectContour
public import Mathlib.Analysis.Calculus.FDeriv.Extend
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

/-- $|e^{-2v+2it}|\le1$，且 $v=0$ 时 $e^{2it}\ne1$，故 $1-e^{-2v+2it}$ 落在右半平面。 -/
theorem s3c_one_sub_exp_re_pos {t v : ℝ} (ht0 : 0 < t) (htπ : t < π) (hv : 0 ≤ v) :
    0 < (1 - Complex.exp (-2 * v + 2 * t * Complex.I)).re := by
  have hre : (Complex.exp (-2 * v + 2 * t * Complex.I)).re = Real.exp (-2 * v) * Real.cos (2 * t) := by
    rw [Complex.exp_re]; simp
  rw [Complex.sub_re, Complex.one_re, hre, sub_pos]
  have hcos : Real.cos (2 * t) < 1 := by
    have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htπ
    rw [Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq t]
  have he : Real.exp (-2 * v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rcases le_or_gt (Real.cos (2 * t)) 0 with hc | hc
  · nlinarith [Real.exp_pos (-2 * v)]
  · nlinarith

/-- 「正弦指数式」：$\sin(t+iv)=\frac{e^v}2e^{i(\pi/2-t)}(1-e^{-2v+2it})$。 -/
theorem s3c_sin_eq_mul {t v : ℝ} :
    Complex.sin (t + v * Complex.I) =
      (Real.exp v / 2 : ℝ) * Complex.exp ((π / 2 - t : ℝ) * Complex.I) *
        (1 - Complex.exp (-2 * v + 2 * t * Complex.I)) := by
  have hI : Complex.exp ((π / 2 : ℝ) * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I]; push_cast; rw [Complex.cos_pi_div_two, Complex.sin_pi_div_two]; ring
  set E := Complex.exp (t * Complex.I) with hE
  set F := Complex.exp v with hF
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hF0 : F ≠ 0 := Complex.exp_ne_zero _
  have h1 : Complex.exp (-(t + v * Complex.I) * Complex.I) = F * E⁻¹ := by
    rw [hF, hE, ← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring_nf; rw [Complex.I_sq]; ring
  have h2 : Complex.exp ((t + v * Complex.I) * Complex.I) = E * F⁻¹ := by
    rw [hF, hE, ← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring_nf; rw [Complex.I_sq]; ring
  have h3 : Complex.exp ((π / 2 - t : ℝ) * Complex.I) = Complex.I * E⁻¹ := by
    have : Complex.exp ((π / 2 - t : ℝ) * Complex.I) =
        Complex.exp ((π / 2 : ℝ) * Complex.I) * Complex.exp (-(t * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this, hI, Complex.exp_neg]
  have h4 : Complex.exp (-2 * v + 2 * t * Complex.I) = F⁻¹ ^ 2 * E ^ 2 := by
    rw [hF, hE, ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [Complex.sin, h1, h2, h3, h4]
  push_cast
  rw [← hF]
  field_simp

/-- 「$\arg\sin(t+iv)=\frac\pi2-t+\arg(1-e^{-2v+2it})$」（$0<t<\pi$，$v\ge0$）。 -/
theorem arg_sin_eq {t v : ℝ} (ht0 : 0 < t) (htπ : t < π) (hv : 0 ≤ v) :
    Complex.arg (Complex.sin (t + v * Complex.I)) =
      π / 2 - t + Complex.arg (1 - Complex.exp (-2 * v + 2 * t * Complex.I)) := by
  set w := 1 - Complex.exp (-2 * v + 2 * t * Complex.I) with hw
  have hre : 0 < w.re := s3c_one_sub_exp_re_pos ht0 htπ hv
  have hw0 : w ≠ 0 := fun h => by rw [h, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  have harg : |Complex.arg w| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have hsin : Complex.sin (t + v * Complex.I) =
      ((Real.exp v / 2 * ‖w‖ : ℝ) : ℂ) *
        Complex.exp ((π / 2 - t + Complex.arg w : ℝ) * Complex.I) := by
    rw [s3c_sin_eq_mul, ← hw]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
    have : Complex.exp ((π / 2 - t + Complex.arg w : ℝ) * Complex.I) =
        Complex.exp ((π / 2 - t : ℝ) * Complex.I) * Complex.exp (Complex.arg w * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this]; push_cast; ring
  rw [hsin, Complex.arg_real_mul _ (by positivity), Complex.arg_exp]
  have him : ((π / 2 - t + Complex.arg w : ℝ) * Complex.I).im = π / 2 - t + Complex.arg w := by
    simp
  rw [him, toIocMod_eq_self]
  constructor
  · linarith [abs_lt.mp harg]
  · linarith [abs_lt.mp harg]

/-- 第 $n$ 项（下标从 0 起）：$e^{-2v(n+1)}\sin(2(n+1)t)/(n+1)^2$。 -/
noncomputable def s3c_term (t : ℝ) (n : ℕ) (v : ℝ) : ℝ :=
  Real.exp (-2 * v) ^ (n + 1) * Real.sin (2 * (n + 1) * t) / ((n : ℝ) + 1) ^ 2

/-- 逐项导数：$-2e^{-2v(n+1)}\sin(2(n+1)t)/(n+1)$。 -/
noncomputable def s3c_termDeriv (t : ℝ) (n : ℕ) (v : ℝ) : ℝ :=
  -2 * Real.exp (-2 * v) ^ (n + 1) * Real.sin (2 * (n + 1) * t) / ((n : ℝ) + 1)

/-- 第 $n$ 项对 $v$ 求导。 -/
theorem s3c_hasDerivAt_term (t : ℝ) (n : ℕ) (v : ℝ) :
    HasDerivAt (s3c_term t n) (s3c_termDeriv t n v) v := by
  have h := (((hasDerivAt_id v).const_mul (-2)).exp.pow (n + 1)).mul_const
    (Real.sin (2 * (n + 1) * t))
  have h2 := h.div_const (((n : ℝ) + 1) ^ 2)
  unfold s3c_term s3c_termDeriv
  convert h2 using 1
  · ext y; simp
  · have : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [id, Nat.cast_add, Nat.cast_one, add_tsub_cancel_right, mul_one]
    field_simp
    rw [pow_succ]; ring

theorem s3c_continuous_term (t : ℝ) (n : ℕ) : Continuous (s3c_term t n) := by
  unfold s3c_term; fun_prop

theorem s3c_abs_term_le (t : ℝ) (n : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    |s3c_term t n v| ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
  unfold s3c_term
  have he0 : 0 ≤ Real.exp (-2 * v) := (Real.exp_pos _).le
  have he1 : Real.exp (-2 * v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hp : Real.exp (-2 * v) ^ (n + 1) ≤ 1 := pow_le_one₀ he0 he1
  rw [abs_div, abs_mul, abs_of_nonneg (pow_nonneg he0 _),
    abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 2)]
  gcongr
  calc Real.exp (-2 * v) ^ (n + 1) * |Real.sin (2 * (n + 1) * t)| ≤ 1 * 1 := by
        gcongr
        exact Real.abs_sin_le_one _
    _ = 1 := by ring

theorem s3c_abs_termDeriv_le (t : ℝ) (n : ℕ) {v y : ℝ} (hy : v / 2 < y) :
    |s3c_termDeriv t n y| ≤ 2 * Real.exp (-v) ^ (n + 1) := by
  unfold s3c_termDeriv
  have he0 : 0 ≤ Real.exp (-2 * y) := (Real.exp_pos _).le
  have hle : Real.exp (-2 * y) ≤ Real.exp (-v) := Real.exp_le_exp.mpr (by linarith)
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1),
    abs_of_nonneg (pow_nonneg he0 _), div_le_iff₀ (by positivity)]
  have hs := Real.abs_sin_le_one (2 * (n + 1) * t)
  have hp : Real.exp (-2 * y) ^ (n + 1) ≤ Real.exp (-v) ^ (n + 1) := pow_le_pow_left₀ he0 hle _
  have hp0 : 0 ≤ Real.exp (-v) ^ (n + 1) := by positivity
  rw [abs_neg, abs_two]
  nlinarith [mul_le_mul hp hs (abs_nonneg _) hp0, mul_le_mul_of_nonneg_left hn hp0]

/-- 逐项导数之和：$\sum_n s3c\_termDeriv = 2\arg(1-e^{-2v+2it})$（$v>0$，由 $-\log(1-w)=\sum w^m/m$）。 -/
theorem s3c_hasSum_termDeriv {t v : ℝ} (hv : 0 < v) :
    HasSum (fun n => s3c_termDeriv t n v)
      (2 * Complex.arg (1 - Complex.exp (-2 * v + 2 * t * Complex.I))) := by
  set w := Complex.exp (-2 * v + 2 * t * Complex.I) with hw
  have hwn : ‖w‖ < 1 := by
    rw [hw, Complex.norm_exp]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    norm_num
    exact hv
  have h := Complex.imCLM.hasSum (Complex.hasSum_taylorSeries_neg_log' hwn)
  have h2 := h.mul_left (-2)
  simp only [Complex.imCLM_apply, Complex.neg_im, Complex.log_im] at h2
  convert h2 using 1
  · ext n
    have hpow : w ^ (n + 1) = Complex.exp (((n + 1 : ℕ) : ℂ) * (-2 * v + 2 * t * Complex.I)) := by
      rw [hw, Complex.exp_nat_mul]
    have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.div_ofReal_im, hpow, Complex.exp_im]
    unfold s3c_termDeriv
    have hre : (((n + 1 : ℕ) : ℂ) * (-2 * v + 2 * t * Complex.I)).re = (n + 1 : ℕ) * (-2 * v) := by
      simp
    have him : (((n + 1 : ℕ) : ℂ) * (-2 * v + 2 * t * Complex.I)).im = 2 * (n + 1) * t := by
      simp; ring
    rw [hre, him, Real.exp_nat_mul]
    ring
  · ring

/-- 「$\frac{d}{dv}\Lambda_{e^{-2v}}(t)=\arg(1-e^{-2v+2it})$」（$v>0$）。 -/
theorem hasDerivAt_lobachevskyRho_exp {t v : ℝ} (ht0 : 0 < t) (htπ : t < π) (hv : 0 < v) :
    HasDerivAt (fun v => lobachevskyRho (Real.exp (-2 * v)) t)
      (Complex.arg (1 - Complex.exp (-2 * v + 2 * t * Complex.I))) v := by
  have hgeo : Summable fun n : ℕ => 2 * Real.exp (-v) ^ (n + 1) := by
    have h1 : Real.exp (-v) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have := (summable_geometric_of_lt_one (Real.exp_pos _).le h1).mul_left (2 * Real.exp (-v))
    convert this using 2 with n; ring
  have hv' : v ∈ Ioi (v / 2) := by simp only [Set.mem_Ioi]; linarith
  have h0 : Summable fun n => s3c_term t n v := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) ?_ ?_
    · exact_mod_cast (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    · intro n; rw [Real.norm_eq_abs]; exact s3c_abs_term_le t n hv.le
  have hd := hasDerivAt_tsum_of_isPreconnected hgeo isOpen_Ioi isPreconnected_Ioi
    (fun n y _ => s3c_hasDerivAt_term t n y)
    (fun n y hy => by rw [Real.norm_eq_abs]; exact s3c_abs_termDeriv_le t n hy) hv' h0 hv'
  have hsum := (s3c_hasSum_termDeriv (t := t) hv).tsum_eq
  have := hd.const_mul (1 / 2)
  rw [hsum] at this
  show HasDerivAt (fun y => 1 / 2 * ∑' n, s3c_term t n y) _ v
  convert this using 1
  ring

/-- $v\mapsto\Lambda_{e^{-2v}}(t)$ 在 $[0,\infty)$ 上连续（控制级数 $1/(2(n+1)^2)$）。 -/
theorem s3c_continuousOn_lobachevskyRho_exp (t : ℝ) :
    ContinuousOn (fun v => lobachevskyRho (Real.exp (-2 * v)) t) (Ici 0) := by
  show ContinuousOn (fun y => 1 / 2 * ∑' n, s3c_term t n y) (Ici 0)
  refine continuousOn_const.mul (continuousOn_tsum (u := fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2)
    (fun n => ?_) ?_ (fun n y hy => ?_))
  · exact (s3c_continuous_term t n).continuousOn
  · exact_mod_cast (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  · rw [Real.norm_eq_abs]; exact s3c_abs_term_le t n hy

/-- 「（$v=0$ 处取右极限）」：在 $v=0$ 处取右导数。 -/
theorem hasDerivWithinAt_lobachevskyRho_exp_zero {t : ℝ} (ht0 : 0 < t) (htπ : t < π) :
    HasDerivWithinAt (fun v => lobachevskyRho (Real.exp (-2 * v)) t)
      (Complex.arg (1 - Complex.exp (2 * t * Complex.I))) (Ici 0) 0 := by
  set f := fun v => lobachevskyRho (Real.exp (-2 * v)) t with hf
  have hder : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f
      (Complex.arg (1 - Complex.exp (-2 * x + 2 * t * Complex.I))) x :=
    fun x hx => hasDerivAt_lobachevskyRho_exp ht0 htπ hx
  have hdiff : DifferentiableOn ℝ f (Ioi 0) :=
    fun x hx => (hder x hx).differentiableAt.differentiableWithinAt
  have hcont : ContinuousWithinAt f (Ioi 0) 0 :=
    ((s3c_continuousOn_lobachevskyRho_exp t) 0 (Set.mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self
  have hslit : 1 - Complex.exp (-2 * ((0 : ℝ) : ℂ) + 2 * t * Complex.I) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (s3c_one_sub_exp_re_pos ht0 htπ le_rfl))
  have hargc : ContinuousAt
      (fun x : ℝ => Complex.arg (1 - Complex.exp (-2 * x + 2 * t * Complex.I))) 0 := by
    exact (Complex.continuousAt_arg hslit).comp
      (f := fun x : ℝ => 1 - Complex.exp (-2 * (x : ℂ) + 2 * t * Complex.I)) (by fun_prop)
  have hlim : Filter.Tendsto (fun x => deriv f x) (nhdsWithin 0 (Ioi 0))
      (nhds (Complex.arg (1 - Complex.exp (2 * t * Complex.I)))) := by
    have h0 : Complex.arg (1 - Complex.exp (2 * t * Complex.I)) =
        Complex.arg (1 - Complex.exp (-2 * ((0 : ℝ) : ℂ) + 2 * t * Complex.I)) := by simp
    rw [h0]
    refine (hargc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ((hder x hx).deriv).symm
  exact hasDerivWithinAt_Ici_of_tendsto_deriv hdiff hcont self_mem_nhdsWithin hlim

theorem s3c_arg_sin_lt_pi {t v : ℝ} (ht0 : 0 < t) (htπ : t < π) (hv : 0 ≤ v) :
    Complex.arg (Complex.sin (t + v * Complex.I)) < π := by
  rw [arg_sin_eq ht0 htπ hv]
  have hre := s3c_one_sub_exp_re_pos ht0 htπ hv
  have := Complex.abs_arg_lt_pi_div_two_iff.mpr
    (Or.inl hre : 0 < (1 - Complex.exp (-2 * v + 2 * t * Complex.I)).re ∨ _)
  linarith [abs_lt.mp this]

/-- 虚部为负的角：$\arg\sin(s-iv)=-\arg\sin(s+iv)$。 -/
theorem s3c_arg_sin_sub {s v : ℝ} (hs0 : 0 < s) (hsπ : s < π) (hv : 0 ≤ v) :
    Complex.arg (Complex.sin ((s : ℂ) - v * Complex.I)) =
      -Complex.arg (Complex.sin (s + v * Complex.I)) := by
  have hconj : (s : ℂ) - v * Complex.I = (starRingEnd ℂ) ((s : ℂ) + v * Complex.I) := by
    simp [Complex.conj_ofReal, sub_eq_add_neg]
  rw [hconj, Complex.sin_conj, Complex.arg_conj]
  simp [(s3c_arg_sin_lt_pi hs0 hsπ hv).ne]

/-- 「$F_0$ 分子各角虚部为负、分母各角虚部为正，故 $-\operatorname{Im}F_0(x+iv)$ 等于八个正虚部正弦的辐角之和」
（$v\ge0$）。 -/
theorem neg_im_fZero_eq_sum_arg {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hhε : h < ε / 8) {r : ℕ}
    {c : Fin 6 → ℕ} {P Q : ℕ} (hrun : IsMaxRun ε h r c P Q) {x : ℝ} (hx : x ∈ segI h P Q) {v : ℝ}
    (hv : 0 ≤ v) :
    -(fZero h c P (x + v * Complex.I)).im =
      Complex.arg (Complex.sin ((segY h c P x 3 - 2 * h : ℝ) + v * Complex.I)) +
        ∑ j : Fin 3, Complex.arg (Complex.sin ((segY h c P x j.castSucc : ℝ) + v * Complex.I)) +
        ∑ i, Complex.arg (Complex.sin ((segX h c P x i + h : ℝ) + v * Complex.I)) := by
  obtain ⟨hA, hB, hC⟩ := sin_arg_re_mem hε hh hhε hrun hx
  have hpos : ∀ {s : ℝ}, s ∈ Icc (ε / 2) (π - ε / 2) → 0 < s ∧ s < π :=
    fun hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have eA : (foldY h c P 3 - 2 * h - ((x : ℂ) + v * Complex.I - h * P) : ℂ) =
      ((segY h c P x 3 - 2 * h : ℝ) : ℂ) - v * Complex.I := by
    unfold segY; push_cast; ring
  have eB : ∀ j : Fin 3, (foldY h c P j.castSucc - ((x : ℂ) + v * Complex.I - h * P) : ℂ) =
      ((segY h c P x j.castSucc : ℝ) : ℂ) - v * Complex.I := by
    intro j; unfold segY; push_cast; ring
  have eC : ∀ i, (foldX h c P i + h + ((x : ℂ) + v * Complex.I - h * P) : ℂ) =
      ((segX h c P x i + h : ℝ) : ℂ) + v * Complex.I := by
    intro i; unfold segX; push_cast; ring
  unfold fZero
  simp only [eA, eB, eC, Complex.sub_im, Complex.add_im, Complex.im_sum, Complex.log_im]
  rw [s3c_arg_sin_sub (hpos hA).1 (hpos hA).2 hv]
  have hB' : ∀ j : Fin 3, Complex.arg (Complex.sin (((segY h c P x j.castSucc : ℝ) : ℂ) -
      v * Complex.I)) = -Complex.arg (Complex.sin ((segY h c P x j.castSucc : ℝ) + v * Complex.I)) :=
    fun j => s3c_arg_sin_sub (hpos (hB j)).1 (hpos (hB j)).2 hv
  simp only [hB', Finset.sum_neg_distrib]
  ring

theorem s3c_sin_ne_zero {t v : ℝ} (ht0 : 0 < t) (htπ : t < π) (hv : 0 ≤ v) :
    Complex.sin (t + v * Complex.I) ≠ 0 := by
  rw [s3c_sin_eq_mul]
  have hre := s3c_one_sub_exp_re_pos ht0 htπ hv
  have hw0 : 1 - Complex.exp (-2 * v + 2 * t * Complex.I) ≠ 0 :=
    fun h => by rw [h, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  refine mul_ne_zero (mul_ne_zero ?_ (Complex.exp_ne_zero _)) hw0
  exact_mod_cast (by positivity : Real.exp v / 2 ≠ 0)

theorem s3c_sin_ge_sin {δ θ : ℝ} (hδ : 0 < δ) (hθ : θ ∈ Icc δ (π - δ)) :
    Real.sin δ ≤ Real.sin θ := by
  rcases le_or_gt θ (π / 2) with h | h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h hθ.1
  · rw [← Real.sin_pi_sub θ]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
      (by linarith [hθ.2])

/-- 由 $|\cot(\theta+iv)|^2$ 的公式：$\theta\mapsto\arg\sin(\theta+iv)$ 在 $[\delta,\pi-\delta]$ 上以
$1/\sin\delta$ 为 Lipschitz 常数（$v\ge0$）。 -/
theorem s3c_arg_sin_lip {δ v a b : ℝ} (hδ : 0 < δ) (hv : 0 ≤ v) (ha : a ∈ Icc δ (π - δ))
    (hb : b ∈ Icc δ (π - δ)) :
    |Complex.arg (Complex.sin (b + v * Complex.I)) - Complex.arg (Complex.sin (a + v * Complex.I))| ≤
      1 / Real.sin δ * |b - a| := by
  have hmem : ∀ θ ∈ Icc δ (π - δ), 0 < θ ∧ θ < π :=
    fun θ hθ => ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hsδ : 0 < Real.sin δ := by
    obtain ⟨h0, hπ⟩ := hmem a ha
    exact Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [ha.1, ha.2])
  set f : ℝ → ℂ := fun θ => Complex.log (Complex.sin (θ + v * Complex.I)) with hf
  have hder : ∀ θ ∈ Icc δ (π - δ), HasDerivWithinAt f (Complex.cot (θ + v * Complex.I))
      (Icc δ (π - δ)) θ := by
    intro θ hθ
    obtain ⟨h0, hπ⟩ := hmem θ hθ
    have hs : HasDerivAt (fun y : ℝ => Complex.sin (y + v * Complex.I))
        (Complex.cos (θ + v * Complex.I)) θ := by
      have := (Complex.hasDerivAt_sin ((θ : ℂ) + v * Complex.I)).comp (θ : ℂ)
        ((hasDerivAt_id (θ : ℂ)).add_const (v * Complex.I))
      simpa using this.comp_ofReal
    have hslit : Complex.sin (θ + v * Complex.I) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff_arg.mpr ⟨(s3c_arg_sin_lt_pi h0 hπ hv).ne, s3c_sin_ne_zero h0 hπ hv⟩
    have := hs.clog_real hslit
    rw [Complex.cot_eq_cos_div_sin]
    exact this.hasDerivWithinAt
  have hbound : ∀ θ ∈ Icc δ (π - δ), ‖Complex.cot (θ + v * Complex.I)‖ ≤ 1 / Real.sin δ := by
    intro θ hθ
    obtain ⟨h0, hπ⟩ := hmem θ hθ
    have hsθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 hπ
    have hle : Real.sin δ ≤ Real.sin θ := s3c_sin_ge_sin hδ hθ
    have hsh := sq_nonneg (Real.sinh v)
    have hne : Real.sin θ ^ 2 + Real.sinh v ^ 2 ≠ 0 := by positivity
    have hsq := norm_cot_sq θ v hne
    have hcs := Real.sin_sq_add_cos_sq θ
    have h1 : ‖Complex.cot (θ + v * Complex.I)‖ ^ 2 ≤ (1 / Real.sin θ) ^ 2 := by
      rw [hsq, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (Real.sin θ), sq_nonneg (Real.cos θ),
        mul_nonneg (sq_nonneg (Real.sin θ)) (sq_nonneg (Real.cos θ))]
    have h2 : ‖Complex.cot (θ + v * Complex.I)‖ ≤ 1 / Real.sin θ :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h1
    calc _ ≤ 1 / Real.sin θ := h2
      _ ≤ 1 / Real.sin δ := one_div_le_one_div_of_le hsδ hle
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound (convex_Icc _ _) ha hb
  have him : Complex.arg (Complex.sin (b + v * Complex.I)) - Complex.arg (Complex.sin (a + v * Complex.I)) =
      (f b - f a).im := by
    simp [hf, Complex.log_im]
  rw [him, Real.norm_eq_abs] at *
  exact (Complex.abs_im_le_norm _).trans hmvt

/-- 恢复移位角的误差：$\theta\mapsto\arg(1-e^{-2v+2i\theta})$ 在 $[\delta,\pi-\delta]$ 上以 $1/\sin\delta+1$
为 Lipschitz 常数（由 `arg_sin_eq` 化成 $\arg\sin(\theta+iv)$）。 -/
theorem s3c_arg_one_sub_exp_lip {δ v a b : ℝ} (hδ : 0 < δ) (hv : 0 ≤ v) (ha : a ∈ Icc δ (π - δ))
    (hb : b ∈ Icc δ (π - δ)) :
    |Complex.arg (1 - Complex.exp (-2 * v + 2 * b * Complex.I)) -
        Complex.arg (1 - Complex.exp (-2 * v + 2 * a * Complex.I))| ≤
      (1 / Real.sin δ + 1) * |b - a| := by
  have ha' := arg_sin_eq (by linarith [ha.1] : 0 < a) (by linarith [ha.2]) hv
  have hb' := arg_sin_eq (by linarith [hb.1] : 0 < b) (by linarith [hb.2]) hv
  have hl := s3c_arg_sin_lip hδ hv ha hb
  have heq : Complex.arg (1 - Complex.exp (-2 * v + 2 * b * Complex.I)) -
      Complex.arg (1 - Complex.exp (-2 * v + 2 * a * Complex.I)) =
      (Complex.arg (Complex.sin (b + v * Complex.I)) - Complex.arg (Complex.sin (a + v * Complex.I))) +
        (b - a) := by
    rw [ha', hb']; ring
  rw [heq, add_mul, one_mul]
  exact (abs_add_le _ _).trans (add_le_add hl le_rfl)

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
  set K := 1 / Real.sin (ε / 2) + 1 with hK
  refine ⟨2 + 6 * K, fun h r c P Q hh hhε hrun x hx v hv _ => ?_⟩
  have hε2 : 0 < ε / 2 := by linarith
  obtain ⟨hA, hB, hC⟩ := sin_arg_re_mem hε hh hhε hrun hx
  obtain ⟨hX, hY⟩ := seg_angles_far hε hh hhε hrun hx
  have hfar : ∀ θ : ℝ, ε - h / 2 ≤ θ → θ ≤ π - (ε - h / 2) → θ ∈ Icc (ε / 2) (π - ε / 2) :=
    fun θ h1 h2 => ⟨by linarith, by linarith⟩
  have hpos : ∀ θ ∈ Icc (ε / 2) (π - ε / 2), 0 < θ ∧ θ < π :=
    fun θ hθ => ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hXm : ∀ i, segX h c P x i ∈ Icc (ε / 2) (π - ε / 2) := fun i => hfar _ (hX i).1 (hX i).2
  have hYm : ∀ j, segY h c P x j ∈ Icc (ε / 2) (π - ε / 2) := fun j => hfar _ (hY j).1 (hY j).2
  -- 八个移位角的辐角（式 (3.3) 前一句的两步）
  have hsum := neg_im_fZero_eq_sum_arg hε hh hhε hrun hx hv
  have eA := arg_sin_eq (hpos _ hA).1 (hpos _ hA).2 hv
  have eB : ∀ j : Fin 3, _ := fun j => arg_sin_eq (hpos _ (hB j)).1 (hpos _ (hB j)).2 hv
  have eC : ∀ i, _ := fun i => arg_sin_eq (hpos _ (hC i)).1 (hpos _ (hC i)).2 hv
  have hS := totalAngle_seg hrun x
  unfold totalAngle at hS
  -- 恢复移位角的误差
  have lA := s3c_arg_one_sub_exp_lip hε2 hv (hYm 3) hA
  have lC : ∀ i, _ := fun i => s3c_arg_one_sub_exp_lip hε2 hv (hXm i) (hC i)
  have lA' : |Complex.arg (1 - Complex.exp (-2 * v + 2 * ((segY h c P x 3 - 2 * h : ℝ) : ℂ) * Complex.I)) -
      Complex.arg (1 - Complex.exp (-2 * v + 2 * segY h c P x 3 * Complex.I))| ≤ K * (2 * h) := by
    have e : segY h c P x 3 - 2 * h - segY h c P x 3 = -(2 * h) := by ring
    rw [e, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * h)] at lA; exact lA
  have lC' : ∀ i, |Complex.arg (1 - Complex.exp (-2 * v + 2 * ((segX h c P x i + h : ℝ) : ℂ) * Complex.I)) -
      Complex.arg (1 - Complex.exp (-2 * v + 2 * segX h c P x i * Complex.I))| ≤ K * h := by
    intro i
    have := lC i
    have e : segX h c P x i + h - segX h c P x i = h := by ring
    rw [e, abs_of_pos hh] at this; exact this
  have hc2 : Fin.castSucc (2 : Fin 3) = (2 : Fin 4) := rfl
  rw [hsum, eA]
  simp only [eB, eC, Fin.sum_univ_four, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one, hc2]
    at hS ⊢
  have l0 := abs_le.mp (lC' 0)
  have l1 := abs_le.mp (lC' 1)
  have l2 := abs_le.mp (lC' 2)
  have l3 := abs_le.mp (lC' 3)
  have l4 := abs_le.mp lA'
  rw [abs_le]
  constructor
  · linarith
  · linarith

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
