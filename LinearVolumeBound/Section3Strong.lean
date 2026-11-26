module

public import LinearVolumeBound.RacahSum
public import LinearVolumeBound.Proposition41
public import LinearVolumeBound.AbelPlana
public import LinearVolumeBound.RectContour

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

/-- 段区间 $I$ 中两点之间的闭区间仍在 $I$ 中。 -/
theorem s3d_segI_uIcc {h : ℝ} {P Q : ℕ} {a b : ℝ} (ha : a ∈ segI h P Q) (hb : b ∈ segI h P Q) :
    Set.uIcc a b ⊆ segI h P Q :=
  (Set.ordConnected_Icc).uIcc_subset ha hb

/-- 段起点 $hP$ 在 $I$ 中。 -/
theorem s3d_hP_mem_segI {ε h : ℝ} (hh : 0 < h) {r : ℕ} {c : Fin 6 → ℕ} {P Q : ℕ}
    (hrun : IsMaxRun ε h r c P Q) : h * P ∈ segI h P Q := by
  have hPQ : (P : ℝ) ≤ Q := by exact_mod_cast hrun.1
  constructor <;> nlinarith

/-- 段内格点 $hk$（$P\le k\le Q$）在 $I$ 中。 -/
theorem s3d_hk_mem_segI {h : ℝ} (hh : 0 < h) {P Q k : ℕ} (hPk : P ≤ k) (hkQ : k ≤ Q) :
    h * k ∈ segI h P Q := by
  have h1 : (P : ℝ) ≤ k := by exact_mod_cast hPk
  have h2 : (k : ℝ) ≤ Q := by exact_mod_cast hkQ
  constructor <;> nlinarith

/-- $I$ 中每一点到某个段内格点 $hk$ 的距离不超过 $h/2$。 -/
theorem s3d_exists_near_lattice {h : ℝ} (hh : 0 < h) {P Q : ℕ} (hPQ : P ≤ Q) {x : ℝ}
    (hx : x ∈ segI h P Q) :
    ∃ k : ℕ, P ≤ k ∧ k ≤ Q ∧ |x - h * k| ≤ h / 2 := by
  obtain ⟨h1, h2⟩ := hx
  by_cases hxP : x ≤ h * P
  · refine ⟨P, le_rfl, hPQ, ?_⟩
    rw [abs_of_nonpos (by linarith)]; linarith
  · replace hxP := not_le.mp hxP
    set y := x / h with hy
    have hxy : x = h * y := by rw [hy]; field_simp
    have hyP : (P : ℝ) < y := by
      rw [hxy] at hxP; exact lt_of_mul_lt_mul_left hxP hh.le
    have hyQ : y ≤ Q + 1 / 2 := by
      rw [hxy] at h2; exact le_of_mul_le_mul_left h2 hh
    set m := ⌈y - 1 / 2⌉ with hm
    have hm1 : y - 1 / 2 ≤ m := Int.le_ceil _
    have hm2 : (m : ℝ) < y + 1 / 2 := by have := Int.ceil_lt_add_one (y - 1 / 2); linarith
    have hPm : (P : ℤ) ≤ m := by
      have : (P : ℝ) < m + 1 := by linarith
      have : (P : ℤ) < m + 1 := by exact_mod_cast this
      omega
    have hmQ : m ≤ (Q : ℤ) := by
      have : (m : ℝ) < Q + 1 := by linarith
      have : m < (Q : ℤ) + 1 := by exact_mod_cast this
      omega
    have hm0 : 0 ≤ m := le_trans (by positivity) hPm
    have hk : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hm0]
    refine ⟨m.toNat, by omega, by omega, ?_⟩
    rw [hk, hxy, ← mul_sub, abs_mul, abs_of_pos hh]
    have : |y - m| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith

/-- $w\in[\varepsilon/2,\pi-\varepsilon/2]$ 时 $|\log|2\sin w||\le\log2+|\log(2\sin(\varepsilon/2))|$，即 $\Lambda'$ 在这一区间上有界。 -/
theorem s3d_abs_log_two_sin_le {ε w : ℝ} (hε : 0 < ε) (hw : w ∈ Icc (ε / 2) (π - ε / 2)) :
    abs (Real.log |2 * Real.sin w|) ≤ Real.log 2 + |Real.log (2 * Real.sin (ε / 2))| := by
  obtain ⟨h1, h2⟩ := hw
  have hπ := Real.pi_pos
  have hs0 : 0 < Real.sin (ε / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsw : Real.sin (ε / 2) ≤ Real.sin w := by
    rcases le_total w (π / 2) with hw' | hw'
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hw' h1
    · rw [← Real.sin_pi_sub w]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hw1 : Real.sin w ≤ 1 := Real.sin_le_one w
  have hpos : 0 < 2 * Real.sin w := by linarith
  rw [abs_of_pos hpos, abs_le]
  constructor
  · have := Real.log_le_log (by positivity) (by linarith : 2 * Real.sin (ε / 2) ≤ 2 * Real.sin w)
    have := neg_abs_le (Real.log (2 * Real.sin (ε / 2)))
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  · have := Real.log_le_log hpos (by linarith : 2 * Real.sin w ≤ 2)
    linarith [abs_nonneg (Real.log (2 * Real.sin (ε / 2)))]

/-- $\Lambda$ 在 $[\varepsilon/2,\pi-\varepsilon/2]$ 上满足 Lipschitz 条件（由 `lobachevsky_sub` 与 `s3d_abs_log_two_sin_le`）。 -/
theorem s3d_abs_lobachevsky_sub_le {ε a b : ℝ} (hε : 0 < ε) (ha : a ∈ Icc (ε / 2) (π - ε / 2))
    (hb : b ∈ Icc (ε / 2) (π - ε / 2)) :
    |lobachevsky a - lobachevsky b| ≤
      (Real.log 2 + |Real.log (2 * Real.sin (ε / 2))|) * |a - b| := by
  rw [lobachevsky_sub b a, abs_neg]
  have hsub : Set.uIcc b a ⊆ Icc (ε / 2) (π - ε / 2) := Set.ordConnected_Icc.uIcc_subset hb ha
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := b) (b := a)
    (f := fun w => Real.log |2 * Real.sin w|)
    (fun w hw => s3d_abs_log_two_sin_le hε (hsub (Set.uIoc_subset_uIcc hw)))
  rwa [Real.norm_eq_abs] at this

/-- 「各角远离奇点、交叉角和不变」：沿线性延拓，$\Phi$ 在 $I$ 的两点之间变化不超过 $8L|x-x'|$，$L$ 是 $\Lambda$ 在 $[\varepsilon/2,\pi-\varepsilon/2]$ 上的 Lipschitz 常数。 -/
theorem s3d_octaPhi_seg_sub_le {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hhε : h < ε / 8) {r : ℕ}
    {c : Fin 6 → ℕ} {P Q : ℕ} (hrun : IsMaxRun ε h r c P Q) {x x' : ℝ} (hx : x ∈ segI h P Q)
    (hx' : x' ∈ segI h P Q) :
    |octaPhi (segX h c P x) (segY h c P x) - octaPhi (segX h c P x') (segY h c P x')| ≤
      8 * (Real.log 2 + |Real.log (2 * Real.sin (ε / 2))|) * |x - x'| := by
  set L := Real.log 2 + |Real.log (2 * Real.sin (ε / 2))| with hL
  have hmem : ∀ t ∈ segI h P Q, (∀ i, segX h c P t i ∈ Icc (ε / 2) (π - ε / 2)) ∧
      (∀ j, segY h c P t j ∈ Icc (ε / 2) (π - ε / 2)) := by
    intro t ht
    obtain ⟨hX, hY⟩ := seg_angles_far hε hh hhε hrun ht
    exact ⟨fun i => ⟨by linarith [(hX i).1], by linarith [(hX i).2]⟩,
      fun j => ⟨by linarith [(hY j).1], by linarith [(hY j).2]⟩⟩
  obtain ⟨hX, hY⟩ := hmem x hx
  obtain ⟨hX', hY'⟩ := hmem x' hx'
  have hcross : ∀ i j, segX h c P x i + segY h c P x j = segX h c P x' i + segY h c P x' j := by
    intro i j; unfold segX segY; ring
  have hdx : ∀ i, |segX h c P x i - segX h c P x' i| = |x - x'| := by
    intro i; unfold segX; congr 1; ring
  have hdy : ∀ j, |segY h c P x j - segY h c P x' j| = |x - x'| := by
    intro j; unfold segY; rw [← abs_neg]; congr 1; ring
  have e : octaPhi (segX h c P x) (segY h c P x) - octaPhi (segX h c P x') (segY h c P x') =
      ∑ i, (lobachevsky (segX h c P x i) - lobachevsky (segX h c P x' i)) +
        ∑ j, (lobachevsky (segY h c P x j) - lobachevsky (segY h c P x' j)) := by
    unfold octaPhi
    simp only [hcross, Finset.sum_sub_distrib]
    ring
  rw [e]
  have b1 : |∑ i, (lobachevsky (segX h c P x i) - lobachevsky (segX h c P x' i))| ≤
      4 * (L * |x - x'|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |lobachevsky (segX h c P x i) - lobachevsky (segX h c P x' i)|
        ≤ ∑ _i : Fin 4, L * |x - x'| := Finset.sum_le_sum fun i _ => by
          rw [← hdx i]; exact s3d_abs_lobachevsky_sub_le hε (hX i) (hX' i)
      _ = 4 * (L * |x - x'|) := by simp
  have b2 : |∑ j, (lobachevsky (segY h c P x j) - lobachevsky (segY h c P x' j))| ≤
      4 * (L * |x - x'|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |lobachevsky (segY h c P x j) - lobachevsky (segY h c P x' j)|
        ≤ ∑ _j : Fin 4, L * |x - x'| := Finset.sum_le_sum fun j _ => by
          rw [← hdy j]; exact s3d_abs_lobachevsky_sub_le hε (hY j) (hY' j)
      _ = 4 * (L * |x - x'|) := by simp
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ 4 * (L * |x - x'|) + 4 * (L * |x - x'|) := add_le_add b1 b2
    _ = 8 * L * |x - x'| := by ring

/-- $t_P\ne0$ 时 $\log|p(z)|=\log|t_P|+\operatorname{Re}H(z)-\operatorname{Re}H(hP)$。 -/
theorem s3d_log_norm_pFn {h : ℝ} {c : Fin 6 → ℕ} {P : ℕ} (ht : racahTerm h c P ≠ 0) (z : ℂ) :
    Real.log ‖pFn h c P z‖ = Real.log |racahTerm h c P| +
      ((hFn (fZero h c P) h (h * P) z).re - (hFn (fZero h c P) h (h * P) (h * P : ℝ)).re) := by
  unfold pFn
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_abs,
    Real.log_mul (abs_ne_zero.2 ht) (Real.exp_pos _).ne', Real.log_exp, Complex.sub_re]

/-- 实轴上 $H$ 的增量：$I$ 中两点 $x,x'$ 处 $h|H(x)-H(x')|\le B|x-x'|+hB+2hM\varepsilon$，$B$ 是 $F_0$ 在实轴上的界，$M$ 是 $F_0'$ 的界（末项经 `hFn_tail_le`）。 -/
theorem s3d_hFn_real_sub_le {ε h : ℝ} (hh : 0 < h) (hhε : h < ε / 8) {c : Fin 6 → ℕ} {P Q : ℕ}
    {M B : ℝ} (hM0 : 0 ≤ M)
    (hder : ∀ z : ℂ, z.re ∈ segI h P Q → ∃ d, HasDerivAt (fZero h c P) d z ∧ ‖d‖ ≤ M)
    (hB : ∀ t ∈ segI h P Q, ‖fZero h c P (t : ℂ)‖ ≤ B) (hPI : h * P ∈ segI h P Q) {x x' : ℝ}
    (hx : x ∈ segI h P Q) (hx' : x' ∈ segI h P Q) :
    h * ‖hFn (fZero h c P) h (h * P) (x : ℂ) - hFn (fZero h c P) h (h * P) (x' : ℂ)‖ ≤
      B * |x - x'| + h * B + 2 * h * (M * ε) := by
  have hcont : ContinuousOn (fun t : ℝ => fZero h c P (t : ℂ)) (segI h P Q) := by
    intro t ht
    obtain ⟨d, hd, -⟩ := hder t (by simpa using ht)
    exact (ContinuousAt.comp (g := fZero h c P) hd.continuousAt
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hint : ∀ a ∈ segI h P Q, ∀ b ∈ segI h P Q,
      IntervalIntegrable (fun t : ℝ => fZero h c P (t : ℂ)) volume a b :=
    fun a ha b hb => (hcont.mono (s3d_segI_uIcc ha hb)).intervalIntegrable
  have hA : (∫ t in (h * P)..x, fZero h c P t) - ∫ t in (h * P)..x', fZero h c P t =
      ∫ t in x'..x, fZero h c P t :=
    intervalIntegral.integral_interval_sub_left (hint _ hPI _ hx) (hint _ hPI _ hx')
  have hAn : ‖∫ t in x'..x, fZero h c P t‖ ≤ B * |x - x'| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht =>
      hB t (s3d_segI_uIcc hx' hx (Set.uIoc_subset_uIcc ht))
  have hder0 : ∀ (t : ℝ), t ∈ segI h P Q →
      ∀ s : ℝ, ∃ d, HasDerivAt (fZero h c P) d ((t : ℂ) + s * Complex.I) ∧ ‖d‖ ≤ M :=
    fun t ht s => hder _ (by simpa using ht)
  have hT := hFn_tail_le hh (hder0 x hx)
  have hT' := hFn_tail_le hh (hder0 x' hx')
  have hne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  unfold hFn
  simp only [Complex.ofReal_re, Complex.ofReal_im, intervalIntegral.integral_same, mul_zero,
    add_zero]
  set T := Complex.I / h * ∫ w in Ioi (0 : ℝ),
      (fZero h c P ((x : ℂ) + w * Complex.I) - fZero h c P ((x : ℂ) - w * Complex.I)) /
        (Real.exp (2 * π * w / h) - 1) with hTdef
  set T' := Complex.I / h * ∫ w in Ioi (0 : ℝ),
      (fZero h c P ((x' : ℂ) + w * Complex.I) - fZero h c P ((x' : ℂ) - w * Complex.I)) /
        (Real.exp (2 * π * w / h) - 1) with hT'def
  have key : (h : ℂ) * (1 / h * (∫ t in (h * P)..x, fZero h c P t) - fZero h c P x / 2 - T -
      (1 / h * (∫ t in (h * P)..x', fZero h c P t) - fZero h c P x' / 2 - T')) =
      (∫ t in x'..x, fZero h c P t) -
        h * ((fZero h c P x - fZero h c P x') / 2 + (T - T')) := by
    rw [← hA]; field_simp; ring
  have hπ2 : 1 ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
  have hMh : M * h / π ^ 2 ≤ M * ε := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : h ≤ ε * π ^ 2 := by nlinarith
    calc M * h ≤ M * (ε * π ^ 2) := mul_le_mul_of_nonneg_left h1 hM0
      _ = M * ε * π ^ 2 := by ring
  have hF2 : ‖(fZero h c P x - fZero h c P x') / 2‖ ≤ B := by
    rw [norm_div]
    have := norm_sub_le (fZero h c P x) (fZero h c P x')
    have := hB x hx; have := hB x' hx'
    simp only [Complex.norm_ofNat]; linarith
  have hTT : ‖T - T'‖ ≤ 2 * (M * ε) := by
    have := norm_sub_le T T'; linarith
  have hnorm : ∀ w : ℂ, h * ‖w‖ = ‖(h : ℂ) * w‖ := fun w => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
  rw [hnorm, key]
  calc _ ≤ ‖∫ t in x'..x, fZero h c P t‖ +
          ‖(h : ℂ) * ((fZero h c P x - fZero h c P x') / 2 + (T - T'))‖ := norm_sub_le _ _
    _ ≤ B * |x - x'| + h * (B + 2 * (M * ε)) := by
        refine add_le_add hAn ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
        exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hF2 hTT)) hh.le
    _ = B * |x - x'| + h * B + 2 * h * (M * ε) := by ring

/-- $r\ge3$ 时 $\log r\ge1$。 -/
theorem s3d_one_le_log {r : ℕ} (hr3 : 3 ≤ r) : 1 ≤ Real.log r := by
  have hr : (3 : ℝ) ≤ r := by exact_mod_cast hr3
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

/-- 「由于 $F_0$ 在实轴上有界且各角远离奇点、交叉角和不变，式 (3.2) 的估计对整个实区间 $I$ 上的 $p(x)$ 均成立」。
原稿没写中间步骤（见 `docs/证明分析/推断登记.md`）。证明经过 `fZero_real_bounded` 与 `hFn_tail_le`。 -/
theorem pFn_real_estimate (a : ℕ) (ha : 1 ≤ a) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ r : ℕ, Odd r → 3 ≤ r → Nat.Coprime a r → stepH a r < ε / 8 →
      ∀ c : Fin 6 → ℕ, Admissible r c → ∀ P Q : ℕ, IsMaxRun ε (stepH a r) r c P Q →
        ∀ x ∈ segI (stepH a r) P Q,
          |stepH a r * Real.log ‖pFn (stepH a r) c P x‖ -
              octaPhi (segX (stepH a r) c P x) (segY (stepH a r) c P x)| ≤
            C * stepH a r * Real.log r := by
  obtain ⟨C32, hC32⟩ := log_racahTerm_estimate_reduced a ha
  obtain ⟨M, hM0, hM⟩ := fZero_deriv_bounded hε
  obtain ⟨B, hB⟩ := fZero_real_bounded hε
  set L := Real.log 2 + |Real.log (2 * Real.sin (ε / 2))| with hL
  refine ⟨|C32| + 4 * |L| + 2 * |B| + 2 * M * ε, ?_⟩
  intro r hr hr3 hcop hhε c hc P Q hrun x hx
  have hh : 0 < stepH a r := s3a_stepH_pos ha hr3
  set h := stepH a r with hhdef
  clear_value h
  obtain ⟨k, hPk, hkQ, hxk⟩ := s3d_exists_near_lattice hh hrun.1 hx
  have hk0 : kMin c ≤ k := hrun.2.1.trans hPk
  have hk1 : k ≤ kMax r c := hkQ.trans hrun.2.2.1
  have hkI := s3d_hk_mem_segI hh hPk hkQ
  have htP : racahTerm h c P ≠ 0 := by
    have := racahTerm_ne_zero ha hr hr3 hcop hc hrun.2.1 (hrun.1.trans hrun.2.2.1)
    rwa [← hhdef] at this
  have hlogk : Real.log ‖pFn h c P (h * k : ℝ)‖ = Real.log |racahTerm h c k| := by
    have := pFn_lattice ha hε hr hr3 hcop (hhdef ▸ hhε) hc (hhdef ▸ hrun) hPk hkQ
    rw [← hhdef] at this
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_abs]
  have e1 := s3d_log_norm_pFn htP (x : ℂ)
  have e2 := s3d_log_norm_pFn htP ((h * k : ℝ) : ℂ)
  have h32 : abs (h * Real.log |racahTerm h c k| - octaPhi (foldX h c k) (foldY h c k)) ≤
      C32 * h * Real.log r := by
    have := hC32 r hr hr3 hcop c hc k hk0 hk1
    rw [← hhdef] at this
    exact this
  have hseg := seg_lattice hε hh hhε hrun hPk hkQ
  have hphi := s3d_octaPhi_seg_sub_le hε hh hhε hrun hx hkI
  rw [hseg.1, hseg.2] at hphi
  have hH := s3d_hFn_real_sub_le hh hhε hM0 (hM h r c P Q hh hhε hrun) (hB h r c P Q hh hhε hrun)
    (s3d_hP_mem_segI hh hrun) hx hkI
  have hre : |(hFn (fZero h c P) h (h * P) (x : ℂ)).re -
      (hFn (fZero h c P) h (h * P) ((h * k : ℝ) : ℂ)).re| ≤
      ‖hFn (fZero h c P) h (h * P) (x : ℂ) - hFn (fZero h c P) h (h * P) ((h * k : ℝ) : ℂ)‖ := by
    rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have hlog1 : 1 ≤ Real.log r := s3d_one_le_log hr3
  have hB0 : B * |x - h * k| ≤ |B| * (h / 2) := by
    have h1 := mul_nonneg (sub_nonneg.2 (le_abs_self B)) (abs_nonneg (x - h * k))
    have h2 := mul_nonneg (abs_nonneg B) (sub_nonneg.2 hxk)
    nlinarith
  have hL0 : 8 * L * |x - h * k| ≤ 4 * |L| * h := by
    calc 8 * L * |x - h * k| ≤ 8 * |L| * |x - h * k| := by
          have := le_abs_self L
          have := abs_nonneg (x - h * k)
          nlinarith
      _ ≤ 8 * |L| * (h / 2) := by
          exact mul_le_mul_of_nonneg_left hxk (by positivity)
      _ = 4 * |L| * h := by ring
  have hdecomp : h * Real.log ‖pFn h c P x‖ - octaPhi (segX h c P x) (segY h c P x) =
      (h * Real.log |racahTerm h c k| - octaPhi (foldX h c k) (foldY h c k)) +
        (octaPhi (foldX h c k) (foldY h c k) - octaPhi (segX h c P x) (segY h c P x)) +
        h * ((hFn (fZero h c P) h (h * P) (x : ℂ)).re -
          (hFn (fZero h c P) h (h * P) ((h * k : ℝ) : ℂ)).re) := by
    rw [e1, ← hlogk, e2]; ring
  rw [hdecomp]
  have hC32' : C32 * h * Real.log r ≤ |C32| * h * Real.log r :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hh.le) (by linarith)
  have hK0 : 0 ≤ 4 * |L| + 2 * |B| + 2 * M * ε := by
    have := abs_nonneg L; have := abs_nonneg B
    have := mul_nonneg (mul_nonneg zero_le_two hM0) hε.le
    linarith
  have hrest : h * (4 * |L| + 2 * |B| + 2 * M * ε) ≤
      h * (4 * |L| + 2 * |B| + 2 * M * ε) * Real.log r :=
    le_mul_of_one_le_right (mul_nonneg hh.le hK0) hlog1
  calc _ ≤ abs (h * Real.log |racahTerm h c k| - octaPhi (foldX h c k) (foldY h c k)) +
          |octaPhi (foldX h c k) (foldY h c k) - octaPhi (segX h c P x) (segY h c P x)| +
          |h * ((hFn (fZero h c P) h (h * P) (x : ℂ)).re -
            (hFn (fZero h c P) h (h * P) ((h * k : ℝ) : ℂ)).re)| := abs_add_three _ _ _
    _ ≤ |C32| * h * Real.log r + 4 * |L| * h + (|B| * (h / 2) + h * B + 2 * h * (M * ε)) := by
        refine add_le_add (add_le_add (h32.trans hC32') ?_) ?_
        · rw [abs_sub_comm]; exact hphi.trans hL0
        · rw [abs_mul, abs_of_pos hh]
          exact (mul_le_mul_of_nonneg_left hre hh.le).trans (hH.trans (by linarith))
    _ ≤ (|C32| + 4 * |L| + 2 * |B| + 2 * M * ε) * h * Real.log r := by
        have := le_abs_self B
        have hBh : h * B ≤ h * |B| := mul_le_mul_of_nonneg_left (le_abs_self B) hh.le
        have expand : (|C32| + 4 * |L| + 2 * |B| + 2 * M * ε) * h * Real.log r =
            |C32| * h * Real.log r + h * (4 * |L| + 2 * |B| + 2 * M * ε) * Real.log r := by ring
        have expand2 : h * (4 * |L| + 2 * |B| + 2 * M * ε) =
            4 * |L| * h + 2 * (h * |B|) + 2 * h * (M * ε) := by ring
        have hB2 : 0 ≤ h * |B| := mul_nonneg hh.le (abs_nonneg B)
        rw [expand]
        linarith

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

/-- $\operatorname{Re}\sin u=\sin(\operatorname{Re}u)\cosh(\operatorname{Im}u)$。 -/
theorem s3d_sin_re (u : ℂ) : (Complex.sin u).re = Real.sin u.re * Real.cosh u.im := by
  rw [Complex.sin_eq]
  simp [← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sinh]

/-- 自变量实部在 $(0,\pi)$ 内时 $\log\sin\bar u=\overline{\log\sin u}$：此时 $\operatorname{Re}\sin u>0$，主值对数与共轭交换。 -/
theorem s3d_log_sin_conj {u v : ℂ} (hv : v = (starRingEnd ℂ) u) (h0 : 0 < u.re) (h1 : u.re < π) :
    Complex.log (Complex.sin v) = (starRingEnd ℂ) (Complex.log (Complex.sin u)) := by
  rw [hv, Complex.sin_conj, Complex.log_conj]
  have hre : 0 < (Complex.sin u).re := by
    rw [s3d_sin_re]
    exact mul_pos (Real.sin_pos_of_pos_of_lt_pi h0 h1) (Real.cosh_pos _)
  exact (Complex.arg_lt_pi_iff.mpr (Or.inl hre.le)).ne

/-- $F_0(\bar w)=\overline{F_0(w)}$（$\operatorname{Re}w\in I$）：八个自变量的实部在 $(0,\pi)$ 内（`sin_arg_re_mem`）。 -/
theorem s3d_fZero_conj {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hhε : h < ε / 8) {r : ℕ}
    {c : Fin 6 → ℕ} {P Q : ℕ} (hrun : IsMaxRun ε h r c P Q) {w : ℂ} (hw : w.re ∈ segI h P Q) :
    fZero h c P ((starRingEnd ℂ) w) = (starRingEnd ℂ) (fZero h c P w) := by
  obtain ⟨hY3, hY, hX⟩ := sin_arg_re_mem hε hh hhε hrun hw
  unfold fZero
  rw [map_sub, map_add, map_sum, map_sum]
  refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_))
    (Finset.sum_congr rfl fun i _ => ?_)
  · have := hY3; unfold segY at this
    refine s3d_log_sin_conj (by simp [map_ofNat]) ?_ ?_ <;> simp <;> linarith [this.1, this.2]
  · have := hY j; unfold segY at this
    refine s3d_log_sin_conj (by simp) ?_ ?_ <;> simp <;> linarith [this.1, this.2]
  · have := hX i; unfold segX at this
    refine s3d_log_sin_conj (by simp) ?_ ?_ <;> simp <;> linarith [this.1, this.2]

/-- 「下半平面由共轭对称性给出」：$H(\bar z)=\overline{H(z)}$。 -/
theorem hFn_conj {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hhε : h < ε / 8) {r : ℕ}
    {c : Fin 6 → ℕ} {P Q : ℕ} (hrun : IsMaxRun ε h r c P Q) {z : ℂ} (hz : z.re ∈ segI h P Q) :
    hFn (fZero h c P) h (h * P) ((starRingEnd ℂ) z) =
      (starRingEnd ℂ) (hFn (fZero h c P) h (h * P) z) := by
  have hF : ∀ w : ℂ, w.re ∈ segI h P Q →
      fZero h c P ((starRingEnd ℂ) w) = (starRingEnd ℂ) (fZero h c P w) :=
    fun w hw => s3d_fZero_conj hε hh hhε hrun hw
  have hsub := s3d_segI_uIcc (s3d_hP_mem_segI hh hrun) hz
  have e1 : ∫ t in (h * P)..z.re, fZero h c P t =
      (starRingEnd ℂ) (∫ t in (h * P)..z.re, fZero h c P t) := by
    rw [← intervalIntegral.intervalIntegral_conj]
    refine intervalIntegral.integral_congr fun t ht => ?_
    have := hF t (by simpa using hsub ht)
    simp only [Complex.conj_ofReal] at this
    exact this
  have e2 : ∫ s in (0 : ℝ)..-z.im, fZero h c P (z.re + s * Complex.I) =
      -(starRingEnd ℂ) (∫ s in (0 : ℝ)..z.im, fZero h c P (z.re + s * Complex.I)) := by
    rw [← intervalIntegral.intervalIntegral_conj]
    have := intervalIntegral.integral_comp_neg (a := 0) (b := z.im)
      (fun s : ℝ => fZero h c P (z.re + s * Complex.I))
    rw [neg_zero] at this
    rw [intervalIntegral.integral_symm, ← this]
    refine congrArg Neg.neg (intervalIntegral.integral_congr fun s _ => ?_)
    have := hF (z.re + s * Complex.I) (by simpa using hz)
    have q : (z.re : ℂ) + ((-s : ℝ) : ℂ) * Complex.I = (starRingEnd ℂ) (z.re + s * Complex.I) := by
      simp [Complex.conj_ofReal]
    rw [q, this]
  have e3 := hF z hz
  have e4 : ∫ v in Ioi (0 : ℝ), (fZero h c P ((starRingEnd ℂ) z + v * Complex.I) -
        fZero h c P ((starRingEnd ℂ) z - v * Complex.I)) / (Real.exp (2 * π * v / h) - 1) =
      -(starRingEnd ℂ) (∫ v in Ioi (0 : ℝ), (fZero h c P (z + v * Complex.I) -
        fZero h c P (z - v * Complex.I)) / (Real.exp (2 * π * v / h) - 1)) := by
    rw [← integral_conj, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    have h1 := hF (z - v * Complex.I) (by simpa using hz)
    have h2 := hF (z + v * Complex.I) (by simpa using hz)
    have q1 : (starRingEnd ℂ) z + v * Complex.I = (starRingEnd ℂ) (z - v * Complex.I) := by
      simp [Complex.conj_ofReal]
    have q2 : (starRingEnd ℂ) z - v * Complex.I = (starRingEnd ℂ) (z + v * Complex.I) := by
      simp [Complex.conj_ofReal, sub_eq_add_neg]
    simp only
    rw [q1, q2, h1, h2, map_div₀, map_sub, map_sub, map_one, Complex.conj_ofReal]
    ring
  unfold hFn
  rw [Complex.conj_re, Complex.conj_im, e2, e3, e4]
  nth_rewrite 1 [e1]
  simp only [map_sub, map_mul, map_add, map_div₀, map_one, Complex.conj_ofReal,
    Complex.conj_I, map_ofNat]
  ring

/-- 竖直线上 $F$ 的增量：导数不超过 $M$ 时 $|F(x+iv)-F(x)|\le|v|M$（由 `norm_sub_conj_le`，取中点 $x+iv/2$）。 -/
theorem s3d_norm_vertical_sub_le {F : ℂ → ℂ} {M x : ℝ}
    (hF : ∀ s : ℝ, ∃ d, HasDerivAt F d ((x : ℂ) + s * Complex.I) ∧ ‖d‖ ≤ M) (v : ℝ) :
    ‖F (x + v * Complex.I) - F x‖ ≤ |v| * M := by
  have hz : ∀ s : ℝ, ∃ d, HasDerivAt F d (((x : ℂ) + (v / 2 : ℝ) * Complex.I) + s * Complex.I) ∧
      ‖d‖ ≤ M := by
    intro s
    obtain ⟨d, hd, hdM⟩ := hF (v / 2 + s)
    refine ⟨d, ?_, hdM⟩
    have e : ((x : ℂ) + (v / 2 : ℝ) * Complex.I) + s * Complex.I = x + ((v / 2 + s : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [e]; exact hd
  rcases le_total 0 v with hv | hv
  · have h := norm_sub_conj_le hz (v := v / 2) (by linarith)
    have e1 : ((x : ℂ) + (v / 2 : ℝ) * Complex.I) + (v / 2 : ℝ) * Complex.I = x + v * Complex.I := by
      push_cast; ring
    have e2 : ((x : ℂ) + (v / 2 : ℝ) * Complex.I) - (v / 2 : ℝ) * Complex.I = x := by ring
    rw [e1, e2] at h
    rw [abs_of_nonneg hv]; linarith
  · have h := norm_sub_conj_le hz (v := -v / 2) (by linarith)
    have e1 : ((x : ℂ) + (v / 2 : ℝ) * Complex.I) + (-v / 2 : ℝ) * Complex.I = x := by
      push_cast; ring
    have e2 : ((x : ℂ) + (v / 2 : ℝ) * Complex.I) - (-v / 2 : ℝ) * Complex.I = x + v * Complex.I := by
      push_cast; ring
    rw [e1, e2, norm_sub_rev] at h
    rw [abs_of_nonpos hv]; linarith

/-- 原稿第 245 行：「沿竖直线对 $H$ 的首项积分，余下两项在 $|v|\le3$ 上对 $h\log|p|$ 的贡献均为 $O(h)$」。
首项 $\frac1h\int F$ 沿竖直段 $x\to x+iv$ 的贡献是 $\frac ih\int_0^vF(x+is)\,ds$，乘 $h$ 取实部得 $-\int_0^v\operatorname{Im}F_0(x+is)\,ds$；
$-\frac12F$ 与末项的贡献是 $O(h)$（`hFn_tail_le`）。$h\log|p(x+iv)|-h\log|p(x)|=h\operatorname{Re}(H(x+iv)-H(x))$ 在 $|t_P|>0$ 时成立（见 `pFn`）。 -/
theorem hFn_re_vertical_increment {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (h : ℝ) (r : ℕ) (c : Fin 6 → ℕ) (P Q : ℕ), 0 < h → h < ε / 8 →
      IsMaxRun ε h r c P Q → ∀ x ∈ segI h P Q, ∀ v : ℝ, |v| ≤ 3 →
        |h * (hFn (fZero h c P) h (h * P) (x + v * Complex.I)).re -
            h * (hFn (fZero h c P) h (h * P) (x : ℂ)).re -
            ∫ s in (0 : ℝ)..v, -(fZero h c P (x + s * Complex.I)).im| ≤ C * h := by
  obtain ⟨M, hM0, hM⟩ := fZero_deriv_bounded hε
  refine ⟨3 * M / 2 + 2 * M * ε, ?_⟩
  intro h r c P Q hh hhε hrun x hx v hv
  have hder0 : ∀ s : ℝ, ∃ d, HasDerivAt (fZero h c P) d ((x : ℂ) + s * Complex.I) ∧ ‖d‖ ≤ M :=
    fun s => hM h r c P Q hh hhε hrun _ (by simpa using hx)
  have hder1 : ∀ s : ℝ, ∃ d, HasDerivAt (fZero h c P) d (((x : ℂ) + v * Complex.I) + s * Complex.I) ∧
      ‖d‖ ≤ M :=
    fun s => hM h r c P Q hh hhε hrun _ (by simpa using hx)
  have hT0 := hFn_tail_le hh hder0
  have hT1 := hFn_tail_le hh hder1
  have hdF := s3d_norm_vertical_sub_le hder0 v
  have hcont : Continuous (fun s : ℝ => fZero h c P (x + s * Complex.I)) := by
    refine continuous_iff_continuousAt.2 fun s => ?_
    obtain ⟨d, hd, -⟩ := hder0 s
    exact ContinuousAt.comp (g := fZero h c P) hd.continuousAt
      (by fun_prop : ContinuousAt (fun s : ℝ => (x : ℂ) + s * Complex.I) s)
  have him : ∫ s in (0 : ℝ)..v, -(fZero h c P (x + s * Complex.I)).im =
      -(∫ s in (0 : ℝ)..v, fZero h c P (x + s * Complex.I)).im := by
    rw [intervalIntegral.integral_neg]
    congr 1
    exact intervalIntegral.intervalIntegral_im (hcont.intervalIntegrable _ _)
  have hre1 : ((x : ℂ) + v * Complex.I).re = x := by simp
  have him1 : ((x : ℂ) + v * Complex.I).im = v := by simp
  have hne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  unfold hFn
  rw [hre1, him1, Complex.ofReal_re, Complex.ofReal_im, intervalIntegral.integral_same, him]
  set T0 := Complex.I / h * ∫ w in Ioi (0 : ℝ),
      (fZero h c P ((x : ℂ) + w * Complex.I) - fZero h c P ((x : ℂ) - w * Complex.I)) /
        (Real.exp (2 * π * w / h) - 1) with hT0def
  set T1 := Complex.I / h * ∫ w in Ioi (0 : ℝ),
      (fZero h c P (((x : ℂ) + v * Complex.I) + w * Complex.I) -
        fZero h c P (((x : ℂ) + v * Complex.I) - w * Complex.I)) /
        (Real.exp (2 * π * w / h) - 1) with hT1def
  set J := ∫ s in (0 : ℝ)..v, fZero h c P (x + s * Complex.I) with hJ
  set A := ∫ t in (h * P)..x, fZero h c P t with hA
  set F1 := fZero h c P (x + v * Complex.I) with hF1
  set F0 := fZero h c P x with hF0
  set W := (F1 - F0) / 2 + (T1 - T0) with hW
  have key : (h : ℂ) * ((1 / h) * (A + Complex.I * J) - F1 / 2 - T1) -
      (h : ℂ) * ((1 / h) * (A + Complex.I * 0) - F0 / 2 - T0) = Complex.I * J - h * W := by
    rw [hW]; field_simp; ring
  rw [← Complex.re_ofReal_mul, ← Complex.re_ofReal_mul, ← Complex.sub_re, key]
  have e : (Complex.I * J - h * W).re - -J.im = -((h : ℂ) * W).re := by
    simp [Complex.mul_re]; ring
  rw [e, abs_neg]
  have hWn : ‖W‖ ≤ |v| * M / 2 + 2 * (M * h / π ^ 2) := by
    rw [hW]
    calc ‖(F1 - F0) / 2 + (T1 - T0)‖ ≤ ‖F1 - F0‖ / 2 + (‖T1‖ + ‖T0‖) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ (norm_sub_le _ _))
          rw [norm_div]; simp
      _ ≤ |v| * M / 2 + 2 * (M * h / π ^ 2) := by linarith
  have hπ2 : 1 ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
  have hMh : M * h / π ^ 2 ≤ M * ε := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : h ≤ ε * π ^ 2 := by nlinarith
    calc M * h ≤ M * (ε * π ^ 2) := mul_le_mul_of_nonneg_left h1 hM0
      _ = M * ε * π ^ 2 := by ring
  have hvM : |v| * M ≤ 3 * M := mul_le_mul_of_nonneg_right hv hM0
  calc |((h : ℂ) * W).re| ≤ ‖(h : ℂ) * W‖ := Complex.abs_re_le_norm _
    _ = h * ‖W‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
    _ ≤ h * (3 * M / 2 + 2 * M * ε) := by
        refine mul_le_mul_of_nonneg_left ?_ hh.le; linarith
    _ = (3 * M / 2 + 2 * M * ε) * h := by ring

/-- $|p(\bar z)|=|p(z)|$（由 `hFn_conj`）。 -/
theorem s3d_norm_pFn_conj {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hhε : h < ε / 8) {r : ℕ}
    {c : Fin 6 → ℕ} {P Q : ℕ} (hrun : IsMaxRun ε h r c P Q) {z : ℂ} (hz : z.re ∈ segI h P Q) :
    ‖pFn h c P ((starRingEnd ℂ) z)‖ = ‖pFn h c P z‖ := by
  unfold pFn
  rw [hFn_conj hε hh hhε hrun hz, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp,
    Complex.sub_re, Complex.sub_re, Complex.conj_re]

/-- $s\mapsto\arg(1-e^{-2s+2i\theta})$ 在任何有限区间上可积（可测且有界）。 -/
theorem s3d_arg_intervalIntegrable (θ a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => Complex.arg (1 - Complex.exp (-2 * s + 2 * θ * Complex.I)))
      volume a b := by
  refine (intervalIntegrable_const (c := π)).mono_fun' ?_ (Filter.Eventually.of_forall fun s => ?_)
  · exact (Complex.measurable_arg.comp (by fun_prop :
      Continuous fun s : ℝ => 1 - Complex.exp (-2 * s + 2 * θ * Complex.I)).measurable).aestronglyMeasurable
  · show ‖_‖ ≤ π; rw [Real.norm_eq_abs]; exact Complex.abs_arg_le_pi _

/-- $0<\theta<\pi$、$w\ge0$ 时 $\int_0^w\arg(1-e^{-2s+2i\theta})\,ds=\Lambda_{e^{-2w}}(\theta)-\Lambda(\theta)$：微积分基本定理，导数取自 `hasDerivAt_lobachevskyRho_exp`，$s=0$ 处的连续性取自 `hasDerivWithinAt_lobachevskyRho_exp_zero`。 -/
theorem s3d_integral_arg_eq {θ w : ℝ} (h0 : 0 < θ) (h1 : θ < π) (hw : 0 ≤ w) :
    ∫ s in (0 : ℝ)..w, Complex.arg (1 - Complex.exp (-2 * s + 2 * θ * Complex.I)) =
      lobachevskyRho (Real.exp (-2 * w)) θ - lobachevsky θ := by
  have hf0 : lobachevskyRho (Real.exp (-2 * 0)) θ = lobachevsky θ := by
    rw [mul_zero, Real.exp_zero, lobachevskyRho_one]
  rw [← hf0]
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
    (f := fun v => lobachevskyRho (Real.exp (-2 * v)) θ) hw ?_ ?_ (s3d_arg_intervalIntegrable θ 0 w)
  · intro s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · subst h
      exact (hasDerivWithinAt_lobachevskyRho_exp_zero h0 h1).continuousWithinAt.mono
        Icc_subset_Ici_self
    · exact (hasDerivAt_lobachevskyRho_exp h0 h1 h).continuousAt.continuousWithinAt
  · intro s hs
    exact (hasDerivAt_lobachevskyRho_exp h0 h1 hs.1).hasDerivWithinAt

/-- $E_\rho-\Phi=\sum_\theta(\Lambda_\rho(\theta)-\Lambda(\theta))$（交叉项相同）。 -/
theorem s3d_eRho_sub_octaPhi (ρ : ℝ) (x y : Fin 4 → ℝ) :
    eRho ρ x y - octaPhi x y = ∑ i, (lobachevskyRho ρ (x i) - lobachevsky (x i)) +
      ∑ j, (lobachevskyRho ρ (y j) - lobachevsky (y j)) := by
  unfold eRho octaPhi
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  ring

/-- 四个辐角之和在有限区间上可积。 -/
theorem s3d_sum_arg_intervalIntegrable (θ : Fin 4 → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => ∑ i, Complex.arg (1 - Complex.exp (-2 * s + 2 * θ i * Complex.I)))
      volume a b := by
  have := IntervalIntegrable.sum Finset.univ (fun i _ => s3d_arg_intervalIntegrable (θ i) a b)
  convert this using 1
  funext s
  simp [Finset.sum_apply]

/-- 对四个角逐个用 `s3d_integral_arg_eq`。 -/
theorem s3d_integral_sum_arg_eq {θ : Fin 4 → ℝ} (hθ : ∀ i, 0 < θ i ∧ θ i < π) {w : ℝ} (hw : 0 ≤ w) :
    ∫ s in (0 : ℝ)..w, ∑ i, Complex.arg (1 - Complex.exp (-2 * s + 2 * θ i * Complex.I)) =
      ∑ i, (lobachevskyRho (Real.exp (-2 * w)) (θ i) - lobachevsky (θ i)) := by
  rw [intervalIntegral.integral_finsetSum fun i _ => s3d_arg_intervalIntegrable (θ i) 0 w]
  exact Finset.sum_congr rfl fun i _ => s3d_integral_arg_eq (hθ i).1 (hθ i).2 hw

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
  obtain ⟨C1, hC1⟩ := pFn_real_estimate a ha hε
  obtain ⟨C2, hC2⟩ := hFn_re_vertical_increment hε
  obtain ⟨C3, hC3⟩ := neg_im_fZero_approx hε
  obtain ⟨M, hM0, hM⟩ := fZero_deriv_bounded hε
  refine ⟨|C1| + |C2| + 3 * |C3|, ?_⟩
  intro r hr hr3 hcop hhε c hc P Q hrun x hx v hv
  have hh : 0 < stepH a r := s3a_stepH_pos ha hr3
  have htP := racahTerm_ne_zero ha hr hr3 hcop hc hrun.2.1 (hrun.1.trans hrun.2.2.1)
  have hreal := hC1 r hr hr3 hcop hhε c hc P Q hrun x hx
  have hlog1 := s3d_one_le_log hr3
  set h := stepH a r with hhdef
  clear_value h
  set w := |v| with hw
  have hw0 : 0 ≤ w := abs_nonneg v
  have hnorm : ‖pFn h c P (x + v * Complex.I)‖ = ‖pFn h c P (x + w * Complex.I)‖ := by
    rcases le_total 0 v with h0 | h0
    · rw [hw, abs_of_nonneg h0]
    · have e : (x : ℂ) + v * Complex.I = (starRingEnd ℂ) (x + w * Complex.I) := by
        rw [hw, abs_of_nonpos h0]; simp [Complex.conj_ofReal]
      rw [e, s3d_norm_pFn_conj hε hh hhε hrun (by simpa using hx)]
  rw [hnorm]
  have eA := s3d_log_norm_pFn htP ((x : ℂ) + w * Complex.I)
  have eB := s3d_log_norm_pFn htP (x : ℂ)
  have hinc := hC2 h r c P Q hh hhε hrun x hx w (by rw [hw, abs_abs]; exact hv)
  obtain ⟨hXf, hYf⟩ := seg_angles_far hε hh hhε hrun hx
  have hX : ∀ i, 0 < segX h c P x i ∧ segX h c P x i < π := fun i =>
    ⟨by linarith [(hXf i).1], by linarith [(hXf i).2]⟩
  have hY : ∀ j, 0 < segY h c P x j ∧ segY h c P x j < π := fun j =>
    ⟨by linarith [(hYf j).1], by linarith [(hYf j).2]⟩
  have hgint : IntervalIntegrable (fun s : ℝ => π +
      ∑ i, Complex.arg (1 - Complex.exp (-2 * s + 2 * segX h c P x i * Complex.I)) +
      ∑ j, Complex.arg (1 - Complex.exp (-2 * s + 2 * segY h c P x j * Complex.I))) volume 0 w :=
    (intervalIntegrable_const.add (s3d_sum_arg_intervalIntegrable _ 0 w)).add
      (s3d_sum_arg_intervalIntegrable _ 0 w)
  have hgval : ∫ s in (0 : ℝ)..w, (π +
      ∑ i, Complex.arg (1 - Complex.exp (-2 * s + 2 * segX h c P x i * Complex.I)) +
      ∑ j, Complex.arg (1 - Complex.exp (-2 * s + 2 * segY h c P x j * Complex.I))) =
      π * w + (eRho (Real.exp (-2 * w)) (segX h c P x) (segY h c P x) -
        octaPhi (segX h c P x) (segY h c P x)) := by
    rw [intervalIntegral.integral_add (intervalIntegrable_const.add
        (s3d_sum_arg_intervalIntegrable _ 0 w)) (s3d_sum_arg_intervalIntegrable _ 0 w),
      intervalIntegral.integral_add intervalIntegrable_const (s3d_sum_arg_intervalIntegrable _ 0 w),
      intervalIntegral.integral_const, s3d_integral_sum_arg_eq hX hw0,
      s3d_integral_sum_arg_eq hY hw0, s3d_eRho_sub_octaPhi, smul_eq_mul]
    ring
  have hFint : IntervalIntegrable (fun s : ℝ => -(fZero h c P (x + s * Complex.I)).im) volume 0 w := by
    refine (Continuous.intervalIntegrable ?_ _ _)
    refine continuous_iff_continuousAt.2 fun s => ?_
    obtain ⟨d, hd, -⟩ := hM h r c P Q hh hhε hrun ((x : ℂ) + s * Complex.I) (by simpa using hx)
    have hc : ContinuousAt (fun s : ℝ => fZero h c P ((x : ℂ) + s * Complex.I)) s :=
      ContinuousAt.comp (g := fZero h c P) (f := fun s : ℝ => (x : ℂ) + s * Complex.I)
        hd.continuousAt (by fun_prop)
    exact (Complex.continuous_im.continuousAt.comp hc).neg
  have happrox : |(∫ s in (0 : ℝ)..w, -(fZero h c P (x + s * Complex.I)).im) -
      ∫ s in (0 : ℝ)..w, (π +
        ∑ i, Complex.arg (1 - Complex.exp (-2 * s + 2 * segX h c P x i * Complex.I)) +
        ∑ j, Complex.arg (1 - Complex.exp (-2 * s + 2 * segY h c P x j * Complex.I)))| ≤
      C3 * h * w := by
    rw [← intervalIntegral.integral_sub hFint hgint]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := w) (C := C3 * h)
      (f := fun s : ℝ => -(fZero h c P (x + s * Complex.I)).im - (π +
        ∑ i, Complex.arg (1 - Complex.exp (-2 * s + 2 * segX h c P x i * Complex.I)) +
        ∑ j, Complex.arg (1 - Complex.exp (-2 * s + 2 * segY h c P x j * Complex.I))))
      (fun s hs => by
        rw [Set.uIoc_of_le hw0] at hs
        rw [Real.norm_eq_abs]
        exact hC3 h r c P Q hh hhε hrun x hx s hs.1.le (hs.2.trans hv))
    rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg hw0] at this
  have hC3w : C3 * h * w ≤ 3 * |C3| * h := by
    calc C3 * h * w ≤ |C3| * h * w :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hh.le) hw0
      _ ≤ |C3| * h * 3 := mul_le_mul_of_nonneg_left hv (by positivity)
      _ = 3 * |C3| * h := by ring
  have hC1' : C1 * h * Real.log r ≤ |C1| * h * Real.log r :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hh.le) (by linarith)
  have hC2' : C2 * h ≤ |C2| * h * Real.log r := by
    calc C2 * h ≤ |C2| * h := mul_le_mul_of_nonneg_right (le_abs_self _) hh.le
      _ ≤ |C2| * h * Real.log r := le_mul_of_one_le_right (by positivity) hlog1
  have hC3' : 3 * |C3| * h ≤ 3 * |C3| * h * Real.log r :=
    le_mul_of_one_le_right (by positivity) hlog1
  have hdecomp : h * Real.log ‖pFn h c P (x + w * Complex.I)‖ - π * w -
      eRho (Real.exp (-2 * w)) (segX h c P x) (segY h c P x) =
      (h * Real.log ‖pFn h c P x‖ - octaPhi (segX h c P x) (segY h c P x)) +
        (h * (hFn (fZero h c P) h (h * P) (x + w * Complex.I)).re -
          h * (hFn (fZero h c P) h (h * P) (x : ℂ)).re -
          ∫ s in (0 : ℝ)..w, -(fZero h c P (x + s * Complex.I)).im) +
        ((∫ s in (0 : ℝ)..w, -(fZero h c P (x + s * Complex.I)).im) -
          ∫ s in (0 : ℝ)..w, (π +
            ∑ i, Complex.arg (1 - Complex.exp (-2 * s + 2 * segX h c P x i * Complex.I)) +
            ∑ j, Complex.arg (1 - Complex.exp (-2 * s + 2 * segY h c P x j * Complex.I)))) := by
    rw [eA, eB, hgval]; ring
  rw [hdecomp]
  calc _ ≤ _ := abs_add_three _ _ _
    _ ≤ C1 * h * Real.log r + C2 * h + C3 * h * w := add_le_add (add_le_add hreal hinc) happrox
    _ ≤ (|C1| + |C2| + 3 * |C3|) * h * Real.log r := by
        have e : (|C1| + |C2| + 3 * |C3|) * h * Real.log r =
            |C1| * h * Real.log r + |C2| * h * Real.log r + 3 * |C3| * h * Real.log r := by ring
        rw [e]; linarith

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

/-- $p(376h)=|t_{376}|$：由 `pFn_lattice`，段 $[373,379]$ 与着色取自 `isMaxRun_witness`、`admissible_witness`。 -/
theorem s3d_norm_pFn_376 :
    ‖pFn (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373
        ((stepH 2 401 * ((376 : ℕ) : ℝ) : ℝ) : ℂ)‖ =
      |racahTerm (stepH 2 401) ![272, 114, 210, 298, 154, 300] 376| := by
  have hh : stepH 2 401 < 3 / 10 / 8 := by
    unfold stepH; push_cast
    have := Real.pi_lt_d2
    rw [div_lt_iff₀ (by norm_num)]; linarith
  rw [pFn_lattice (a := 2) (ε := 3 / 10) (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) hh admissible_witness isMaxRun_witness (by norm_num) (by norm_num),
    Complex.norm_real, Real.norm_eq_abs, abs_abs]

/-- 锚点：$p(376h)=|t_{376}|$（段内），且 $\in[2.959453\cdot10^{19},\,2.959455\cdot10^{19}]$
（mpmath 按 Lean 定义实算 $2.95945400753\cdot10^{19}$，与按 Racah 项直接算的值吻合到 12 位）。 -/
theorem pFn_anchor :
    2.959453e19 ≤ ‖pFn (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373
        ((stepH 2 401 * ((376 : ℕ) : ℝ) : ℝ) : ℂ)‖ ∧
      ‖pFn (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373
        ((stepH 2 401 * ((376 : ℕ) : ℝ) : ℝ) : ℂ)‖ ≤ 2.959455e19 := by
  rw [s3d_norm_pFn_376]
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
