module

public import LinearVolumeBound.RacahSum
public import LinearVolumeBound.Proposition41
public import LinearVolumeBound.AbelPlana
public import LinearVolumeBound.RectContour
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Complex.HasPrimitives

/-!
# 第 3 节加强分支：交错号的抵消（原稿第 197 至 262 行）

原稿把 $S=3\pi$ 的分支拆成连续段，在每段上用相邻项比构造全纯插值 $p(z)$（有限区间 Abel–Plana 公式），
再沿矩形 $I\times[-3,3]$ 对 $(\pi/h)p(z)/\sin(\pi z/h)$ 积分，把交错和的大小归结为三类实函数上界（第 259 至 262 行）。

陈述按原稿顺序排列，注释标原稿行号与原文。全部陈述均已证出，无 `sorry`。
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
已有 `octaPhi_eq_sum_pairF`，这里只是按原稿位置引用。按原稿位置陈述，本节主链不经过。 -/
theorem s5p_octaPhi_eq_quarter (x y : Fin 4 → ℝ) :
    octaPhi x y = 1 / 4 * ∑ i, ∑ j, pairF (x i) (y j) :=
  octaPhi_eq_sum_pairF x y

/-- 落在 $[0,\pi)$、且与 $t$ 相差 $\pi$ 的整数倍的数就是 $t$ 的归约。 -/
theorem s3a_reducePi_eq_of {t u : ℝ} (n : ℤ) (h0 : 0 ≤ u) (h1 : u < π) (ht : t = u + n * π) :
    reducePi t = u := by
  unfold reducePi
  rw [toIcoMod_eq_iff]
  exact ⟨⟨h0, by rw [zero_add]; exact h1⟩, n, by rw [ht, zsmul_eq_mul]⟩

theorem s3a_reducePi_zero : reducePi 0 = 0 :=
  s3a_reducePi_eq_of 0 le_rfl Real.pi_pos (by simp)

theorem s3a_xAng_succ (h : ℝ) (c : Fin 6 → ℕ) (k : ℕ) (i : Fin 4) :
    xAng h c (k + 1) i = xAng h c k i + h := by
  simp only [xAng]
  push_cast
  ring

theorem s3a_yAng_succ (h : ℝ) (c : Fin 6 → ℕ) (k : ℕ) (j : Fin 4) :
    yAng h c (k + 1) j = yAng h c k j - h := by
  fin_cases j <;> simp [yAng] <;> ring

/-- 「只要各角在 $k$ 连续变动时未跨越 $\pi\mathbb Z$，$x_i$ 的变化率为 $h$」。 -/
theorem foldX_succ {h : ℝ} (hh : 0 < h) (c : Fin 6 → ℕ) (k : ℕ) (i : Fin 4)
    (hlt : foldX h c k i + h < π) : foldX h c (k + 1) i = foldX h c k i + h := by
  unfold foldX at hlt ⊢
  rw [s3a_xAng_succ]
  have hm := s3a_reducePi_mem (xAng h c k i)
  have he := s3a_reducePi_eq (xAng h c k i)
  exact s3a_reducePi_eq_of (toIcoDiv Real.pi_pos 0 (xAng h c k i)) (by linarith) hlt (by linarith)

/-- 「$y_j$ 的变化率为 $-h$」（含 $y_4=-hk$）。 -/
theorem foldY_succ {h : ℝ} (hh : 0 < h) (c : Fin 6 → ℕ) (k : ℕ) (j : Fin 4)
    (hge : h ≤ foldY h c k j) : foldY h c (k + 1) j = foldY h c k j - h := by
  unfold foldY at hge ⊢
  rw [s3a_yAng_succ]
  have hm := s3a_reducePi_mem (yAng h c k j)
  have he := s3a_reducePi_eq (yAng h c k j)
  exact s3a_reducePi_eq_of (toIcoDiv Real.pi_pos 0 (yAng h c k j)) (by linarith) (by linarith)
    (by linarith)

/-- 「所有交叉角和 $x_i+y_j$ 保持不变」。按原稿位置陈述，本节主链不经过。 -/
theorem foldX_add_foldY_succ {h : ℝ} (hh : 0 < h) (c : Fin 6 → ℕ) (k : ℕ) (i j : Fin 4)
    (hlt : foldX h c k i + h < π) (hge : h ≤ foldY h c k j) :
    foldX h c (k + 1) i + foldY h c (k + 1) j = foldX h c k i + foldY h c k j := by
  rw [foldX_succ hh c k i hlt, foldY_succ hh c k j hge]
  ring

/-! ### 第 199 行：留出孤立项，分解成极大连续段 -/

open scoped Classical in
/-- 任一谓词 `p` 在 $[a,b]$ 内成立的指标，分解成若干极大连续段（每段与 `IsMaxRun` 同形），段数不超过
$b+1-a$。对 $b+1-a$ 归纳：$p(a)$ 不成立时去掉 $a$；成立时先取出从 $a$ 开始的那一段 $[a,e]$，
再对 $[e+2,b]$ 归纳（$e+1$ 不满足 $p$ 或已出界）。 -/
theorem s3a_run_decomp (p : ℕ → Prop) (f : ℕ → ℝ) : ∀ n a b : ℕ, b + 1 - a ≤ n →
    ∃ runs : Finset (ℕ × ℕ),
      (∀ pq ∈ runs, pq.1 ≤ pq.2 ∧ a ≤ pq.1 ∧ pq.2 ≤ b ∧ (∀ k, pq.1 ≤ k → k ≤ pq.2 → p k) ∧
        (pq.1 = a ∨ ¬ p (pq.1 - 1)) ∧ (pq.2 = b ∨ ¬ p (pq.2 + 1))) ∧
      runs.card ≤ b + 1 - a ∧
      ∑ k ∈ (Finset.Icc a b).filter p, f k = ∑ pq ∈ runs, ∑ k ∈ Finset.Icc pq.1 pq.2, f k := by
  intro n
  induction n with
  | zero =>
    intro a b hab
    refine ⟨∅, by simp, by simp, ?_⟩
    rw [Finset.Icc_eq_empty (by omega)]
    simp
  | succ n ih =>
    intro a b hab
    by_cases hba : b < a
    · refine ⟨∅, by simp, by simp, ?_⟩
      rw [Finset.Icc_eq_empty (by omega)]
      simp
    push Not at hba
    by_cases hpa : p a
    · have hex : ∃ m, a + m = b ∨ ¬ p (a + m + 1) := ⟨b - a, Or.inl (by omega)⟩
      have hmspec := Nat.find_spec hex
      have hmin : ∀ m' < Nat.find hex, a + m' ≠ b ∧ p (a + m' + 1) := fun m' hm' => by
        have := Nat.find_min hex hm'
        push Not at this
        exact this
      set m := Nat.find hex with hm
      have hmb : a + m ≤ b := by
        by_contra hcon
        exact (hmin (b - a) (by omega)).1 (by omega)
      have hrunp : ∀ k, a ≤ k → k ≤ a + m → p k := by
        intro k hk1 hk2
        obtain ⟨d, rfl⟩ : ∃ d, k = a + d := ⟨k - a, by omega⟩
        cases d with
        | zero => simpa using hpa
        | succ d =>
          have := (hmin d (by omega)).2
          rwa [← add_assoc]
      have hout : a + m + 2 ≤ b → ¬ p (a + m + 1) := by
        intro hle
        rcases hmspec with h | h
        · omega
        · exact h
      obtain ⟨R, hR, hRc, hRs⟩ := ih (a + m + 2) b (by omega)
      have hnot : (a, a + m) ∉ R := fun hmem => by
        have := (hR _ hmem).2.1
        simp only at this
        omega
      refine ⟨insert (a, a + m) R, ?_, ?_, ?_⟩
      · intro pq hpq
        rcases Finset.mem_insert.mp hpq with rfl | hpq
        · exact ⟨by simp, le_rfl, hmb, hrunp, Or.inl rfl, hmspec⟩
        · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hR pq hpq
          refine ⟨h1, by omega, h3, h4, ?_, h6⟩
          rcases h5 with h5 | h5
          · right
            rw [h5, show a + m + 2 - 1 = a + m + 1 by omega]
            exact hout (by omega)
          · exact Or.inr h5
      · have := Finset.card_insert_le (a, a + m) R
        omega
      · rw [Finset.sum_insert hnot, ← hRs]
        have hsplit : (Finset.Icc a b).filter p =
            Finset.Icc a (a + m) ∪ (Finset.Icc (a + m + 2) b).filter p := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
          constructor
          · rintro ⟨⟨h1, h2⟩, hk⟩
            by_cases hk' : k ≤ a + m
            · exact Or.inl ⟨h1, hk'⟩
            · refine Or.inr ⟨⟨?_, h2⟩, hk⟩
              by_contra hlt
              have hk1 : k = a + m + 1 := by omega
              rcases hmspec with h | h
              · omega
              · exact h (hk1 ▸ hk)
          · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, hk⟩)
            · exact ⟨⟨h1, by omega⟩, hrunp k h1 h2⟩
            · exact ⟨⟨by omega, h2⟩, hk⟩
        have hdisj : Disjoint (Finset.Icc a (a + m)) ((Finset.Icc (a + m + 2) b).filter p) := by
          rw [Finset.disjoint_left]
          intro k hk hk'
          simp only [Finset.mem_Icc, Finset.mem_filter] at hk hk'
          omega
        rw [hsplit, Finset.sum_union hdisj]
    · obtain ⟨R, hR, hRc, hRs⟩ := ih (a + 1) b (by omega)
      refine ⟨R, ?_, by omega, ?_⟩
      · intro pq hpq
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hR pq hpq
        refine ⟨h1, by omega, h3, h4, ?_, h6⟩
        rcases h5 with h5 | h5
        · right
          rw [h5, Nat.add_sub_cancel]
          exact hpa
        · exact Or.inr h5
      · rw [← hRs]
        congr 1
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hk⟩
          refine ⟨⟨?_, h2⟩, hk⟩
          by_contra hlt
          exact hpa (show k = a by omega ▸ hk)
        · rintro ⟨⟨h1, h2⟩, hk⟩
          exact ⟨⟨by omega, h2⟩, hk⟩

open scoped Classical in
/-- 「对于 $S=3\pi$ 的分支，先将任一角距 $0$ 或 $\pi$ 不超过 $\varepsilon$ 的项单独留出，余下指标分解为若干极大
连续整数段 $[P,Q]$」：求和范围分成「非 `RunIdx` 的项」（含 $S\ne3\pi$ 的项与留出的孤立项）与至多 $r$ 个极大段。 -/
theorem racah_sum_decomp (ε h : ℝ) {r : ℕ} (hr : 1 ≤ r) (c : Fin 6 → ℕ) :
    ∃ runs : Finset (ℕ × ℕ), (∀ pq ∈ runs, IsMaxRun ε h r c pq.1 pq.2) ∧ runs.card ≤ r ∧
      ∑ k ∈ Finset.Icc (kMin c) (kMax r c), racahTerm h c k =
        ∑ k ∈ (Finset.Icc (kMin c) (kMax r c)).filter (fun k => ¬ RunIdx ε h c k), racahTerm h c k +
          ∑ pq ∈ runs, ∑ k ∈ Finset.Icc pq.1 pq.2, racahTerm h c k := by
  obtain ⟨R, hR, hRc, hRs⟩ :=
    s3a_run_decomp (RunIdx ε h c) (racahTerm h c) _ (kMin c) (kMax r c) le_rfl
  refine ⟨R, fun pq hpq => hR pq hpq, ?_, ?_⟩
  · have : kMax r c ≤ r - 2 := min_le_left _ _
    omega
  · rw [← Finset.sum_filter_add_sum_filter_not _ (RunIdx ε h c), hRs, add_comm]

/-! ### 第 201 行：线性延拓与端点 -/

/-- 连续段上沿实变量 $x$ 线性延拓的 $x_i$：$x_i'(x)=1$（第 201 行）。 -/
noncomputable def segX (h : ℝ) (c : Fin 6 → ℕ) (P : ℕ) (x : ℝ) (i : Fin 4) : ℝ :=
  foldX h c P i + (x - h * P)

/-- 连续段上沿实变量 $x$ 线性延拓的 $y_j$：$y_j'(x)=-1$（第 201 行）。 -/
noncomputable def segY (h : ℝ) (c : Fin 6 → ℕ) (P : ℕ) (x : ℝ) (j : Fin 4) : ℝ :=
  foldY h c P j - (x - h * P)

/-- $I=[h(P-1/2),h(Q+1/2)]$（第 201 行）。 -/
noncomputable def segI (h : ℝ) (P Q : ℕ) : Set ℝ := Icc (h * (P - 1 / 2)) (h * (Q + 1 / 2))

theorem s3a_not_nearEdge {ε : ℝ} {x y : Fin 4 → ℝ} (hn : ¬ NearEdge ε x y) :
    (∀ i, ε < x i ∧ x i < π - ε) ∧ (∀ j, ε < y j ∧ y j < π - ε) := by
  unfold NearEdge at hn
  push Not at hn
  exact hn

/-- 第 $k$ 项各角距 $0,\pi$ 都大于 $\varepsilon>h$ 时，走到第 $k+1$ 项不跨过 $\pi\mathbb Z$
（`foldX_succ`、`foldY_succ`）。 -/
theorem s3a_step_fwd {ε h : ℝ} (hh : 0 < h) (hhε : h < ε) {c : Fin 6 → ℕ} {k : ℕ}
    (hn : ¬ NearEdge ε (foldX h c k) (foldY h c k)) :
    (∀ i, foldX h c (k + 1) i = foldX h c k i + h) ∧
      (∀ j, foldY h c (k + 1) j = foldY h c k j - h) := by
  obtain ⟨hX, hY⟩ := s3a_not_nearEdge hn
  exact ⟨fun i => foldX_succ hh c k i (by linarith [hX i]),
    fun j => foldY_succ hh c k j (by linarith [hY j])⟩

/-- 第 $k+1$ 项各角距 $0,\pi$ 都大于 $\varepsilon>h$ 时，退回第 $k$ 项不跨过 $\pi\mathbb Z$。 -/
theorem s3a_step_back {ε h : ℝ} (hh : 0 < h) (hhε : h < ε) {c : Fin 6 → ℕ} {k : ℕ}
    (hn : ¬ NearEdge ε (foldX h c (k + 1)) (foldY h c (k + 1))) :
    (∀ i, foldX h c k i = foldX h c (k + 1) i - h) ∧
      (∀ j, foldY h c k j = foldY h c (k + 1) j + h) := by
  obtain ⟨hX, hY⟩ := s3a_not_nearEdge hn
  constructor
  · intro i
    have hx := hX i
    unfold foldX at hx ⊢
    rw [s3a_xAng_succ] at hx ⊢
    have he := s3a_reducePi_eq (xAng h c k i + h)
    exact s3a_reducePi_eq_of (toIcoDiv Real.pi_pos 0 (xAng h c k i + h)) (by linarith)
      (by linarith) (by linarith)
  · intro j
    have hy := hY j
    unfold foldY at hy ⊢
    rw [s3a_yAng_succ] at hy ⊢
    have he := s3a_reducePi_eq (yAng h c k j - h)
    exact s3a_reducePi_eq_of (toIcoDiv Real.pi_pos 0 (yAng h c k j - h)) (by linarith)
      (by linarith) (by linarith)

/-- 段内相邻点间不跨过 $\pi\mathbb Z$，故段内第 $k$ 项的折叠角是第 $P$ 项的平移。 -/
theorem s3a_fold_run {ε h : ℝ} (hh : 0 < h) (hhε : h < ε) {r : ℕ} {c : Fin 6 → ℕ} {P Q : ℕ}
    (hrun : IsMaxRun ε h r c P Q) {k : ℕ} (hPk : P ≤ k) (hkQ : k ≤ Q) :
    (∀ i, foldX h c k i = foldX h c P i + h * ((k : ℝ) - P)) ∧
      (∀ j, foldY h c k j = foldY h c P j - h * ((k : ℝ) - P)) := by
  induction k, hPk using Nat.le_induction with
  | base => exact ⟨fun i => by ring, fun j => by ring⟩
  | succ k hPk ih =>
    obtain ⟨ihX, ihY⟩ := ih (by omega)
    obtain ⟨hX, hY⟩ := s3a_step_fwd hh hhε (hrun.2.2.2.1 k hPk (by omega)).2
    refine ⟨fun i => ?_, fun j => ?_⟩
    · rw [hX i, ihX i]; push_cast; ring
    · rw [hY j, ihY j]; push_cast; ring

/-- $I$ 中的每一点离段内某个格点 $hk$ 不超过 $h/2$。 -/
theorem s3a_exists_near_lattice {h : ℝ} (hh : 0 < h) {P Q : ℕ} (hPQ : P ≤ Q) {x : ℝ}
    (hx : x ∈ segI h P Q) :
    ∃ k : ℕ, P ≤ k ∧ k ≤ Q ∧ |x - h * k| ≤ h / 2 := by
  obtain ⟨hx1, hx2⟩ := hx
  set t := x / h with ht
  have hxt : x = h * t := by rw [ht]; field_simp
  rw [hxt] at hx1 hx2 ⊢
  have ht1 : (P : ℝ) - 1 / 2 ≤ t := le_of_mul_le_mul_left hx1 hh
  have ht2 : t ≤ (Q : ℝ) + 1 / 2 := le_of_mul_le_mul_left hx2 hh
  have habs : ∀ k : ℕ, |t - k| ≤ 1 / 2 → |h * t - h * k| ≤ h / 2 := by
    intro k hk
    rw [← mul_sub, abs_mul, abs_of_pos hh]
    nlinarith
  have hnn : 0 ≤ t + 1 / 2 := by have : (0 : ℝ) ≤ P := Nat.cast_nonneg P; linarith
  have hfl1 : P ≤ ⌊t + 1 / 2⌋₊ := Nat.le_floor (by linarith)
  have hfl2 : (⌊t + 1 / 2⌋₊ : ℝ) ≤ t + 1 / 2 := Nat.floor_le hnn
  have hfl3 : t + 1 / 2 < ⌊t + 1 / 2⌋₊ + 1 := Nat.lt_floor_add_one _
  by_cases hQ : ⌊t + 1 / 2⌋₊ ≤ Q
  · refine ⟨_, hfl1, hQ, habs _ ?_⟩
    rw [abs_le]
    constructor <;> linarith
  · push Not at hQ
    have hQ' : ((Q : ℕ) : ℝ) + 1 ≤ ⌊t + 1 / 2⌋₊ := by exact_mod_cast hQ
    refine ⟨Q, hPQ, le_rfl, habs _ ?_⟩
    rw [abs_le]
    constructor <;> linarith

/-- 段内格点上线性延拓与折叠角一致（由 `foldX_succ`、`foldY_succ` 归纳）。 -/
theorem seg_lattice {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hhε : h < ε / 8) {r : ℕ} {c : Fin 6 → ℕ}
    {P Q : ℕ} (hrun : IsMaxRun ε h r c P Q) {k : ℕ} (hPk : P ≤ k) (hkQ : k ≤ Q) :
    segX h c P (h * k) = foldX h c k ∧ segY h c P (h * k) = foldY h c k := by
  obtain ⟨hX, hY⟩ := s3a_fold_run hh (by linarith) hrun hPk hkQ
  refine ⟨funext fun i => ?_, funext fun j => ?_⟩
  · rw [hX i]; unfold segX; ring
  · rw [hY j]; unfold segY; ring

/-- 「整个 $I$ 上总角恒为 $3\pi$」。 -/
theorem totalAngle_seg {ε h : ℝ} {r : ℕ} {c : Fin 6 → ℕ} {P Q : ℕ} (hrun : IsMaxRun ε h r c P Q)
    (x : ℝ) : totalAngle (segX h c P x) (segY h c P x) = 3 * π := by
  have hP := (hrun.2.2.2.1 P le_rfl hrun.1).1
  unfold totalAngle at hP ⊢
  simp only [segX, segY, Fin.sum_univ_four] at hP ⊢
  linarith

/-- 「每个角距端点 $0,\pi$ 至少为 $\varepsilon-h/2$」。 -/
theorem seg_angles_far {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hhε : h < ε / 8) {r : ℕ}
    {c : Fin 6 → ℕ} {P Q : ℕ} (hrun : IsMaxRun ε h r c P Q) {x : ℝ} (hx : x ∈ segI h P Q) :
    (∀ i, ε - h / 2 ≤ segX h c P x i ∧ segX h c P x i ≤ π - (ε - h / 2)) ∧
      (∀ j, ε - h / 2 ≤ segY h c P x j ∧ segY h c P x j ≤ π - (ε - h / 2)) := by
  obtain ⟨k, hPk, hkQ, hk⟩ := s3a_exists_near_lattice hh hrun.1 hx
  obtain ⟨hk1, hk2⟩ := abs_le.mp hk
  obtain ⟨hX, hY⟩ := s3a_fold_run hh (by linarith) hrun hPk hkQ
  obtain ⟨hfX, hfY⟩ := s3a_not_nearEdge (hrun.2.2.2.1 k hPk hkQ).2
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have e := hX i
    have b := hfX i
    unfold segX
    constructor <;> nlinarith
  · have e := hY j
    have b := hfY j
    unfold segY
    constructor <;> nlinarith

/-- 「若外侧相邻整数仍在求和支集内，因段端距边界大于 $h$，总角未变，段的终止必因外侧某角落入 $\varepsilon$ 邻域」
（左端）。 -/
theorem run_left_outer_near {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hhε : h < ε / 8) {r : ℕ}
    {c : Fin 6 → ℕ} {P Q : ℕ} (hrun : IsMaxRun ε h r c P Q) (hP : kMin c < P) :
    NearEdge ε (foldX h c (P - 1)) (foldY h c (P - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, P = m + 1 := ⟨P - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hout : ¬ RunIdx ε h c m := by
    rcases hrun.2.2.2.2.1 with h' | h'
    · omega
    · rwa [Nat.add_sub_cancel] at h'
  have hR := hrun.2.2.2.1 (m + 1) le_rfl hrun.1
  -- 段端距边界大于 $h$：从第 $P$ 项退回一格不跨过 $\pi\mathbb Z$，总角不变
  obtain ⟨hX, hY⟩ := s3a_step_back hh (by linarith) hR.2
  by_contra hne
  apply hout
  refine ⟨?_, hne⟩
  have hS := hR.1
  unfold totalAngle at hS ⊢
  simp only [Fin.sum_univ_four, hX, hY] at hS ⊢
  linarith

/-- 同上（右端）。 -/
theorem run_right_outer_near {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hhε : h < ε / 8) {r : ℕ}
    {c : Fin 6 → ℕ} {P Q : ℕ} (hrun : IsMaxRun ε h r c P Q) (hQ : Q < kMax r c) :
    NearEdge ε (foldX h c (Q + 1)) (foldY h c (Q + 1)) := by
  have hout : ¬ RunIdx ε h c (Q + 1) := by
    rcases hrun.2.2.2.2.2 with h' | h'
    · omega
    · exact h'
  have hR := hrun.2.2.2.1 Q hrun.1 le_rfl
  -- 段端距边界大于 $h$：从第 $Q$ 项前进一格不跨过 $\pi\mathbb Z$，总角不变
  obtain ⟨hX, hY⟩ := s3a_step_fwd hh (by linarith) hR.2
  by_contra hne
  apply hout
  refine ⟨?_, hne⟩
  have hS := hR.1
  unfold totalAngle at hS ⊢
  simp only [Fin.sum_univ_four, hX, hY] at hS ⊢
  linarith

/-- 「若触及自然支集端点，则 $k=k_-$ 时某 $x_i=0$」。 -/
theorem foldX_kMin_eq_zero (h : ℝ) (c : Fin 6 → ℕ) : ∃ i, foldX h c (kMin c) i = 0 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (tHalf c)
  refine ⟨i, ?_⟩
  unfold foldX xAng kMin
  rw [hi, sub_self, mul_zero]
  exact s3a_reducePi_zero

/-- 「$k=k_+$ 时某 $y_j=0$ 或 $k=r-2$（此时 $y_4=2h$）」。 -/
theorem foldY_kMax {a r : ℕ} (ha : 1 ≤ a) (hr3 : 3 ≤ r) (hsmall : 2 * stepH a r < π)
    (c : Fin 6 → ℕ) :
    (∃ j : Fin 3, foldY (stepH a r) c (kMax r c) j.castSucc = 0) ∨
      (kMax r c = r - 2 ∧ foldY (stepH a r) c (r - 2) 3 = 2 * stepH a r) := by
  have hh := s3a_stepH_pos ha hr3
  have hcases : kMax r c = r - 2 ∨ kMax r c = qHalf c 0 ∨ kMax r c = qHalf c 1 ∨
      kMax r c = qHalf c 2 := by
    unfold kMax
    rcases min_choice (r - 2) (min (qHalf c 0) (min (qHalf c 1) (qHalf c 2))) with h1 | h1 <;>
      rw [h1]
    · exact Or.inl rfl
    rcases min_choice (qHalf c 0) (min (qHalf c 1) (qHalf c 2)) with h2 | h2 <;> rw [h2]
    · exact Or.inr (Or.inl rfl)
    rcases min_choice (qHalf c 1) (qHalf c 2) with h3 | h3 <;> rw [h3]
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hq : ∀ j : Fin 3, kMax r c = qHalf c j →
      foldY (stepH a r) c (kMax r c) j.castSucc = 0 := by
    intro j hj
    unfold foldY
    rw [hj]
    have : yAng (stepH a r) c (qHalf c j) j.castSucc = 0 := by
      fin_cases j <;> simp [yAng]
    rw [this]
    exact s3a_reducePi_zero
  rcases hcases with h1 | h1 | h1 | h1
  · right
    refine ⟨h1, ?_⟩
    have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    have hhr : stepH a r * r = 2 * π * a := by unfold stepH; field_simp
    have hy : yAng (stepH a r) c (r - 2) 3 = -(stepH a r * (((r - 2 : ℕ) : ℕ) : ℝ)) := by
      simp [yAng]
    unfold foldY
    rw [hy]
    refine s3a_reducePi_eq_of (-(2 * a : ℤ)) (by linarith) hsmall ?_
    rw [Nat.cast_sub (by omega)]
    push_cast
    linear_combination (-1 : ℝ) * hhr
  · exact Or.inl ⟨0, hq 0 h1⟩
  · exact Or.inl ⟨1, hq 1 h1⟩
  · exact Or.inl ⟨2, hq 2 h1⟩

/-- 「$I$ 的每个端点处必有至少一角距 $0$ 或 $\pi$ 不超过 $2\varepsilon$」（左端点 $x=h(P-1/2)$）。 -/
theorem seg_left_end_near {a : ℕ} (ha : 1 ≤ a) {ε : ℝ} (hε : 0 < ε) {r : ℕ} (hr3 : 3 ≤ r)
    (hhε : stepH a r < ε / 8) {c : Fin 6 → ℕ} {P Q : ℕ} (hrun : IsMaxRun ε (stepH a r) r c P Q) :
    NearEdge (2 * ε) (segX (stepH a r) c P (stepH a r * (P - 1 / 2)))
      (segY (stepH a r) c P (stepH a r * (P - 1 / 2))) := by
  have hh := s3a_stepH_pos ha hr3
  by_cases hPk : P = kMin c
  · -- 触及自然支集端点：$k=k_-$ 时某 $x_i=0$，端点处该角为 $-h/2$
    obtain ⟨i, hi⟩ := foldX_kMin_eq_zero (stepH a r) c
    rw [← hPk] at hi
    refine Or.inl ⟨i, Or.inl ?_⟩
    unfold segX
    rw [hi]
    linarith
  · -- 外侧相邻整数仍在求和支集内：段的终止因第 $P-1$ 项某角落入 $\varepsilon$ 邻域
    have hlt : kMin c < P := lt_of_le_of_ne hrun.2.1 (Ne.symm hPk)
    have hne := run_left_outer_near hε hh hhε hrun hlt
    obtain ⟨m, rfl⟩ : ∃ m, P = m + 1 := ⟨P - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hne
    obtain ⟨hX, hY⟩ := s3a_step_back hh (by linarith) (hrun.2.2.2.1 (m + 1) le_rfl hrun.1).2
    rcases hne with ⟨i, hi⟩ | ⟨j, hj⟩
    · refine Or.inl ⟨i, ?_⟩
      have e := hX i
      unfold segX
      rcases hi with hi | hi
      · left; nlinarith
      · right; nlinarith
    · refine Or.inr ⟨j, ?_⟩
      have e := hY j
      unfold segY
      rcases hj with hj | hj
      · left; nlinarith
      · right; nlinarith

/-- 同上（右端点 $x=h(Q+1/2)$）。 -/
theorem seg_right_end_near {a : ℕ} (ha : 1 ≤ a) {ε : ℝ} (hε : 0 < ε) {r : ℕ} (hr3 : 3 ≤ r)
    (hhε : stepH a r < ε / 8) {c : Fin 6 → ℕ} {P Q : ℕ} (hrun : IsMaxRun ε (stepH a r) r c P Q) :
    NearEdge (2 * ε) (segX (stepH a r) c P (stepH a r * (Q + 1 / 2)))
      (segY (stepH a r) c P (stepH a r * (Q + 1 / 2))) := by
  have hh := s3a_stepH_pos ha hr3
  obtain ⟨hXQ, hYQ⟩ := s3a_fold_run hh (by linarith) hrun hrun.1 le_rfl
  by_cases hQk : Q = kMax r c
  · -- 触及自然支集端点：$k=k_+$ 时某 $y_j=0$，或 $k=r-2$ 且 $y_4=2h$
    have hsmall : 2 * stepH a r < π := by
      obtain ⟨hX, -⟩ := s3a_not_nearEdge (hrun.2.2.2.1 P le_rfl hrun.1).2
      have := hX 0
      linarith
    rcases foldY_kMax ha hr3 hsmall c with ⟨j, hj⟩ | ⟨hk, hy⟩
    · refine Or.inr ⟨j.castSucc, Or.inl ?_⟩
      rw [← hQk] at hj
      have e := hYQ j.castSucc
      unfold segY
      nlinarith
    · refine Or.inr ⟨3, Or.inl ?_⟩
      rw [← hk, ← hQk] at hy
      have e := hYQ 3
      unfold segY
      nlinarith
  · -- 外侧相邻整数仍在求和支集内：段的终止因第 $Q+1$ 项某角落入 $\varepsilon$ 邻域
    have hlt : Q < kMax r c := lt_of_le_of_ne hrun.2.2.1 hQk
    have hne := run_right_outer_near hε hh hhε hrun hlt
    obtain ⟨hX, hY⟩ := s3a_step_fwd hh (by linarith) (hrun.2.2.2.1 Q hrun.1 le_rfl).2
    rcases hne with ⟨i, hi⟩ | ⟨j, hj⟩
    · refine Or.inl ⟨i, ?_⟩
      have e := hX i
      have e' := hXQ i
      unfold segX
      rcases hi with hi | hi
      · left; nlinarith
      · right; nlinarith
    · refine Or.inr ⟨j, ?_⟩
      have e := hY j
      have e' := hYQ j
      unfold segY
      rcases hj with hj | hj
      · left; nlinarith
      · right; nlinarith

/-! ### 第 203 至 209 行：相邻项比与交错号 -/

theorem s3a_qFact_succ (h : ℝ) (n : ℕ) : qFact h (n + 1) = qFact h n * qInt h (n + 1) := by
  unfold qFact
  rw [Finset.prod_Icc_succ_top (by omega)]

/-- $1\le m<r$ 时 $\sin(mh)\ne0$（由 `abs_sin_ge`）。 -/
theorem s3a_sin_mul_ne_zero {a r m : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) (hcop : Nat.Coprime a r)
    (hm1 : 1 ≤ m) (hm : m < r) : Real.sin (m * stepH a r) ≠ 0 := by
  have hs := abs_sin_ge hr hr3 hcop hm1 hm
  have hr1 : (1 : ℝ) < r := by exact_mod_cast (by omega : 1 < r)
  have hpos : 0 < Real.sin (π / r) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by linarith)) (div_lt_self Real.pi_pos hr1)
  intro h0
  rw [h0, abs_zero] at hs
  linarith

theorem s3a_qFact_ne_zero {a r n : ℕ} (ha : 1 ≤ a) (hr : Odd r) (hr3 : 3 ≤ r)
    (hcop : Nat.Coprime a r) (hn : n < r) : qFact (stepH a r) n ≠ 0 := by
  have hs := sin_h_ne_zero ha hr hr3 hcop
  have hq := abs_qFact (stepH a r) hs n
  have hu : 0 < |2 * Real.sin (stepH a r)| := abs_pos.mpr (mul_ne_zero two_ne_zero hs)
  have hpos : 0 < |qFact (stepH a r) n| := by
    rw [hq]
    exact div_pos (fProd_pos hr hr3 hcop hn) (pow_pos hu n)
  exact abs_pos.mp hpos

/-- $\prod_i\sin(m_ih)/\sin h$ 形式的乘积：把 $[m]=\sin(mh)/\sin h$ 的分母提出。 -/
theorem s3a_prod_qInt {ι : Type*} [Fintype ι] (h : ℝ) (m : ι → ℕ) (θ : ι → ℝ)
    (hθ : ∀ i, (m i : ℝ) * h = θ i) :
    ∏ i, qInt h (m i) = (∏ i, Real.sin (θ i)) / Real.sin h ^ Fintype.card ι := by
  unfold qInt
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  simp only [hθ]

/-- 「由 (3.1) 约去公因子，得相邻项之比
$-t_{k+1}/t_k=\sin(hk+2h)\prod_j\sin(hQ_j-hk)/\prod_i\sin(hk-hT_i+h)$」。 -/
theorem racahTerm_succ_ratio {a r : ℕ} (ha : 1 ≤ a) (hr : Odd r) (hr3 : 3 ≤ r)
    (hcop : Nat.Coprime a r) {c : Fin 6 → ℕ} (hc : Admissible r c) {k : ℕ} (hk0 : kMin c ≤ k)
    (hk1 : k + 1 ≤ kMax r c) :
    -(racahTerm (stepH a r) c (k + 1) / racahTerm (stepH a r) c k) =
      Real.sin (stepH a r * k + 2 * stepH a r) *
          (∏ j : Fin 3, Real.sin (stepH a r * qHalf c j - stepH a r * k)) /
        ∏ i, Real.sin (stepH a r * k - stepH a r * tHalf c i + stepH a r) := by
  obtain ⟨hkT, -, hk1r, -, -, hkTi, hQk0, -, -⟩ := s3a_bounds hr3 hc hk0 (by omega : k ≤ kMax r c)
  obtain ⟨-, hkQ', hk2r, -, -, hkTi', hQk, -, -⟩ := s3a_bounds hr3 hc (by omega : kMin c ≤ k + 1) hk1
  have hs := sin_h_ne_zero ha hr hr3 hcop
  have htk := racahTerm_ne_zero ha hr hr3 hcop hc hk0 (by omega : k ≤ kMax r c)
  have hD : racahD (stepH a r) c ≠ 0 := left_ne_zero_of_mul htk
  have hqf : ∀ n, n < r → qFact (stepH a r) n ≠ 0 := fun n hn => s3a_qFact_ne_zero ha hr hr3 hcop hn
  -- 阶乘的递推：$[k+2]!=[k+1]![k+2]$，$[k+1-T_i]!=[k-T_i]![k+1-T_i]$，$[Q_j-k]!=[Q_j-k-1]![Q_j-k]$
  have e1 : qFact (stepH a r) (k + 1 + 1) = qFact (stepH a r) (k + 1) * qInt (stepH a r) (k + 2) :=
    s3a_qFact_succ _ _
  have e2 : ∀ i, qFact (stepH a r) (k + 1 - tHalf c i) =
      qFact (stepH a r) (k - tHalf c i) * qInt (stepH a r) (k + 1 - tHalf c i) := by
    intro i
    rw [show k + 1 - tHalf c i = (k - tHalf c i) + 1 by have := hkT i; omega, s3a_qFact_succ]
  have e3 : ∀ j, qFact (stepH a r) (qHalf c j - k) =
      qFact (stepH a r) (qHalf c j - (k + 1)) * qInt (stepH a r) (qHalf c j - k) := by
    intro j
    rw [show qHalf c j - k = (qHalf c j - (k + 1)) + 1 by have := hkQ' j; omega, s3a_qFact_succ]
  -- $[m]=\sin(mh)/\sin h$，把三组乘积写成正弦
  have pv : ∏ i, qInt (stepH a r) (k + 1 - tHalf c i) =
      (∏ i, Real.sin (stepH a r * k - stepH a r * tHalf c i + stepH a r)) /
        Real.sin (stepH a r) ^ 4 := by
    rw [s3a_prod_qInt _ _ (fun i => stepH a r * k - stepH a r * tHalf c i + stepH a r)
      (fun i => by rw [Nat.cast_sub (by have := hkT i; omega)]; push_cast; ring),
      Fintype.card_fin]
  have pw : ∏ j, qInt (stepH a r) (qHalf c j - k) =
      (∏ j : Fin 3, Real.sin (stepH a r * qHalf c j - stepH a r * k)) / Real.sin (stepH a r) ^ 3 := by
    rw [s3a_prod_qInt _ _ (fun j : Fin 3 => stepH a r * qHalf c j - stepH a r * k)
      (fun j => by rw [Nat.cast_sub (by have := hkQ' j; omega)]; ring),
      Fintype.card_fin]
  have pu : qInt (stepH a r) (k + 2) = Real.sin (stepH a r * k + 2 * stepH a r) / Real.sin (stepH a r) := by
    unfold qInt; push_cast; ring_nf
  have hv : ∏ i, Real.sin (stepH a r * k - stepH a r * tHalf c i + stepH a r) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    have := s3a_sin_mul_ne_zero hr hr3 hcop (m := k + 1 - tHalf c i) (by have := hkT i; omega)
      (by have := hkTi' i; omega)
    rwa [Nat.cast_sub (by have := hkT i; omega), show (((k + 1 : ℕ) : ℝ) - tHalf c i) * stepH a r =
      stepH a r * k - stepH a r * tHalf c i + stepH a r by push_cast; ring] at this
  have hw : ∏ j : Fin 3, Real.sin (stepH a r * qHalf c j - stepH a r * k) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    have := s3a_sin_mul_ne_zero hr hr3 hcop (m := qHalf c j - k) (by have := hkQ' j; omega)
      (hQk0 j)
    rwa [Nat.cast_sub (by have := hkQ' j; omega), show ((qHalf c j : ℝ) - k) * stepH a r =
      stepH a r * qHalf c j - stepH a r * k by ring] at this
  have hA : qFact (stepH a r) (k + 1) ≠ 0 := hqf _ hk1r
  have hB : ∏ i, qFact (stepH a r) (k - tHalf c i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hqf _ (hkTi i)
  have hC : ∏ j, qFact (stepH a r) (qHalf c j - (k + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => hqf _ (by have := hQk j; omega)
  unfold racahTerm
  rw [mul_div_mul_left _ _ hD]
  unfold racahInner
  simp only [e1, e2, e3, Finset.prod_mul_distrib, pv, pw, pu]
  field_simp
  ring

/-- 「将首因子写作 $-\sin(-hk-2h)$。八个未折叠角与对应代表之差总计为 $-3\pi$，恰好在正弦商中产生一个负号将其
抵消」：$S=3\pi$、移位后的折叠角在 $(0,\pi)$ 中时，比值等于折叠角的正弦商。 -/
theorem ratio_eq_folded {h : ℝ} {r : ℕ} {c : Fin 6 → ℕ} (hc : Admissible r c) (k : ℕ)
    (hS : totalAngle (foldX h c k) (foldY h c k) = 3 * π)
    (hx : ∀ i, foldX h c k i + h < π) (hy : 2 * h < foldY h c k 3) :
    Real.sin (h * k + 2 * h) * (∏ j : Fin 3, Real.sin (h * qHalf c j - h * k)) /
        ∏ i, Real.sin (h * k - h * tHalf c i + h) =
      Real.sin (foldY h c k 3 - 2 * h) * (∏ j : Fin 3, Real.sin (foldY h c k j.castSucc)) /
        ∏ i, Real.sin (foldX h c k i + h) := by
  -- 折叠角 = 未折叠角 − nπ，正弦各差一个 $(-1)^n$
  set nX : Fin 4 → ℤ := fun i => toIcoDiv Real.pi_pos 0 (xAng h c k i) with hnX
  set nY : Fin 4 → ℤ := fun j => toIcoDiv Real.pi_pos 0 (yAng h c k j) with hnY
  have hfX : ∀ i, foldX h c k i = xAng h c k i - nX i * π := fun i => s3a_reducePi_eq _
  have hfY : ∀ j, foldY h c k j = yAng h c k j - nY j * π := fun j => s3a_reducePi_eq _
  have sX : ∀ i, Real.sin (foldX h c k i + h) =
      (-1) ^ nX i * Real.sin (h * k - h * tHalf c i + h) := by
    intro i
    rw [hfX i, ← Real.sin_sub_int_mul_pi]
    congr 1
    simp only [xAng]
    ring
  have sY : ∀ j : Fin 3, Real.sin (foldY h c k j.castSucc) =
      (-1) ^ nY j.castSucc * Real.sin (h * qHalf c j - h * k) := by
    intro j
    rw [hfY j.castSucc, ← Real.sin_sub_int_mul_pi]
    congr 1
    fin_cases j <;> simp [yAng] <;> ring
  -- 首因子写作 $-\sin(-hk-2h)$
  have sY3 : Real.sin (foldY h c k 3 - 2 * h) = -((-1) ^ nY 3 * Real.sin (h * k + 2 * h)) := by
    rw [hfY 3, show -((-1 : ℝ) ^ nY 3 * Real.sin (h * k + 2 * h)) =
      (-1) ^ nY 3 * Real.sin (-(h * k + 2 * h)) by rw [Real.sin_neg]; ring,
      ← Real.sin_sub_int_mul_pi]
    congr 1
    simp [yAng]
    ring
  -- 八个差共计 $-3\pi$：$\sum n=-3$
  have hsum : (∑ i, nX i + ∑ j, nY j : ℤ) = -3 := by
    have h0 := sum_angles_eq_zero hc h k
    unfold totalAngle at hS
    simp only [hfX, hfY, Finset.sum_sub_distrib, ← Finset.sum_mul] at hS
    have hR : ((∑ i, nX i + ∑ j, nY j : ℤ) : ℝ) * π = -3 * π := by push_cast; linarith
    have := mul_right_cancel₀ Real.pi_ne_zero hR
    exact_mod_cast this
  set u : ℝ := (-1) ^ nX 0 * (-1) ^ nX 1 * (-1) ^ nX 2 * (-1) ^ nX 3 with hu
  set v : ℝ := (-1) ^ nY 0 * (-1) ^ nY 1 * (-1) ^ nY 2 * (-1) ^ nY 3 with hv
  have hm1 : (-1 : ℝ) ≠ 0 := by norm_num
  have huv : u * v = -1 := by
    simp only [hu, hv, ← zpow_add₀ hm1]
    simp only [Fin.sum_univ_four] at hsum
    rw [show nX 0 + nX 1 + nX 2 + nX 3 + (nY 0 + nY 1 + nY 2 + nY 3) = -3 by linarith]
    norm_num
  have huu : u * u = 1 := by
    simp only [hu, ← zpow_add₀ hm1]
    rw [← two_mul, zpow_mul]
    norm_num
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at huu
    exact zero_ne_one huu
  have hvu : -v = u := by linear_combination (-u) * huv + v * huu
  simp only [Fin.prod_univ_three, Fin.prod_univ_four, sX, sY, sY3]
  simp only [Fin.castSucc_zero, show ((1 : Fin 3).castSucc : Fin 4) = 1 from rfl,
    show ((2 : Fin 3).castSucc : Fin 4) = 2 from rfl]
  rw [show ∀ A B0 B1 B2 C0 C1 C2 C3 : ℝ,
      -((-1) ^ nY 3 * A) * ((-1) ^ nY 0 * B0 * ((-1) ^ nY 1 * B1) * ((-1) ^ nY 2 * B2)) /
        ((-1) ^ nX 0 * C0 * ((-1) ^ nX 1 * C1) * ((-1) ^ nX 2 * C2) * ((-1) ^ nX 3 * C3)) =
      (-v) * (A * (B0 * B1 * B2)) / (u * (C0 * C1 * C2 * C3)) by intros; rw [hu, hv]; ring_nf,
    hvu, mul_div_mul_left _ _ hu0]

/-- 「而移位后的折叠角均在 $(0,\pi)$ 中，故右端为正」。前提 $h\ge0$（原稿 $h=2\pi a/r>0$）：
没有它时 $y_4-2h$ 可以超过 $\pi$，首个正弦变负。 -/
theorem folded_ratio_pos {h : ℝ} (hh : 0 ≤ h) {c : Fin 6 → ℕ} {k : ℕ}
    (hx0 : ∀ i, 0 < foldX h c k i + h) (hx : ∀ i, foldX h c k i + h < π)
    (hy0 : ∀ j : Fin 3, 0 < foldY h c k j.castSucc) (hy : 2 * h < foldY h c k 3) :
    0 < Real.sin (foldY h c k 3 - 2 * h) * (∏ j : Fin 3, Real.sin (foldY h c k j.castSucc)) /
        ∏ i, Real.sin (foldX h c k i + h) := by
  have hY := fun j => (s3a_reducePi_mem (yAng h c k j)).2
  refine div_pos (mul_pos ?_ (Finset.prod_pos fun j _ => ?_)) (Finset.prod_pos fun i _ => ?_)
  · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by have := hY 3; unfold foldY; linarith)
  · exact Real.sin_pos_of_pos_of_lt_pi (hy0 j) (hY j.castSucc)
  · exact Real.sin_pos_of_pos_of_lt_pi (hx0 i) (hx i)

/-- 「同一连续段内 $t_k$ 仅差交替符号，公共相位可整体提出」。 -/
theorem racahTerm_run_sign {a : ℕ} (ha : 1 ≤ a) {ε : ℝ} (hε : 0 < ε) {r : ℕ} (hr : Odd r)
    (hr3 : 3 ≤ r) (hcop : Nat.Coprime a r) (hhε : stepH a r < ε / 8) {c : Fin 6 → ℕ}
    (hc : Admissible r c) {P Q : ℕ} (hrun : IsMaxRun ε (stepH a r) r c P Q) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ k, P ≤ k → k ≤ Q →
      racahTerm (stepH a r) c k = σ * (-1) ^ k * |racahTerm (stepH a r) c k| := by
  have hh := s3a_stepH_pos ha hr3
  set t : ℕ → ℝ := fun k => racahTerm (stepH a r) c k with ht
  have htne : ∀ k, P ≤ k → k ≤ Q → t k ≠ 0 := fun k hPk hkQ =>
    racahTerm_ne_zero ha hr hr3 hcop hc (le_trans hrun.2.1 hPk) (le_trans hkQ hrun.2.2.1)
  -- 段内相邻项之比为负：相邻项比（`racahTerm_succ_ratio`）等于折叠角的正弦商（`ratio_eq_folded`），后者为正（`folded_ratio_pos`）
  have hstep : ∀ k, P ≤ k → k < Q → 0 < -(t (k + 1) / t k) := by
    intro k hPk hkQ
    have hR := hrun.2.2.2.1 k hPk hkQ.le
    obtain ⟨hX, hY⟩ := s3a_not_nearEdge hR.2
    simp only [ht]
    rw [racahTerm_succ_ratio ha hr hr3 hcop hc (le_trans hrun.2.1 hPk) (le_trans hkQ hrun.2.2.1),
      ratio_eq_folded hc k hR.1 (fun i => by linarith [hX i]) (by linarith [hY 3])]
    exact folded_ratio_pos hh.le (fun i => by linarith [(hX i).1])
      (fun i => by linarith [(hX i).2]) (fun j => by linarith [(hY j.castSucc).1])
      (by linarith [(hY 3).1])
  -- $s_k=(-1)^kt_k$ 在段内同号
  have hsame : ∀ k, P ≤ k → k ≤ Q → 0 < ((-1) ^ P * t P) * ((-1) ^ k * t k) := by
    intro k hPk hkQ
    induction k, hPk using Nat.le_induction with
    | base =>
      have := htne P le_rfl hkQ
      have h1 : ((-1 : ℝ) ^ P) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      nlinarith [sq_pos_of_ne_zero this]
    | succ k hPk ih =>
      have ih' := ih (by omega)
      have hpos := hstep k hPk (by omega)
      have hk0 := htne k hPk (by omega)
      have e : (-1 : ℝ) ^ (k + 1) * t (k + 1) = ((-1) ^ k * t k) * (-(t (k + 1) / t k)) := by
        field_simp
        ring
      rw [e, ← mul_assoc]
      exact mul_pos ih' hpos
  have hsq : ∀ k : ℕ, (-1 : ℝ) ^ k * (-1) ^ k = 1 := fun k => by rw [← mul_pow]; norm_num
  have habs1 : ∀ k : ℕ, |(-1 : ℝ) ^ k| = 1 := fun k => by simp
  rcases lt_or_gt_of_ne (mul_ne_zero (pow_ne_zero P (by norm_num : (-1 : ℝ) ≠ 0))
      (htne P le_rfl hrun.1)) with hneg | hpos
  · refine ⟨-1, Or.inr rfl, fun k hPk hkQ => ?_⟩
    have hk := hsame k hPk hkQ
    have hsk : (-1) ^ k * t k < 0 := by nlinarith
    have habs : |t k| = -((-1) ^ k * t k) := by
      rw [← abs_of_neg hsk, abs_mul, habs1, one_mul]
    show t k = -1 * (-1) ^ k * |t k|
    rw [habs]
    linear_combination (-(t k)) * hsq k
  · refine ⟨1, Or.inl rfl, fun k hPk hkQ => ?_⟩
    have hk := hsame k hPk hkQ
    have hsk : 0 < (-1) ^ k * t k := by nlinarith
    have habs : |t k| = (-1) ^ k * t k := by
      rw [← abs_of_pos hsk, abs_mul, habs1, one_mul]
    show t k = 1 * (-1) ^ k * |t k|
    rw [habs]
    linear_combination (-(t k)) * hsq k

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
    (by unfold stepH; positivity)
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

/-- 换元后的核：$u/(e^{2\pi u}-1)\le e^{-\pi u}/(2\pi)$（$u>0$）。由 $e^x-1\ge xe^{x/2}$（即 $2\sinh(x/2)\ge x$）。 -/
theorem s3b2_kernel_u_le {u : ℝ} (hu : 0 < u) :
    u / (Real.exp (2 * π * u) - 1) ≤ Real.exp (-π * u) / (2 * π) := by
  have hpu : 0 < π * u := by positivity
  have hsinh : π * u ≤ Real.sinh (π * u) := Real.self_le_sinh_iff.mpr hpu.le
  rw [Real.sinh_eq, Real.exp_neg] at hsinh
  have hx : Real.exp (2 * π * u) = Real.exp (π * u) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hEinv : Real.exp (-π * u) = (Real.exp (π * u))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have hE1 : 1 < Real.exp (π * u) := by
    linarith [Real.add_one_lt_exp hpu.ne']
  have hE0 : 0 < Real.exp (π * u) := Real.exp_pos _
  have hD : 0 < Real.exp (π * u) ^ 2 - 1 := by nlinarith
  have hmul : (Real.exp (π * u))⁻¹ * (Real.exp (π * u) ^ 2 - 1)
      = Real.exp (π * u) - (Real.exp (π * u))⁻¹ := by
    field_simp
  rw [hx, hEinv, div_le_div_iff₀ hD (by positivity), hmul]
  nlinarith

/-- 换元后的末项界：$\|(F(z+ihu)-F(z-ihu))/(e^{2\pi u}-1)\|\le(Mh/\pi)e^{-\pi u}$（$u>0$）。 -/
theorem s3b2_tail_u_le {F : ℂ → ℂ} {M h : ℝ} (hh : 0 < h) {z : ℂ}
    (hF : ∀ s : ℝ, ∃ d, HasDerivAt F d (z + s * Complex.I) ∧ ‖d‖ ≤ M) {u : ℝ} (hu : 0 < u) :
    ‖(F (z + ((h * u : ℝ) : ℂ) * Complex.I) - F (z - ((h * u : ℝ) : ℂ) * Complex.I)) /
        ((Real.exp (2 * π * u) : ℂ) - 1)‖ ≤ M * h / π * Real.exp (-π * u) := by
  have hM : 0 ≤ M := by
    obtain ⟨d, -, hd⟩ := hF 0
    exact (norm_nonneg d).trans hd
  have hnum := norm_sub_conj_le hF (by positivity : (0 : ℝ) ≤ h * u)
  have hD : 0 < Real.exp (2 * π * u) - 1 := by
    have h2 : 0 < 2 * π * u := by positivity
    linarith [Real.add_one_lt_exp h2.ne']
  have hden : ‖((Real.exp (2 * π * u) : ℂ) - 1)‖ = Real.exp (2 * π * u) - 1 := by
    rw [show ((Real.exp (2 * π * u) : ℂ) - 1) = ((Real.exp (2 * π * u) - 1 : ℝ) : ℂ) by
        push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD]
  rw [norm_div, hden]
  have hker := s3b2_kernel_u_le hu
  calc _ ≤ 2 * (h * u) * M / (Real.exp (2 * π * u) - 1) :=
        div_le_div_of_nonneg_right hnum hD.le
    _ = 2 * h * M * (u / (Real.exp (2 * π * u) - 1)) := by ring
    _ ≤ 2 * h * M * (Real.exp (-π * u) / (2 * π)) :=
        mul_le_mul_of_nonneg_left hker (mul_nonneg (mul_nonneg zero_le_two hh.le) hM)
    _ = M * h / π * Real.exp (-π * u) := by
        field_simp

/-- 「及换元 $v=hu$，末尾积分绝对收敛……且一致为 $O(h)$」：末项不超过 $Mh/\pi^2$。
由 $|F(z+iv)-F(z-iv)|\le2vM$ 与 $e^x-1\ge xe^{x/2}$ 得 $\int_0^\infty u/(e^{2\pi u}-1)\,du\le1/(2\pi^2)$。
精确值 $\int_0^\infty u/(e^{2\pi u}-1)\,du=1/24$ 给出更紧的 $Mh/12$，证明需要 $\zeta(2)$，这里不用。 -/
theorem hFn_tail_le {F : ℂ → ℂ} {M h : ℝ} (hh : 0 < h) {z : ℂ}
    (hF : ∀ s : ℝ, ∃ d, HasDerivAt F d (z + s * Complex.I) ∧ ‖d‖ ≤ M) :
    ‖Complex.I / h * ∫ v in Ioi (0 : ℝ),
        (F (z + v * Complex.I) - F (z - v * Complex.I)) / (Real.exp (2 * π * v / h) - 1)‖ ≤
      M * h / π ^ 2 := by
  -- 换元 v = h u：尺度 h 由换元得出
  have hsub := integral_comp_mul_left_Ioi' (fun v : ℝ =>
      (F (z + v * Complex.I) - F (z - v * Complex.I)) / (Real.exp (2 * π * v / h) - 1)) 0 hh
  rw [mul_zero] at hsub
  have hexp : ∀ u : ℝ, 2 * π * (h * u) / h = 2 * π * u := fun u => by
    field_simp
  simp only [hexp] at hsub
  rw [← hsub, Complex.real_smul, ← mul_assoc,
    div_mul_cancel₀ _ (by exact_mod_cast hh.ne' : (h : ℂ) ≠ 0), norm_mul, Complex.norm_I, one_mul]
  have hint : IntegrableOn (fun u : ℝ => M * h / π * Real.exp (-π * u)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 Real.pi_pos).const_mul _
  have hbound := norm_integral_le_of_norm_le hint
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall
      fun u (hu : 0 < u) => s3b2_tail_u_le hh hF hu))
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith [Real.pi_pos] : -π < 0) 0,
    mul_zero, Real.exp_zero] at hbound
  refine hbound.trans (le_of_eq ?_)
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
  have hh := s3b2_stepH_pos ha hr3
  unfold pFn
  rw [hFn_lattice_sum hε hh hhε hrun hPk hkQ, Complex.exp_sum]
  induction k, hPk using Nat.le_induction with
  | base => simp
  | succ k hPk ih =>
    have htk : racahTerm (stepH a r) c k ≠ 0 :=
      racahTerm_ne_zero ha hr hr3 hcop hc (hrun.2.1.trans hPk) (by have := hrun.2.2.1; omega)
    have hlat := fZero_lattice ha hε hr hr3 hcop hhε hc hrun hPk (by omega : k < Q)
    have hz : (((stepH a r * k : ℝ)) : ℂ) = (stepH a r : ℂ) * k := by push_cast; ring
    have hratio : 0 < |racahTerm (stepH a r) c (k + 1) / racahTerm (stepH a r) c k| :=
      abs_pos.mpr (div_ne_zero (racahTerm_ne_zero ha hr hr3 hcop hc (by have := hrun.2.1; omega)
        (by have := hrun.2.2.1; omega)) htk)
    rw [Finset.prod_Ico_succ_top hPk, ← mul_assoc, ih (by omega), hz, hlat, ← Complex.ofReal_exp,
      Real.exp_log hratio, ← Complex.ofReal_mul, abs_div,
      mul_div_cancel₀ _ (abs_ne_zero.mpr htk)]

/-- 「原连续段之和的模等于 $\left|\sum_{k=P}^Q(-1)^kp(hk)\right|$」。 -/
theorem run_sum_abs_eq {a : ℕ} (ha : 1 ≤ a) {ε : ℝ} (hε : 0 < ε) {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r)
    (hcop : Nat.Coprime a r) (hhε : stepH a r < ε / 8) {c : Fin 6 → ℕ} (hc : Admissible r c)
    {P Q : ℕ} (hrun : IsMaxRun ε (stepH a r) r c P Q) :
    |∑ k ∈ Finset.Icc P Q, racahTerm (stepH a r) c k| =
      ‖∑ k ∈ Finset.Icc P Q, (-1 : ℂ) ^ k * pFn (stepH a r) c P (stepH a r * k : ℝ)‖ := by
  obtain ⟨σ, hσ, hsign⟩ := racahTerm_run_sign ha hε hr hr3 hcop hhε hc hrun
  have hp : ∑ k ∈ Finset.Icc P Q, (-1 : ℂ) ^ k * pFn (stepH a r) c P (stepH a r * k : ℝ) =
      ((∑ k ∈ Finset.Icc P Q, (-1 : ℝ) ^ k * |racahTerm (stepH a r) c k| : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hPk, hkQ⟩ := Finset.mem_Icc.mp hk
    rw [pFn_lattice ha hε hr hr3 hcop hhε hc hrun hPk hkQ]
    push_cast; rfl
  have ht : ∑ k ∈ Finset.Icc P Q, racahTerm (stepH a r) c k =
      σ * ∑ k ∈ Finset.Icc P Q, (-1 : ℝ) ^ k * |racahTerm (stepH a r) c k| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hPk, hkQ⟩ := Finset.mem_Icc.mp hk
    conv_lhs => rw [hsign k hPk hkQ]
    ring
  rw [hp, Complex.norm_real, Real.norm_eq_abs, ht, abs_mul]
  rcases hσ with rfl | rfl <;> simp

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
  unfold Admissible Tri faceSum
  decide

theorem s3a_wit_tHalf : tHalf ![272, 114, 210, 298, 154, 300] = ![298, 363, 356, 331] := by
  funext i
  fin_cases i <;> rfl

theorem s3a_wit_qHalf : qHalf ![272, 114, 210, 298, 154, 300] = ![389, 540, 419] := by
  funext j
  fin_cases j <;> rfl

theorem s3a_wit_kMin : kMin ![272, 114, 210, 298, 154, 300] = 363 := by
  unfold kMin
  rw [s3a_wit_tHalf]
  rfl

theorem s3a_wit_kMax : kMax 401 ![272, 114, 210, 298, 154, 300] = 389 := by
  unfold kMax
  rw [s3a_wit_qHalf]
  rfl

/-- 以 $\pi/401$ 为单位：$a\in[0,401)$ 时 $a\pi/401+n\pi$ 归约成 $a\pi/401$。 -/
theorem s3a_wit_reduce {t a : ℝ} (n : ℤ) (h0 : 0 ≤ a) (h1 : a < 401) (ht : t = a * π / 401 + n * π) :
    reducePi t = a * π / 401 :=
  s3a_reducePi_eq_of n (by positivity) (by
    have := Real.pi_pos
    rw [div_lt_iff₀ (by norm_num)]
    nlinarith) ht

/-- $372\le k\le380$ 时第 $k$ 项的八个折叠角（单位 $\pi/401$）：$x=4(k-T_i)$，
$y_1=4(389-k)$，$y_2=4(540-k)-401$，$y_3=4(419-k)$，$y_4=1604-4k$。 -/
theorem s3a_wit_fold {k : ℕ} (hk1 : 372 ≤ k) (hk2 : k ≤ 380) :
    foldX (stepH 2 401) ![272, 114, 210, 298, 154, 300] k =
        ![(4 * k - 1192) * π / 401, (4 * k - 1452) * π / 401, (4 * k - 1424) * π / 401,
          (4 * k - 1324) * π / 401] ∧
      foldY (stepH 2 401) ![272, 114, 210, 298, 154, 300] k =
        ![(1556 - 4 * k) * π / 401, (1759 - 4 * k) * π / 401, (1676 - 4 * k) * π / 401,
          (1604 - 4 * k) * π / 401] := by
  have k1 : (372 : ℝ) ≤ k := by exact_mod_cast hk1
  have k2 : (k : ℝ) ≤ 380 := by exact_mod_cast hk2
  refine ⟨funext fun i => ?_, funext fun j => ?_⟩
  · unfold foldX xAng stepH
    rw [s3a_wit_tHalf]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
      refine s3a_wit_reduce 0 (by linarith) (by linarith) ?_ <;> push_cast <;> ring
  · unfold foldY yAng stepH
    rw [s3a_wit_qHalf]
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
    · refine s3a_wit_reduce 0 (by linarith) (by linarith) ?_; push_cast; ring
    · refine s3a_wit_reduce 1 (by linarith) (by linarith) ?_; push_cast; ring
    · refine s3a_wit_reduce 0 (by linarith) (by linarith) ?_; push_cast; ring
    · refine s3a_wit_reduce (-4) (by linarith) (by linarith) ?_; push_cast; ring

theorem s3a_wit_gt_eps {a : ℝ} (ha : 39 ≤ a) : 3 / 10 < a * π / 401 := by
  have := Real.pi_gt_d2
  rw [lt_div_iff₀ (by norm_num)]
  nlinarith

theorem s3a_wit_lt_pi_sub_eps {a : ℝ} (ha : a ≤ 362) : a * π / 401 < π - 3 / 10 := by
  have := Real.pi_gt_d2
  rw [div_lt_iff₀ (by norm_num)]
  nlinarith

/-- $373\le k\le379$ 时 `RunIdx` 成立：总角 $1203\pi/401=3\pi$，八个角都在 $[40,324]\cdot\pi/401$ 内。 -/
theorem s3a_wit_runIdx {k : ℕ} (hk1 : 373 ≤ k) (hk2 : k ≤ 379) :
    RunIdx (3 / 10) (stepH 2 401) ![272, 114, 210, 298, 154, 300] k := by
  have k1 : (373 : ℝ) ≤ k := by exact_mod_cast hk1
  have k2 : (k : ℝ) ≤ 379 := by exact_mod_cast hk2
  obtain ⟨hX, hY⟩ := s3a_wit_fold (k := k) (by omega) (by omega)
  refine ⟨?_, ?_⟩
  · unfold totalAngle
    rw [hX, hY]
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  · unfold NearEdge
    rw [hX, hY]
    push Not
    refine ⟨fun i => ?_, fun j => ?_⟩
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
        exact ⟨s3a_wit_gt_eps (by linarith), s3a_wit_lt_pi_sub_eps (by linarith)⟩
    · fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
        exact ⟨s3a_wit_gt_eps (by linarith), s3a_wit_lt_pi_sub_eps (by linarith)⟩

/-- $x$ 是 $36\pi/401$ 时它距 $0$ 不超过 $3/10$。 -/
theorem s3a_wit_36_le : (36 : ℝ) * π / 401 ≤ 3 / 10 := by
  have := Real.pi_lt_d2
  rw [div_le_iff₀ (by norm_num)]
  nlinarith

theorem s3a_wit_not_runIdx_372 :
    ¬ RunIdx (3 / 10) (stepH 2 401) ![272, 114, 210, 298, 154, 300] 372 := by
  intro h
  obtain ⟨hX, -⟩ := s3a_wit_fold (k := 372) (by norm_num) (by norm_num)
  apply h.2
  refine Or.inl ⟨1, Or.inl ?_⟩
  rw [hX]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  norm_num
  exact s3a_wit_36_le

theorem s3a_wit_not_runIdx_380 :
    ¬ RunIdx (3 / 10) (stepH 2 401) ![272, 114, 210, 298, 154, 300] 380 := by
  intro h
  obtain ⟨-, hY⟩ := s3a_wit_fold (k := 380) (by norm_num) (by norm_num)
  apply h.2
  refine Or.inr ⟨0, Or.inl ?_⟩
  rw [hY]
  simp only [Matrix.cons_val_zero]
  norm_num
  exact s3a_wit_36_le

/-- 见证：$[373,379]$ 是极大连续段，`IsMaxRun` 可满足。 -/
theorem isMaxRun_witness :
    IsMaxRun (3 / 10) (stepH 2 401) 401 ![272, 114, 210, 298, 154, 300] 373 379 := by
  refine ⟨by norm_num, by rw [s3a_wit_kMin]; norm_num, by rw [s3a_wit_kMax]; norm_num,
    fun k hk1 hk2 => s3a_wit_runIdx hk1 hk2, Or.inr s3a_wit_not_runIdx_372,
    Or.inr s3a_wit_not_runIdx_380⟩

/-- 锚点（假向）：$[373,378]$ 不是极大段，因 $379$ 仍是 `RunIdx`。 -/
theorem not_isMaxRun_witness :
    ¬ IsMaxRun (3 / 10) (stepH 2 401) 401 ![272, 114, 210, 298, 154, 300] 373 378 := by
  intro h
  rcases h.2.2.2.2.2 with h' | h'
  · rw [s3a_wit_kMax] at h'
    norm_num at h'
  · exact h' (s3a_wit_runIdx (by norm_num) (by norm_num))

/-- 锚点：$k=373$ 时 `RunIdx` 成立。 -/
theorem runIdx_anchor_true : RunIdx (3 / 10) (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373 := by
  exact s3a_wit_runIdx le_rfl (by norm_num)

/-- 锚点（假向）：$k=372$ 时 `RunIdx` 不成立，因 $x_1=36\pi/401<\varepsilon$。 -/
theorem runIdx_anchor_false : ¬ RunIdx (3 / 10) (stepH 2 401) ![272, 114, 210, 298, 154, 300] 372 := by
  exact s3a_wit_not_runIdx_372

/-- 锚点：$k=373$ 的折叠角 $x_i$，依次为 $300\pi/401,\ 40\pi/401,\ 68\pi/401,\ 168\pi/401$。 -/
theorem foldX_anchor :
    foldX (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373 0 = 300 * π / 401 ∧
    foldX (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373 1 = 40 * π / 401 ∧
    foldX (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373 2 = 68 * π / 401 ∧
    foldX (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373 3 = 168 * π / 401 := by
  obtain ⟨hX, -⟩ := s3a_wit_fold (k := 373) (by norm_num) (by norm_num)
  rw [hX]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> ring

/-- 锚点：$k=373$ 的折叠角 $y_j$，依次为 $64\pi/401,\ 267\pi/401,\ 184\pi/401,\ 112\pi/401$。 -/
theorem foldY_anchor :
    foldY (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373 0 = 64 * π / 401 ∧
    foldY (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373 1 = 267 * π / 401 ∧
    foldY (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373 2 = 184 * π / 401 ∧
    foldY (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373 3 = 112 * π / 401 := by
  obtain ⟨-, hY⟩ := s3a_wit_fold (k := 373) (by norm_num) (by norm_num)
  rw [hY]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> ring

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
  obtain ⟨hX, -⟩ := s3a_wit_fold (k := 373) (by norm_num) (by norm_num)
  unfold segX
  rw [hX]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  unfold stepH
  refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> ring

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
  obtain ⟨-, hY⟩ := s3a_wit_fold (k := 373) (by norm_num) (by norm_num)
  unfold segY
  rw [hY]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  unfold stepH
  refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> ring

/-- 锚点（真向）：左端点处 $x_1=38\pi/401<\varepsilon$，故 `NearEdge` 成立。 -/
theorem nearEdge_anchor_left :
    NearEdge (3 / 10) (segX (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373
        (stepH 2 401 * (((373 : ℕ) : ℝ) - 1 / 2)))
      (segY (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373
        (stepH 2 401 * (((373 : ℕ) : ℝ) - 1 / 2))) := by
  refine Or.inl ⟨1, Or.inl ?_⟩
  rw [segX_anchor.2.1]
  have := Real.pi_lt_d2
  rw [div_le_iff₀ (by norm_num)]
  nlinarith

/-- 锚点（假向）：$k=373$ 的八个折叠角都离 $0,\pi$ 超过 $\varepsilon$，故 `NearEdge` 不成立。 -/
theorem nearEdge_anchor_interior :
    ¬ NearEdge (3 / 10) (foldX (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373)
      (foldY (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373) := by
  exact runIdx_anchor_true.2

/-- 锚点：$373h\in I=[372.5h,\,379.5h]$，$380h\notin I$（见 `segI`）。 -/
theorem segI_anchor :
    stepH 2 401 * ((373 : ℕ) : ℝ) ∈ segI (stepH 2 401) 373 379 ∧
      stepH 2 401 * ((380 : ℕ) : ℝ) ∉ segI (stepH 2 401) 373 379 := by
  have hh := s3a_stepH_pos (a := 2) (r := 401) (by norm_num) (by norm_num)
  unfold segI
  push_cast
  refine ⟨⟨by nlinarith, by nlinarith⟩, fun h => ?_⟩
  have := h.2
  nlinarith

/-- 正弦的 17 次 Taylor 多项式。 -/
noncomputable def s3b2_sinPoly (x : ℝ) : ℝ :=
  x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 +
    x ^ 13 / 6227020800 - x ^ 15 / 1307674368000 + x ^ 17 / 355687428096000

theorem s3b2_im_taylor (x : ℝ) :
    (∑ m ∈ range 18, ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).im = s3b2_sinPoly x := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, mul_pow]
  have h2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have h4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have e : ∀ k : ℕ, Complex.I ^ (4 * k) = 1 := fun k => by rw [pow_mul, h4, one_pow]
  have i3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, h2]; ring
  simp only [show Complex.I ^ 5 = Complex.I by rw [show 5 = 4 + 1 from rfl, pow_add, h4]; ring,
    show Complex.I ^ 6 = -1 by rw [show 6 = 4 + 2 from rfl, pow_add, h4, h2]; ring,
    show Complex.I ^ 7 = -Complex.I by rw [show 7 = 4 + 3 from rfl, pow_add, h4, i3]; ring,
    show Complex.I ^ 8 = 1 by rw [show 8 = 4 * 2 from rfl, e],
    show Complex.I ^ 9 = Complex.I by rw [show 9 = 4 * 2 + 1 from rfl, pow_add, e]; ring,
    show Complex.I ^ 10 = -1 by rw [show 10 = 4 * 2 + 2 from rfl, pow_add, e, h2]; ring,
    show Complex.I ^ 11 = -Complex.I by rw [show 11 = 4 * 2 + 3 from rfl, pow_add, e, i3]; ring,
    show Complex.I ^ 12 = 1 by rw [show 12 = 4 * 3 from rfl, e],
    show Complex.I ^ 13 = Complex.I by rw [show 13 = 4 * 3 + 1 from rfl, pow_add, e]; ring,
    show Complex.I ^ 14 = -1 by rw [show 14 = 4 * 3 + 2 from rfl, pow_add, e, h2]; ring,
    show Complex.I ^ 15 = -Complex.I by rw [show 15 = 4 * 3 + 3 from rfl, pow_add, e, i3]; ring,
    show Complex.I ^ 16 = 1 by rw [show 16 = 4 * 4 from rfl, e],
    show Complex.I ^ 17 = Complex.I by rw [show 17 = 4 * 4 + 1 from rfl, pow_add, e]; ring,
    h4, i3, h2, pow_one, pow_zero]
  simp [Complex.add_im, Nat.factorial, s3b2_sinPoly, ← Complex.ofReal_pow]
  ring

/-- 正弦的 Taylor 余项：$|\sin x-\text{(17 次多项式)}|\le2|x|^{18}/18!$（由 `Complex.exp_bound'`）。 -/
theorem s3b2_sin_taylor {x : ℝ} (hx : |x| ≤ 9) :
    |Real.sin x - s3b2_sinPoly x| ≤ |x| ^ 18 / (Nat.factorial 18) * 2 := by
  have hb := Complex.exp_bound' (x := (x : ℂ) * Complex.I) (n := 18) (by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    push_cast; linarith)
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at hb
  refine le_trans ?_ hb
  rw [← Complex.exp_ofReal_mul_I_im, ← s3b2_im_taylor, ← Complex.sub_im]
  exact Complex.abs_im_le_norm _


/-- 有理区间夹住 $\sin(k\pi/401)$（$k\le200$，自变量不超过 $\pi/2$）：用 $\pi$ 的 20 位上下界与正弦在
$[0,\pi/2]$ 上的单调性，再用 17 次 Taylor 多项式，误差不超过 $10^{-10}$。 -/
theorem s3b2_sin_npi_bounds (k : ℕ) (hk : k ≤ 200) :
    s3b2_sinPoly (k * 3.14159265358979323846 / 401) - 1 / 10 ^ 10 ≤ Real.sin (k * π / 401) ∧
      Real.sin (k * π / 401) ≤ s3b2_sinPoly (k * 3.14159265358979323847 / 401) + 1 / 10 ^ 10 := by
  have hk' : (k : ℝ) ≤ 200 := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hpl := Real.pi_gt_d20
  have hpu := Real.pi_lt_d20
  have err : ∀ x : ℝ, 0 ≤ x → x ≤ 2 → |x| ^ 18 / (Nat.factorial 18 : ℝ) * 2 ≤ 1 / 10 ^ 10 := by
    intro x h0 h2
    rw [abs_of_nonneg h0]
    have : x ^ 18 ≤ 2 ^ 18 := pow_le_pow_left₀ h0 h2 18
    have hf : (Nat.factorial 18 : ℝ) = 6402373705728000 := by norm_num [Nat.factorial]
    rw [hf]
    nlinarith
  have hxL0 : 0 ≤ (k : ℝ) * 3.14159265358979323846 / 401 := by positivity
  have hxL2 : (k : ℝ) * 3.14159265358979323846 / 401 ≤ 2 := by nlinarith
  have hxU0 : 0 ≤ (k : ℝ) * 3.14159265358979323847 / 401 := by positivity
  have hxU2 : (k : ℝ) * 3.14159265358979323847 / 401 ≤ 2 := by nlinarith
  have hxL : (k : ℝ) * 3.14159265358979323846 / 401 ≤ k * π / 401 := by
    apply div_le_div_of_nonneg_right _ (by norm_num); nlinarith
  have hxU : (k : ℝ) * π / 401 ≤ k * 3.14159265358979323847 / 401 := by
    apply div_le_div_of_nonneg_right _ (by norm_num); nlinarith
  have hxUπ : (k : ℝ) * 3.14159265358979323847 / 401 ≤ π / 2 := by nlinarith
  have sL := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hxL
  have sU := Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) hxUπ hxU
  have tL := s3b2_sin_taylor (x := (k : ℝ) * 3.14159265358979323846 / 401)
    (by rw [abs_of_nonneg hxL0]; linarith)
  have tU := s3b2_sin_taylor (x := (k : ℝ) * 3.14159265358979323847 / 401)
    (by rw [abs_of_nonneg hxU0]; linarith)
  rw [abs_le] at tL tU
  have eL := err _ hxL0 hxL2
  have eU := err _ hxU0 hxU2
  constructor <;> linarith [tL.1, tU.2]

/-- $\exp x$ 的 14 项 Taylor 上界（$|x|\le1$，由 Real.exp_bound）。 -/
theorem s3b2_exp_le_poly {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ ∑ m ∈ range 14, x ^ m / (m.factorial : ℝ) +
      |x| ^ 14 * ((Nat.succ 14 : ℕ) / ((Nat.factorial 14 : ℕ) * (14 : ℕ)) : ℝ) := by
  have := Real.exp_bound hx (n := 14) (by norm_num)
  rw [abs_le] at this
  linarith [this.2]

/-- $\exp x$ 的 14 项 Taylor 下界（$|x|\le1$）。 -/
theorem s3b2_exp_ge_poly {x : ℝ} (hx : |x| ≤ 1) :
    ∑ m ∈ range 14, x ^ m / (m.factorial : ℝ) -
      |x| ^ 14 * ((Nat.succ 14 : ℕ) / ((Nat.factorial 14 : ℕ) * (14 : ℕ)) : ℝ) ≤ Real.exp x := by
  have := Real.exp_bound hx (n := 14) (by norm_num)
  rw [abs_le] at this
  linarith [this.1]

theorem s3b2_prod4_le {a b c d La Lb Lc Ld : ℝ} (h0 : 0 ≤ La) (h1 : 0 ≤ Lb) (h2 : 0 ≤ Lc)
    (h3 : 0 ≤ Ld) (ha : La ≤ a) (hb : Lb ≤ b) (hc : Lc ≤ c) (hd : Ld ≤ d) :
    La * Lb * Lc * Ld ≤ a * b * c * d := by
  have hab := mul_le_mul ha hb h1 (h0.trans ha)
  have habc := mul_le_mul hab hc h2 (mul_nonneg (h0.trans ha) (h1.trans hb))
  exact mul_le_mul habc hd h3 (mul_nonneg (mul_nonneg (h0.trans ha) (h1.trans hb)) (h2.trans hc))

/-- 八个正弦值各有正的上下界时，对数组合 $\log a+\sum\log b-\sum\log e$ 的上下界化成 $\exp$ 与区间端点乘积的比较。 -/
theorem s3b2_log8_bounds {a b c d e f g i La Lb Lc Ld Le Lf Lg Li Ua Ub Uc Ud Ue Uf Ug Ui lo hi : ℝ}
    (ha : La ≤ a ∧ a ≤ Ua) (hb : Lb ≤ b ∧ b ≤ Ub) (hc : Lc ≤ c ∧ c ≤ Uc) (hd : Ld ≤ d ∧ d ≤ Ud)
    (he : Le ≤ e ∧ e ≤ Ue) (hf : Lf ≤ f ∧ f ≤ Uf) (hg : Lg ≤ g ∧ g ≤ Ug) (hi' : Li ≤ i ∧ i ≤ Ui)
    (pa : 0 < La) (pb : 0 < Lb) (pc : 0 < Lc) (pd : 0 < Ld) (pe : 0 < Le) (pf : 0 < Lf)
    (pg : 0 < Lg) (pi' : 0 < Li)
    (hlo : Real.exp lo ≤ La * Lb * Lc * Ld / (Ue * Uf * Ug * Ui))
    (hhi : Ua * Ub * Uc * Ud / (Le * Lf * Lg * Li) ≤ Real.exp hi) :
    lo ≤ Real.log a + (Real.log b + Real.log c + Real.log d) -
        (Real.log e + Real.log f + Real.log g + Real.log i) ∧
      Real.log a + (Real.log b + Real.log c + Real.log d) -
        (Real.log e + Real.log f + Real.log g + Real.log i) ≤ hi := by
  have a0 : 0 < a := pa.trans_le ha.1
  have b0 : 0 < b := pb.trans_le hb.1
  have c0 : 0 < c := pc.trans_le hc.1
  have d0 : 0 < d := pd.trans_le hd.1
  have e0 : 0 < e := pe.trans_le he.1
  have f0 : 0 < f := pf.trans_le hf.1
  have g0 : 0 < g := pg.trans_le hg.1
  have i0 : 0 < i := pi'.trans_le hi'.1
  have hR : Real.log a + (Real.log b + Real.log c + Real.log d) -
      (Real.log e + Real.log f + Real.log g + Real.log i) =
      Real.log (a * b * c * d / (e * f * g * i)) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) d0.ne',
      Real.log_mul (by positivity) c0.ne', Real.log_mul a0.ne' b0.ne',
      Real.log_mul (by positivity) i0.ne', Real.log_mul (by positivity) g0.ne',
      Real.log_mul e0.ne' f0.ne']
    ring
  have hRpos : 0 < a * b * c * d / (e * f * g * i) := by positivity
  have hlow : La * Lb * Lc * Ld / (Ue * Uf * Ug * Ui) ≤ a * b * c * d / (e * f * g * i) :=
    div_le_div₀ (by positivity) (s3b2_prod4_le pa.le pb.le pc.le pd.le ha.1 hb.1 hc.1 hd.1)
      (by positivity) (s3b2_prod4_le e0.le f0.le g0.le i0.le he.2 hf.2 hg.2 hi'.2)
  have hup : a * b * c * d / (e * f * g * i) ≤ Ua * Ub * Uc * Ud / (Le * Lf * Lg * Li) :=
    div_le_div₀ (by linarith [mul_pos (mul_pos (mul_pos pa pb) pc) pd,
        s3b2_prod4_le pa.le pb.le pc.le pd.le ha.1 hb.1 hc.1 hd.1,
        s3b2_prod4_le a0.le b0.le c0.le d0.le ha.2 hb.2 hc.2 hd.2])
      (s3b2_prod4_le a0.le b0.le c0.le d0.le ha.2 hb.2 hc.2 hd.2)
      (by positivity) (s3b2_prod4_le pe.le pf.le pg.le pi'.le he.1 hf.1 hg.1 hi'.1)
  rw [hR]
  exact ⟨(Real.le_log_iff_exp_le hRpos).mpr (hlo.trans hlow),
    (Real.log_le_iff_le_exp hRpos).mpr (hup.trans hhi)⟩

/-- 实轴上八个正弦取正值时，$F_0$ 的实部是八个实对数的组合。 -/
theorem s3b2_fZero_re_real (h : ℝ) (c : Fin 6 → ℕ) (P : ℕ) (x : ℝ)
    (h3 : 0 < Real.sin (foldY h c P 3 - 2 * h - (x - h * P)))
    (h0 : 0 < Real.sin (foldY h c P 0 - (x - h * P)))
    (h1 : 0 < Real.sin (foldY h c P 1 - (x - h * P)))
    (h2 : 0 < Real.sin (foldY h c P 2 - (x - h * P)))
    (g0 : 0 < Real.sin (foldX h c P 0 + h + (x - h * P)))
    (g1 : 0 < Real.sin (foldX h c P 1 + h + (x - h * P)))
    (g2 : 0 < Real.sin (foldX h c P 2 + h + (x - h * P)))
    (g3 : 0 < Real.sin (foldX h c P 3 + h + (x - h * P))) :
    (fZero h c P x).re = Real.log (Real.sin (foldY h c P 3 - 2 * h - (x - h * P))) +
      (Real.log (Real.sin (foldY h c P 0 - (x - h * P))) +
        Real.log (Real.sin (foldY h c P 1 - (x - h * P))) +
        Real.log (Real.sin (foldY h c P 2 - (x - h * P)))) -
      (Real.log (Real.sin (foldX h c P 0 + h + (x - h * P))) +
        Real.log (Real.sin (foldX h c P 1 + h + (x - h * P))) +
        Real.log (Real.sin (foldX h c P 2 + h + (x - h * P))) +
        Real.log (Real.sin (foldX h c P 3 + h + (x - h * P)))) := by
  have eY : ∀ a : ℝ, ((a : ℝ) : ℂ) - ((x : ℂ) - h * P) = ((a - (x - h * P) : ℝ) : ℂ) := fun a => by
    push_cast; ring
  have eX : ∀ a : ℝ, ((a : ℝ) : ℂ) + ((x : ℂ) - h * P) = ((a + (x - h * P) : ℝ) : ℂ) := fun a => by
    push_cast; ring
  have c0 : (Fin.castSucc (0 : Fin 3) : Fin 4) = 0 := rfl
  have c1 : (Fin.castSucc (1 : Fin 3) : Fin 4) = 1 := rfl
  have c2 : (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 := rfl
  rw [s3b2_fZero_eq_args]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, c0, c1, c2, eY, eX]
  rw [s3b2_clog_sin_ofReal h3, s3b2_clog_sin_ofReal h0, s3b2_clog_sin_ofReal h1,
    s3b2_clog_sin_ofReal h2, s3b2_clog_sin_ofReal g0, s3b2_clog_sin_ofReal g1, s3b2_clog_sin_ofReal g2,
    s3b2_clog_sin_ofReal g3]
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]

theorem s3b2_stepH_2_401 : stepH 2 401 = 4 * π / 401 := by
  unfold stepH; push_cast; ring

/-- 真实段 $[373,379]$ 上格点 $hk$（$373\le k\le376$）处 $F_0$ 的实部：八个 $\log\sin(n\pi/401)$ 的组合。 -/
theorem s3b2_anchor_re (k : ℕ) (hk0 : 373 ≤ k) (hk1 : k ≤ 376) :
    (fZero (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373 ((stepH 2 401 * (k : ℝ) : ℝ) : ℂ)).re =
      Real.log (Real.sin ((104 - 4 * ((k : ℝ) - 373)) * π / 401)) +
      (Real.log (Real.sin ((64 - 4 * ((k : ℝ) - 373)) * π / 401)) +
        Real.log (Real.sin ((267 - 4 * ((k : ℝ) - 373)) * π / 401)) +
        Real.log (Real.sin ((184 - 4 * ((k : ℝ) - 373)) * π / 401))) -
      (Real.log (Real.sin ((304 + 4 * ((k : ℝ) - 373)) * π / 401)) +
        Real.log (Real.sin ((44 + 4 * ((k : ℝ) - 373)) * π / 401)) +
        Real.log (Real.sin ((72 + 4 * ((k : ℝ) - 373)) * π / 401)) +
        Real.log (Real.sin ((172 + 4 * ((k : ℝ) - 373)) * π / 401))) := by
  obtain ⟨x0, x1, x2, x3⟩ := foldX_anchor
  obtain ⟨y0, y1, y2, y3⟩ := foldY_anchor
  have hk0' : (373 : ℝ) ≤ k := by exact_mod_cast hk0
  have hk1' : (k : ℝ) ≤ 376 := by exact_mod_cast hk1
  have hs := s3b2_stepH_2_401
  have pos : ∀ a : ℝ, 0 < a → a < 401 → 0 < Real.sin (a * π / 401) := fun a h0 h1 =>
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  set c : Fin 6 → ℕ := ![272, 114, 210, 298, 154, 300]
  have e3 : foldY (stepH 2 401) c 373 3 - 2 * stepH 2 401 -
      (stepH 2 401 * k - stepH 2 401 * ((373 : ℕ) : ℝ)) = (104 - 4 * ((k : ℝ) - 373)) * π / 401 := by
    rw [y3, hs]; push_cast; ring
  have e0 : foldY (stepH 2 401) c 373 0 - (stepH 2 401 * k - stepH 2 401 * ((373 : ℕ) : ℝ)) =
      (64 - 4 * ((k : ℝ) - 373)) * π / 401 := by rw [y0, hs]; push_cast; ring
  have e1 : foldY (stepH 2 401) c 373 1 - (stepH 2 401 * k - stepH 2 401 * ((373 : ℕ) : ℝ)) =
      (267 - 4 * ((k : ℝ) - 373)) * π / 401 := by rw [y1, hs]; push_cast; ring
  have e2 : foldY (stepH 2 401) c 373 2 - (stepH 2 401 * k - stepH 2 401 * ((373 : ℕ) : ℝ)) =
      (184 - 4 * ((k : ℝ) - 373)) * π / 401 := by rw [y2, hs]; push_cast; ring
  have f0 : foldX (stepH 2 401) c 373 0 + stepH 2 401 +
      (stepH 2 401 * k - stepH 2 401 * ((373 : ℕ) : ℝ)) = (304 + 4 * ((k : ℝ) - 373)) * π / 401 := by
    rw [x0, hs]; push_cast; ring
  have f1 : foldX (stepH 2 401) c 373 1 + stepH 2 401 +
      (stepH 2 401 * k - stepH 2 401 * ((373 : ℕ) : ℝ)) = (44 + 4 * ((k : ℝ) - 373)) * π / 401 := by
    rw [x1, hs]; push_cast; ring
  have f2 : foldX (stepH 2 401) c 373 2 + stepH 2 401 +
      (stepH 2 401 * k - stepH 2 401 * ((373 : ℕ) : ℝ)) = (72 + 4 * ((k : ℝ) - 373)) * π / 401 := by
    rw [x2, hs]; push_cast; ring
  have f3 : foldX (stepH 2 401) c 373 3 + stepH 2 401 +
      (stepH 2 401 * k - stepH 2 401 * ((373 : ℕ) : ℝ)) = (172 + 4 * ((k : ℝ) - 373)) * π / 401 := by
    rw [x3, hs]; push_cast; ring
  rw [s3b2_fZero_re_real _ _ _ _
    (by rw [e3]; exact pos _ (by linarith) (by linarith))
    (by rw [e0]; exact pos _ (by linarith) (by linarith))
    (by rw [e1]; exact pos _ (by linarith) (by linarith))
    (by rw [e2]; exact pos _ (by linarith) (by linarith))
    (by rw [f0]; exact pos _ (by linarith) (by linarith))
    (by rw [f1]; exact pos _ (by linarith) (by linarith))
    (by rw [f2]; exact pos _ (by linarith) (by linarith))
    (by rw [f3]; exact pos _ (by linarith) (by linarith)),
    e3, e0, e1, e2, f0, f1, f2, f3]
theorem s3b2_sin_44 : (0.337926958918 : ℝ) ≤ Real.sin (44 * π / 401) ∧
    Real.sin (44 * π / 401) ≤ 0.337926959119 := by
  obtain ⟨h1, h2⟩ := s3b2_sin_npi_bounds 44 (by norm_num)
  push_cast at h1 h2
  exact ⟨le_trans (by norm_num [s3b2_sinPoly]) h1, h2.trans (by norm_num [s3b2_sinPoly])⟩

theorem s3b2_sin_48 : (0.367250281609 : ℝ) ≤ Real.sin (48 * π / 401) ∧
    Real.sin (48 * π / 401) ≤ 0.367250281810 := by
  obtain ⟨h1, h2⟩ := s3b2_sin_npi_bounds 48 (by norm_num)
  push_cast at h1 h2
  exact ⟨le_trans (by norm_num [s3b2_sinPoly]) h1, h2.trans (by norm_num [s3b2_sinPoly])⟩

theorem s3b2_sin_52 : (0.396212977849 : ℝ) ≤ Real.sin (52 * π / 401) ∧
    Real.sin (52 * π / 401) ≤ 0.396212978050 := by
  obtain ⟨h1, h2⟩ := s3b2_sin_npi_bounds 52 (by norm_num)
  push_cast at h1 h2
  exact ⟨le_trans (by norm_num [s3b2_sinPoly]) h1, h2.trans (by norm_num [s3b2_sinPoly])⟩

theorem s3b2_sin_56 : (0.424786607320 : ℝ) ≤ Real.sin (56 * π / 401) ∧
    Real.sin (56 * π / 401) ≤ 0.424786607521 := by
  obtain ⟨h1, h2⟩ := s3b2_sin_npi_bounds 56 (by norm_num)
  push_cast at h1 h2
  exact ⟨le_trans (by norm_num [s3b2_sinPoly]) h1, h2.trans (by norm_num [s3b2_sinPoly])⟩

theorem s3b2_sin_60 : (0.452943111755 : ℝ) ≤ Real.sin (60 * π / 401) ∧
    Real.sin (60 * π / 401) ≤ 0.452943111956 := by
  obtain ⟨h1, h2⟩ := s3b2_sin_npi_bounds 60 (by norm_num)
  push_cast at h1 h2
  exact ⟨le_trans (by norm_num [s3b2_sinPoly]) h1, h2.trans (by norm_num [s3b2_sinPoly])⟩

theorem s3b2_sin_64 : (0.480654842488 : ℝ) ≤ Real.sin (64 * π / 401) ∧
    Real.sin (64 * π / 401) ≤ 0.480654842689 := by
  obtain ⟨h1, h2⟩ := s3b2_sin_npi_bounds 64 (by norm_num)
  push_cast at h1 h2
  exact ⟨le_trans (by norm_num [s3b2_sinPoly]) h1, h2.trans (by norm_num [s3b2_sinPoly])⟩

theorem s3b2_sin_72 : (0.534635598666 : ℝ) ≤ Real.sin (72 * π / 401) ∧
    Real.sin (72 * π / 401) ≤ 0.534635598867 := by
  obtain ⟨h1, h2⟩ := s3b2_sin_npi_bounds 72 (by norm_num)
  push_cast at h1 h2
  exact ⟨le_trans (by norm_num [s3b2_sinPoly]) h1, h2.trans (by norm_num [s3b2_sinPoly])⟩

theorem s3b2_sin_76 : (0.560851616967 : ℝ) ≤ Real.sin (76 * π / 401) ∧
    Real.sin (76 * π / 401) ≤ 0.560851617168 := by
  obtain ⟨h1, h2⟩ := s3b2_sin_npi_bounds 76 (by norm_num)
  push_cast at h1 h2
  exact ⟨le_trans (by norm_num [s3b2_sinPoly]) h1, h2.trans (by norm_num [s3b2_sinPoly])⟩

theorem s3b2_sin_80 : (0.586516899329 : ℝ) ≤ Real.sin (80 * π / 401) ∧
    Real.sin (80 * π / 401) ≤ 0.586516899530 := by
  obtain ⟨h1, h2⟩ := s3b2_sin_npi_bounds 80 (by norm_num)
  push_cast at h1 h2
  exact ⟨le_trans (by norm_num [s3b2_sinPoly]) h1, h2.trans (by norm_num [s3b2_sinPoly])⟩

theorem s3b2_sin_84 : (0.611606243376 : ℝ) ≤ Real.sin (84 * π / 401) ∧
    Real.sin (84 * π / 401) ≤ 0.611606243577 := by
  obtain ⟨h1, h2⟩ := s3b2_sin_npi_bounds 84 (by norm_num)
  push_cast at h1 h2
  exact ⟨le_trans (by norm_num [s3b2_sinPoly]) h1, h2.trans (by norm_num [s3b2_sinPoly])⟩

theorem s3b2_sin_85 : (0.617785689123 : ℝ) ≤ Real.sin (85 * π / 401) ∧
    Real.sin (85 * π / 401) ≤ 0.617785689324 := by
  obtain ⟨h1, h2⟩ := s3b2_sin_npi_bounds 85 (by norm_num)
  push_cast at h1 h2
  exact ⟨le_trans (by norm_num [s3b2_sinPoly]) h1, h2.trans (by norm_num [s3b2_sinPoly])⟩

theorem s3b2_sin_89 : (0.642120533329 : ℝ) ≤ Real.sin (89 * π / 401) ∧
    Real.sin (89 * π / 401) ≤ 0.642120533530 := by
  obtain ⟨h1, h2⟩ := s3b2_sin_npi_bounds 89 (by norm_num)
  push_cast at h1 h2
  exact ⟨le_trans (by norm_num [s3b2_sinPoly]) h1, h2.trans (by norm_num [s3b2_sinPoly])⟩

theorem s3b2_sin_92 : (0.659959158967 : ℝ) ≤ Real.sin (92 * π / 401) ∧
    Real.sin (92 * π / 401) ≤ 0.659959159168 := by
  obtain ⟨h1, h2⟩ := s3b2_sin_npi_bounds 92 (by norm_num)
  push_cast at h1 h2
  exact ⟨le_trans (by norm_num [s3b2_sinPoly]) h1, h2.trans (by norm_num [s3b2_sinPoly])⟩

theorem s3b2_sin_93 : (0.665824838468 : ℝ) ≤ Real.sin (93 * π / 401) ∧
    Real.sin (93 * π / 401) ≤ 0.665824838669 := by
  obtain ⟨h1, h2⟩ := s3b2_sin_npi_bounds 93 (by norm_num)
  push_cast at h1 h2
  exact ⟨le_trans (by norm_num [s3b2_sinPoly]) h1, h2.trans (by norm_num [s3b2_sinPoly])⟩

theorem s3b2_sin_96 : (0.683175249703 : ℝ) ≤ Real.sin (96 * π / 401) ∧
    Real.sin (96 * π / 401) ≤ 0.683175249904 := by
  obtain ⟨h1, h2⟩ := s3b2_sin_npi_bounds 96 (by norm_num)
  push_cast at h1 h2
  exact ⟨le_trans (by norm_num [s3b2_sinPoly]) h1, h2.trans (by norm_num [s3b2_sinPoly])⟩

theorem s3b2_sin_97 : (0.688875327774 : ℝ) ≤ Real.sin (97 * π / 401) ∧
    Real.sin (97 * π / 401) ≤ 0.688875327975 := by
  obtain ⟨h1, h2⟩ := s3b2_sin_npi_bounds 97 (by norm_num)
  push_cast at h1 h2
  exact ⟨le_trans (by norm_num [s3b2_sinPoly]) h1, h2.trans (by norm_num [s3b2_sinPoly])⟩

theorem s3b2_sin_100 : (0.705720487131 : ℝ) ≤ Real.sin (100 * π / 401) ∧
    Real.sin (100 * π / 401) ≤ 0.705720487332 := by
  obtain ⟨h1, h2⟩ := s3b2_sin_npi_bounds 100 (by norm_num)
  push_cast at h1 h2
  exact ⟨le_trans (by norm_num [s3b2_sinPoly]) h1, h2.trans (by norm_num [s3b2_sinPoly])⟩

theorem s3b2_sin_104 : (0.727572732646 : ℝ) ≤ Real.sin (104 * π / 401) ∧
    Real.sin (104 * π / 401) ≤ 0.727572732847 := by
  obtain ⟨h1, h2⟩ := s3b2_sin_npi_bounds 104 (by norm_num)
  push_cast at h1 h2
  exact ⟨le_trans (by norm_num [s3b2_sinPoly]) h1, h2.trans (by norm_num [s3b2_sinPoly])⟩

theorem s3b2_sin_134 : (0.867328181770 : ℝ) ≤ Real.sin (134 * π / 401) ∧
    Real.sin (134 * π / 401) ≤ 0.867328181971 := by
  obtain ⟨h1, h2⟩ := s3b2_sin_npi_bounds 134 (by norm_num)
  push_cast at h1 h2
  exact ⟨le_trans (by norm_num [s3b2_sinPoly]) h1, h2.trans (by norm_num [s3b2_sinPoly])⟩

theorem s3b2_sin_138 : (0.882497651543 : ℝ) ≤ Real.sin (138 * π / 401) ∧
    Real.sin (138 * π / 401) ≤ 0.882497651744 := by
  obtain ⟨h1, h2⟩ := s3b2_sin_npi_bounds 138 (by norm_num)
  push_cast at h1 h2
  exact ⟨le_trans (by norm_num [s3b2_sinPoly]) h1, h2.trans (by norm_num [s3b2_sinPoly])⟩

theorem s3b2_sin_142 : (0.896800540641 : ℝ) ≤ Real.sin (142 * π / 401) ∧
    Real.sin (142 * π / 401) ≤ 0.896800540842 := by
  obtain ⟨h1, h2⟩ := s3b2_sin_npi_bounds 142 (by norm_num)
  push_cast at h1 h2
  exact ⟨le_trans (by norm_num [s3b2_sinPoly]) h1, h2.trans (by norm_num [s3b2_sinPoly])⟩

theorem s3b2_sin_146 : (0.910222804146 : ℝ) ≤ Real.sin (146 * π / 401) ∧
    Real.sin (146 * π / 401) ≤ 0.910222804347 := by
  obtain ⟨h1, h2⟩ := s3b2_sin_npi_bounds 146 (by norm_num)
  push_cast at h1 h2
  exact ⟨le_trans (by norm_num [s3b2_sinPoly]) h1, h2.trans (by norm_num [s3b2_sinPoly])⟩

theorem s3b2_sin_172 : (0.975176346719 : ℝ) ≤ Real.sin (172 * π / 401) ∧
    Real.sin (172 * π / 401) ≤ 0.975176346920 := by
  obtain ⟨h1, h2⟩ := s3b2_sin_npi_bounds 172 (by norm_num)
  push_cast at h1 h2
  exact ⟨le_trans (by norm_num [s3b2_sinPoly]) h1, h2.trans (by norm_num [s3b2_sinPoly])⟩

theorem s3b2_sin_176 : (0.981635487268 : ℝ) ≤ Real.sin (176 * π / 401) ∧
    Real.sin (176 * π / 401) ≤ 0.981635487469 := by
  obtain ⟨h1, h2⟩ := s3b2_sin_npi_bounds 176 (by norm_num)
  push_cast at h1 h2
  exact ⟨le_trans (by norm_num [s3b2_sinPoly]) h1, h2.trans (by norm_num [s3b2_sinPoly])⟩

theorem s3b2_sin_180 : (0.987130697385 : ℝ) ≤ Real.sin (180 * π / 401) ∧
    Real.sin (180 * π / 401) ≤ 0.987130697586 := by
  obtain ⟨h1, h2⟩ := s3b2_sin_npi_bounds 180 (by norm_num)
  push_cast at h1 h2
  exact ⟨le_trans (by norm_num [s3b2_sinPoly]) h1, h2.trans (by norm_num [s3b2_sinPoly])⟩

theorem s3b2_sin_184 : (0.991656580973 : ℝ) ≤ Real.sin (184 * π / 401) ∧
    Real.sin (184 * π / 401) ≤ 0.991656581174 := by
  obtain ⟨h1, h2⟩ := s3b2_sin_npi_bounds 184 (by norm_num)
  push_cast at h1 h2
  exact ⟨le_trans (by norm_num [s3b2_sinPoly]) h1, h2.trans (by norm_num [s3b2_sinPoly])⟩

/-- 格点 $373h$ 处 $F_0$ 的实部在 $[0.9075638,0.9075640]$ 内。 -/
theorem s3b2_fZero_re_373 :
    0.9075638 ≤ (fZero (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373
        ((stepH 2 401 * ((373 : ℕ) : ℝ) : ℝ) : ℂ)).re ∧
      (fZero (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373
        ((stepH 2 401 * ((373 : ℕ) : ℝ) : ℝ) : ℂ)).re ≤ 0.9075640 := by
  rw [s3b2_anchor_re 373 (by norm_num) (by norm_num),
    show Real.sin ((104 - 4 * (((373 : ℕ) : ℝ) - 373)) * π / 401) = Real.sin (104 * π / 401) by congr 1; push_cast; ring,
    show Real.sin ((64 - 4 * (((373 : ℕ) : ℝ) - 373)) * π / 401) = Real.sin (64 * π / 401) by congr 1; push_cast; ring,
    show Real.sin ((267 - 4 * (((373 : ℕ) : ℝ) - 373)) * π / 401) = Real.sin (134 * π / 401) by
      rw [show ((267 - 4 * (((373 : ℕ) : ℝ) - 373)) * π / 401 : ℝ) = π - 134 * π / 401 by push_cast; ring, Real.sin_pi_sub],
    show Real.sin ((184 - 4 * (((373 : ℕ) : ℝ) - 373)) * π / 401) = Real.sin (184 * π / 401) by congr 1; push_cast; ring,
    show Real.sin ((304 + 4 * (((373 : ℕ) : ℝ) - 373)) * π / 401) = Real.sin (97 * π / 401) by
      rw [show ((304 + 4 * (((373 : ℕ) : ℝ) - 373)) * π / 401 : ℝ) = π - 97 * π / 401 by push_cast; ring, Real.sin_pi_sub],
    show Real.sin ((44 + 4 * (((373 : ℕ) : ℝ) - 373)) * π / 401) = Real.sin (44 * π / 401) by congr 1; push_cast; ring,
    show Real.sin ((72 + 4 * (((373 : ℕ) : ℝ) - 373)) * π / 401) = Real.sin (72 * π / 401) by congr 1; push_cast; ring,
    show Real.sin ((172 + 4 * (((373 : ℕ) : ℝ) - 373)) * π / 401) = Real.sin (172 * π / 401) by congr 1; push_cast; ring]
  exact s3b2_log8_bounds s3b2_sin_104 s3b2_sin_64 s3b2_sin_134 s3b2_sin_184 s3b2_sin_97 s3b2_sin_44 s3b2_sin_72 s3b2_sin_172
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    ((s3b2_exp_le_poly (by rw [abs_of_pos (by norm_num)]; norm_num)).trans
      (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (s3b2_exp_ge_poly (by rw [abs_of_pos (by norm_num)]; norm_num)))

/-- 格点 $374h$ 处 $F_0$ 的实部在 $[0.7267977,0.7267978]$ 内。 -/
theorem s3b2_fZero_re_374 :
    0.7267977 ≤ (fZero (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373
        ((stepH 2 401 * ((374 : ℕ) : ℝ) : ℝ) : ℂ)).re ∧
      (fZero (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373
        ((stepH 2 401 * ((374 : ℕ) : ℝ) : ℝ) : ℂ)).re ≤ 0.7267978 := by
  rw [s3b2_anchor_re 374 (by norm_num) (by norm_num),
    show Real.sin ((104 - 4 * (((374 : ℕ) : ℝ) - 373)) * π / 401) = Real.sin (100 * π / 401) by congr 1; push_cast; ring,
    show Real.sin ((64 - 4 * (((374 : ℕ) : ℝ) - 373)) * π / 401) = Real.sin (60 * π / 401) by congr 1; push_cast; ring,
    show Real.sin ((267 - 4 * (((374 : ℕ) : ℝ) - 373)) * π / 401) = Real.sin (138 * π / 401) by
      rw [show ((267 - 4 * (((374 : ℕ) : ℝ) - 373)) * π / 401 : ℝ) = π - 138 * π / 401 by push_cast; ring, Real.sin_pi_sub],
    show Real.sin ((184 - 4 * (((374 : ℕ) : ℝ) - 373)) * π / 401) = Real.sin (180 * π / 401) by congr 1; push_cast; ring,
    show Real.sin ((304 + 4 * (((374 : ℕ) : ℝ) - 373)) * π / 401) = Real.sin (93 * π / 401) by
      rw [show ((304 + 4 * (((374 : ℕ) : ℝ) - 373)) * π / 401 : ℝ) = π - 93 * π / 401 by push_cast; ring, Real.sin_pi_sub],
    show Real.sin ((44 + 4 * (((374 : ℕ) : ℝ) - 373)) * π / 401) = Real.sin (48 * π / 401) by congr 1; push_cast; ring,
    show Real.sin ((72 + 4 * (((374 : ℕ) : ℝ) - 373)) * π / 401) = Real.sin (76 * π / 401) by congr 1; push_cast; ring,
    show Real.sin ((172 + 4 * (((374 : ℕ) : ℝ) - 373)) * π / 401) = Real.sin (176 * π / 401) by congr 1; push_cast; ring]
  exact s3b2_log8_bounds s3b2_sin_100 s3b2_sin_60 s3b2_sin_138 s3b2_sin_180 s3b2_sin_93 s3b2_sin_48 s3b2_sin_76 s3b2_sin_176
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    ((s3b2_exp_le_poly (by rw [abs_of_pos (by norm_num)]; norm_num)).trans
      (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (s3b2_exp_ge_poly (by rw [abs_of_pos (by norm_num)]; norm_num)))

/-- 格点 $375h$ 处 $F_0$ 的实部在 $[0.5506600,0.5506601]$ 内。 -/
theorem s3b2_fZero_re_375 :
    0.5506600 ≤ (fZero (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373
        ((stepH 2 401 * ((375 : ℕ) : ℝ) : ℝ) : ℂ)).re ∧
      (fZero (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373
        ((stepH 2 401 * ((375 : ℕ) : ℝ) : ℝ) : ℂ)).re ≤ 0.5506601 := by
  rw [s3b2_anchor_re 375 (by norm_num) (by norm_num),
    show Real.sin ((104 - 4 * (((375 : ℕ) : ℝ) - 373)) * π / 401) = Real.sin (96 * π / 401) by congr 1; push_cast; ring,
    show Real.sin ((64 - 4 * (((375 : ℕ) : ℝ) - 373)) * π / 401) = Real.sin (56 * π / 401) by congr 1; push_cast; ring,
    show Real.sin ((267 - 4 * (((375 : ℕ) : ℝ) - 373)) * π / 401) = Real.sin (142 * π / 401) by
      rw [show ((267 - 4 * (((375 : ℕ) : ℝ) - 373)) * π / 401 : ℝ) = π - 142 * π / 401 by push_cast; ring, Real.sin_pi_sub],
    show Real.sin ((184 - 4 * (((375 : ℕ) : ℝ) - 373)) * π / 401) = Real.sin (176 * π / 401) by congr 1; push_cast; ring,
    show Real.sin ((304 + 4 * (((375 : ℕ) : ℝ) - 373)) * π / 401) = Real.sin (89 * π / 401) by
      rw [show ((304 + 4 * (((375 : ℕ) : ℝ) - 373)) * π / 401 : ℝ) = π - 89 * π / 401 by push_cast; ring, Real.sin_pi_sub],
    show Real.sin ((44 + 4 * (((375 : ℕ) : ℝ) - 373)) * π / 401) = Real.sin (52 * π / 401) by congr 1; push_cast; ring,
    show Real.sin ((72 + 4 * (((375 : ℕ) : ℝ) - 373)) * π / 401) = Real.sin (80 * π / 401) by congr 1; push_cast; ring,
    show Real.sin ((172 + 4 * (((375 : ℕ) : ℝ) - 373)) * π / 401) = Real.sin (180 * π / 401) by congr 1; push_cast; ring]
  exact s3b2_log8_bounds s3b2_sin_96 s3b2_sin_56 s3b2_sin_142 s3b2_sin_176 s3b2_sin_89 s3b2_sin_52 s3b2_sin_80 s3b2_sin_180
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    ((s3b2_exp_le_poly (by rw [abs_of_pos (by norm_num)]; norm_num)).trans
      (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (s3b2_exp_ge_poly (by rw [abs_of_pos (by norm_num)]; norm_num)))

/-- 格点 $376h$ 处 $F_0$ 的实部在 $[0.377243,0.377244]$ 内。 -/
theorem s3b2_fZero_re_376 :
    0.377243 ≤ (fZero (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373
        ((stepH 2 401 * ((376 : ℕ) : ℝ) : ℝ) : ℂ)).re ∧
      (fZero (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373
        ((stepH 2 401 * ((376 : ℕ) : ℝ) : ℝ) : ℂ)).re ≤ 0.377244 := by
  rw [s3b2_anchor_re 376 (by norm_num) (by norm_num),
    show Real.sin ((104 - 4 * (((376 : ℕ) : ℝ) - 373)) * π / 401) = Real.sin (92 * π / 401) by congr 1; push_cast; ring,
    show Real.sin ((64 - 4 * (((376 : ℕ) : ℝ) - 373)) * π / 401) = Real.sin (52 * π / 401) by congr 1; push_cast; ring,
    show Real.sin ((267 - 4 * (((376 : ℕ) : ℝ) - 373)) * π / 401) = Real.sin (146 * π / 401) by
      rw [show ((267 - 4 * (((376 : ℕ) : ℝ) - 373)) * π / 401 : ℝ) = π - 146 * π / 401 by push_cast; ring, Real.sin_pi_sub],
    show Real.sin ((184 - 4 * (((376 : ℕ) : ℝ) - 373)) * π / 401) = Real.sin (172 * π / 401) by congr 1; push_cast; ring,
    show Real.sin ((304 + 4 * (((376 : ℕ) : ℝ) - 373)) * π / 401) = Real.sin (85 * π / 401) by
      rw [show ((304 + 4 * (((376 : ℕ) : ℝ) - 373)) * π / 401 : ℝ) = π - 85 * π / 401 by push_cast; ring, Real.sin_pi_sub],
    show Real.sin ((44 + 4 * (((376 : ℕ) : ℝ) - 373)) * π / 401) = Real.sin (56 * π / 401) by congr 1; push_cast; ring,
    show Real.sin ((72 + 4 * (((376 : ℕ) : ℝ) - 373)) * π / 401) = Real.sin (84 * π / 401) by congr 1; push_cast; ring,
    show Real.sin ((172 + 4 * (((376 : ℕ) : ℝ) - 373)) * π / 401) = Real.sin (184 * π / 401) by congr 1; push_cast; ring]
  exact s3b2_log8_bounds s3b2_sin_92 s3b2_sin_52 s3b2_sin_146 s3b2_sin_172 s3b2_sin_85 s3b2_sin_56 s3b2_sin_84 s3b2_sin_184
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    ((s3b2_exp_le_poly (by rw [abs_of_pos (by norm_num)]; norm_num)).trans
      (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (s3b2_exp_ge_poly (by rw [abs_of_pos (by norm_num)]; norm_num)))



/-- 锚点：$F_0(376h)$（段内，$z-hP=3h$）的实部在 $[0.377243,\,0.377244]$ 内（mpmath 按定义实算
$0.3772434751$；即 $\log|t_{377}/t_{376}|$，见 `fZero_lattice`；实轴上 $F_0$ 取实值，见 `fZero_im_real`）。 -/
theorem fZero_anchor :
    0.377243 ≤ (fZero (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373
        ((stepH 2 401 * ((376 : ℕ) : ℝ) : ℝ) : ℂ)).re ∧
      (fZero (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373
        ((stepH 2 401 * ((376 : ℕ) : ℝ) : ℝ) : ℂ)).re ≤ 0.377244 :=
  s3b2_fZero_re_376

/-- 八个自变量的实部各在自己的 $[m,\pi-m]$ 中时，$\|F_0'\|$ 不超过八个 $1/\sin m$ 之和。 -/
theorem s3b2_norm_dZero_le_terms {h : ℝ} {c : Fin 6 → ℕ} {P : ℕ} {z : ℂ}
    {m3 m0 m1 m2 n0 n1 n2 n3 : ℝ} (p3 : 0 < m3) (p0 : 0 < m0) (p1 : 0 < m1) (p2 : 0 < m2)
    (q0 : 0 < n0) (q1 : 0 < n1) (q2 : 0 < n2) (q3 : 0 < n3)
    (h3 : segY h c P z.re 3 - 2 * h ∈ Icc m3 (π - m3))
    (h0 : segY h c P z.re 0 ∈ Icc m0 (π - m0)) (h1 : segY h c P z.re 1 ∈ Icc m1 (π - m1))
    (h2 : segY h c P z.re 2 ∈ Icc m2 (π - m2))
    (g0 : segX h c P z.re 0 + h ∈ Icc n0 (π - n0)) (g1 : segX h c P z.re 1 + h ∈ Icc n1 (π - n1))
    (g2 : segX h c P z.re 2 + h ∈ Icc n2 (π - n2)) (g3 : segX h c P z.re 3 + h ∈ Icc n3 (π - n3)) :
    ‖s3b2_dZero h c P z‖ ≤ 1 / Real.sin m3 + (1 / Real.sin m0 + 1 / Real.sin m1 + 1 / Real.sin m2) +
      (1 / Real.sin n0 + 1 / Real.sin n1 + 1 / Real.sin n2 + 1 / Real.sin n3) := by
  have c0 : (Fin.castSucc (0 : Fin 3) : Fin 4) = 0 := rfl
  have c1 : (Fin.castSucc (1 : Fin 3) : Fin 4) = 1 := rfl
  have c2 : (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 := rfl
  have rY : ∀ (a : ℝ) (j : Fin 4), a = foldY h c P j →
      (((a : ℝ) : ℂ) - (z - h * P)).re = segY h c P z.re j := by
    intro a j ha; rw [s3b2_argY_re, ha]; unfold segY; ring
  have rX : ∀ i : Fin 4, (((foldX h c P i + h : ℝ) : ℂ) + (z - h * P)).re = segX h c P z.re i + h := by
    intro i; rw [s3b2_argX_re]; unfold segX; ring
  have r3 : (((foldY h c P 3 - 2 * h : ℝ) : ℂ) - (z - h * P)).re = segY h c P z.re 3 - 2 * h := by
    rw [s3b2_argY_re]; unfold segY; ring
  rw [s3b2_dZero_eq_args]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, c0, c1, c2]
  have b3 := s3b2_norm_cot_le p3 (r3 ▸ h3)
  have b0 := s3b2_norm_cot_le p0 ((rY _ 0 rfl) ▸ h0)
  have b1 := s3b2_norm_cot_le p1 ((rY _ 1 rfl) ▸ h1)
  have b2 := s3b2_norm_cot_le p2 ((rY _ 2 rfl) ▸ h2)
  have d0 := s3b2_norm_cot_le q0 ((rX 0) ▸ g0)
  have d1 := s3b2_norm_cot_le q1 ((rX 1) ▸ g1)
  have d2 := s3b2_norm_cot_le q2 ((rX 2) ▸ g2)
  have d3 := s3b2_norm_cot_le q3 ((rX 3) ▸ g3)
  refine (s3b2_norm8_le _ _ _ _ _ _ _ _).trans ?_
  simp only [norm_neg]
  linarith

/-- 锚点：$H(376h)$ 的实部在 $[1.69,\,1.78]$ 内（mpmath 按定义实算 $1.7159291338$）。
由 `hFn_lattice_sum`，$H(376h)=F_0(373h)/2+F_0(374h)+F_0(375h)$ 减去 $373h$ 处的末项；末项只用
`hFn_tail_le` 的 $Mh/\pi^2$ 夹住（$M$ 取 $373h$ 竖直线上八个 $1/\sin$ 之和，界约 $0.041$，真实值约 $0.0153$），
区间宽度由它决定。若首项 $1/h$ 写成 $2/h$，或核常数 $2\pi$ 写成 $\pi$，$H(376h)$ 的真值离开区间。
末项的符号与形式由 `hFn_eq_apPrim`（与 Abel–Plana 的对应）钉住，不靠这条锚点。
锚点的证明经 `hFn_lattice_sum`，首项 $1/h$ 写错时报错的是 `hFn_eq_apPrim` 等定理，锚点只是这条链在一点上的推论。 -/
theorem hFn_anchor :
    1.69 ≤ (hFn (fZero (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373) (stepH 2 401)
        (stepH 2 401 * ((373 : ℕ) : ℝ)) ((stepH 2 401 * ((376 : ℕ) : ℝ) : ℝ) : ℂ)).re ∧
      (hFn (fZero (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373) (stepH 2 401)
        (stepH 2 401 * ((373 : ℕ) : ℝ)) ((stepH 2 401 * ((376 : ℕ) : ℝ) : ℝ) : ℂ)).re ≤ 1.78 := by
  set c : Fin 6 → ℕ := ![272, 114, 210, 298, 154, 300] with hc
  have hh := s3b2_stepH_pos (a := 2) (r := 401) (by norm_num) (by norm_num)
  have hs := s3b2_stepH_2_401
  have hpl := Real.pi_gt_d6
  have hpu := Real.pi_lt_d6
  have hhε : stepH 2 401 < 3 / 10 / 8 := by rw [hs]; linarith
  -- 由 Abel–Plana：H(376h) − H(373h) = F₀(373h) + F₀(374h) + F₀(375h)
  have hlat := hFn_lattice_sum (by norm_num : (0 : ℝ) < 3 / 10) hh hhε isMaxRun_witness
    (k := 376) (by norm_num) (by norm_num)
  rw [show Finset.Ico 373 376 = {373, 374, 375} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton] at hlat
  -- H(373h) 的首项为零，只剩 −F₀/2 与末项
  set T := Complex.I / (stepH 2 401 : ℂ) * ∫ v in Ioi (0 : ℝ),
    (fZero (stepH 2 401) c 373 (((stepH 2 401 * ((373 : ℕ) : ℝ) : ℝ) : ℂ) + v * Complex.I) -
      fZero (stepH 2 401) c 373 (((stepH 2 401 * ((373 : ℕ) : ℝ) : ℝ) : ℂ) - v * Complex.I)) /
        (Real.exp (2 * π * v / stepH 2 401) - 1) with hT
  have h373 : hFn (fZero (stepH 2 401) c 373) (stepH 2 401) (stepH 2 401 * ((373 : ℕ) : ℝ))
      ((stepH 2 401 * ((373 : ℕ) : ℝ) : ℝ) : ℂ) =
      -fZero (stepH 2 401) c 373 ((stepH 2 401 * ((373 : ℕ) : ℝ) : ℝ) : ℂ) / 2 - T := by
    unfold hFn
    simp only [Complex.ofReal_re, Complex.ofReal_im, intervalIntegral.integral_same, mul_zero,
      add_zero]
    ring
  -- 末项：373h 处竖直线上 F₀′ 的模不超过 M（八个 1/sin 之和）
  obtain ⟨x0, x1, x2, x3⟩ := foldX_anchor
  obtain ⟨y0, y1, y2, y3⟩ := foldY_anchor
  set u := π / 401 with hu
  have hY : ∀ j, segY (stepH 2 401) c 373 (stepH 2 401 * ((373 : ℕ) : ℝ)) j =
      foldY (stepH 2 401) c 373 j := fun j => by unfold segY; ring
  have hX : ∀ i, segX (stepH 2 401) c 373 (stepH 2 401 * ((373 : ℕ) : ℝ)) i =
      foldX (stepH 2 401) c 373 i := fun i => by unfold segX; ring
  have hre : ∀ s : ℝ, (((stepH 2 401 * ((373 : ℕ) : ℝ) : ℝ) : ℂ) + s * Complex.I).re =
      stepH 2 401 * ((373 : ℕ) : ℝ) := fun s => by simp
  have hpi : 0 < π := Real.pi_pos
  have mem : ∀ a m : ℝ, 0 < m → m ≤ a → a ≤ 401 - m → a * π / 401 ∈ Icc (m * π / 401) (π - m * π / 401) :=
    fun a m _ h1 h2 => ⟨by gcongr, by rw [show π - m * π / 401 = (401 - m) * π / 401 by ring]; gcongr⟩
  set M := 1 / Real.sin (104 * π / 401) +
    (1 / Real.sin (64 * π / 401) + 1 / Real.sin (134 * π / 401) + 1 / Real.sin (184 * π / 401)) +
    (1 / Real.sin (97 * π / 401) + 1 / Real.sin (44 * π / 401) + 1 / Real.sin (72 * π / 401) +
      1 / Real.sin (172 * π / 401)) with hM
  have e3 : foldY (stepH 2 401) c 373 3 - 2 * stepH 2 401 = 104 * π / 401 := by rw [y3, hs]; ring
  have eX0 : foldX (stepH 2 401) c 373 0 + stepH 2 401 = 304 * π / 401 := by rw [x0, hs]; ring
  have eX1 : foldX (stepH 2 401) c 373 1 + stepH 2 401 = 44 * π / 401 := by rw [x1, hs]; ring
  have eX2 : foldX (stepH 2 401) c 373 2 + stepH 2 401 = 72 * π / 401 := by rw [x2, hs]; ring
  have eX3 : foldX (stepH 2 401) c 373 3 + stepH 2 401 = 172 * π / 401 := by rw [x3, hs]; ring
  set x373 := stepH 2 401 * ((373 : ℕ) : ℝ) with hx373
  have mY3 : segY (stepH 2 401) c 373 x373 3 - 2 * stepH 2 401 ∈
      Icc (104 * π / 401) (π - 104 * π / 401) := by
    rw [hY, e3]; exact mem _ _ (by norm_num) (by norm_num) (by norm_num)
  have mY0 : segY (stepH 2 401) c 373 x373 0 ∈ Icc (64 * π / 401) (π - 64 * π / 401) := by
    rw [hY, y0]; exact mem _ _ (by norm_num) (by norm_num) (by norm_num)
  have mY1 : segY (stepH 2 401) c 373 x373 1 ∈ Icc (134 * π / 401) (π - 134 * π / 401) := by
    rw [hY, y1]; exact mem _ _ (by norm_num) (by norm_num) (by norm_num)
  have mY2 : segY (stepH 2 401) c 373 x373 2 ∈ Icc (184 * π / 401) (π - 184 * π / 401) := by
    rw [hY, y2]; exact mem _ _ (by norm_num) (by norm_num) (by norm_num)
  have mX0 : segX (stepH 2 401) c 373 x373 0 + stepH 2 401 ∈ Icc (97 * π / 401) (π - 97 * π / 401) := by
    rw [hX, eX0]; exact mem _ _ (by norm_num) (by norm_num) (by norm_num)
  have mX1 : segX (stepH 2 401) c 373 x373 1 + stepH 2 401 ∈ Icc (44 * π / 401) (π - 44 * π / 401) := by
    rw [hX, eX1]; exact mem _ _ (by norm_num) (by norm_num) (by norm_num)
  have mX2 : segX (stepH 2 401) c 373 x373 2 + stepH 2 401 ∈ Icc (72 * π / 401) (π - 72 * π / 401) := by
    rw [hX, eX2]; exact mem _ _ (by norm_num) (by norm_num) (by norm_num)
  have mX3 : segX (stepH 2 401) c 373 x373 3 + stepH 2 401 ∈
      Icc (172 * π / 401) (π - 172 * π / 401) := by
    rw [hX, eX3]; exact mem _ _ (by norm_num) (by norm_num) (by norm_num)
  have widen : ∀ {a : ℝ} (m : ℝ), 44 ≤ m → a ∈ Icc (m * π / 401) (π - m * π / 401) →
      a ∈ Icc (44 * π / 401) (π - 44 * π / 401) := fun m hm ha =>
    Set.Icc_subset_Icc (by gcongr) (by gcongr) ha
  have hA0 : s3b2_ArgsIn (44 * π / 401) (stepH 2 401) c 373 x373 := by
    refine ⟨widen _ (by norm_num) mY3, fun j => ?_, fun i => ?_⟩
    · match j with
      | 0 => exact widen _ (by norm_num) mY0
      | 1 => exact widen _ (by norm_num) mY1
      | 2 => exact widen _ (by norm_num) mY2
    · match i with
      | 0 => exact widen _ (by norm_num) mX0
      | 1 => exact widen _ (by norm_num) mX1
      | 2 => exact widen _ (by norm_num) mX2
      | 3 => exact widen _ (by norm_num) mX3
  have hF : ∀ s : ℝ, ∃ d, HasDerivAt (fZero (stepH 2 401) c 373) d
      ((x373 : ℂ) + s * Complex.I) ∧ ‖d‖ ≤ M := by
    intro s
    have hre' : ((x373 : ℂ) + s * Complex.I).re = x373 := by simp
    refine ⟨_, s3b2_hasDerivAt_fZero (m := 44 * π / 401) (by positivity) (by rw [hre']; exact hA0), ?_⟩
    exact s3b2_norm_dZero_le_terms (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity) (by positivity)
      (by rw [hre']; exact mY3) (by rw [hre']; exact mY0) (by rw [hre']; exact mY1)
      (by rw [hre']; exact mY2) (by rw [hre']; exact mX0) (by rw [hre']; exact mX1)
      (by rw [hre']; exact mX2) (by rw [hre']; exact mX3)
  have htail := hFn_tail_le hh hF
  have hMU : M ≤ 1 / 0.727572732646 + (1 / 0.480654842488 + 1 / 0.867328181770 + 1 / 0.991656580973) +
      (1 / 0.688875327774 + 1 / 0.337926958918 + 1 / 0.534635598666 + 1 / 0.975176346719) := by
    have k1 := one_div_le_one_div_of_le (by norm_num) s3b2_sin_104.1
    have k2 := one_div_le_one_div_of_le (by norm_num) s3b2_sin_64.1
    have k3 := one_div_le_one_div_of_le (by norm_num) s3b2_sin_134.1
    have k4 := one_div_le_one_div_of_le (by norm_num) s3b2_sin_184.1
    have k5 := one_div_le_one_div_of_le (by norm_num) s3b2_sin_97.1
    have k6 := one_div_le_one_div_of_le (by norm_num) s3b2_sin_44.1
    have k7 := one_div_le_one_div_of_le (by norm_num) s3b2_sin_72.1
    have k8 := one_div_le_one_div_of_le (by norm_num) s3b2_sin_172.1
    linarith
  have hTb : ‖T‖ ≤ 0.0411 := by
    refine htail.trans ?_
    rw [hs, show M * (4 * π / 401) / π ^ 2 = 4 * M / (401 * π) by field_simp,
      div_le_iff₀ (by positivity)]
    have : 4 * M ≤ 51.7 := by linarith [hMU, show (1 / 0.727572732646 + (1 / 0.480654842488 +
      1 / 0.867328181770 + 1 / 0.991656580973) + (1 / 0.688875327774 + 1 / 0.337926958918 +
      1 / 0.534635598666 + 1 / 0.975176346719) : ℝ) ≤ 12.925 by norm_num]
    nlinarith
  have hTre : |T.re| ≤ 0.0411 := (Complex.abs_re_le_norm T).trans hTb
  have f373 := s3b2_fZero_re_373
  have f374 := s3b2_fZero_re_374
  have f375 := s3b2_fZero_re_375
  rw [← hc, ← hx373] at f373
  rw [← hc] at f374 f375 hlat
  have hlre := congrArg Complex.re hlat
  rw [h373] at hlre
  simp only [Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.div_ofNat_re] at hlre
  rw [abs_le] at hTre
  constructor <;> linarith [f373.1, f373.2, f374.1, f374.2, f375.1, f375.2]

/-- 段内格点上 $\|p(hk)\|=|t_P|\exp\bigl(\sum_{j=P}^{k-1}\operatorname{Re}F_0(hj)\bigr)$：
由 $p$ 的定义与 `hFn_lattice_sum`。 -/
theorem s3f_norm_pFn_lattice {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hhε : h < ε / 8) {r : ℕ}
    {c : Fin 6 → ℕ} {P Q : ℕ} (hrun : IsMaxRun ε h r c P Q) {k : ℕ} (hPk : P ≤ k) (hkQ : k ≤ Q) :
    ‖pFn h c P (h * k : ℝ)‖ =
      |racahTerm h c P| * Real.exp (∑ j ∈ Finset.Ico P k, (fZero h c P (h * j : ℝ)).re) := by
  unfold pFn
  rw [hFn_lattice_sum hε hh hhε hrun hPk hkQ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_abs, Complex.norm_exp, Complex.re_sum]

/-- 锚点（比值形式）：段 $[373,379]$ 内 $\|p(376h)\|/|t_{373}|\in[8.8908397,\,8.8908433]$，
其中 $t_{373}$ 是 `racahTerm` 在 $373$ 处的项。
比值等于 $\exp\bigl(\operatorname{Re}F_0(373h)+\operatorname{Re}F_0(374h)+\operatorname{Re}F_0(375h)\bigr)$，
即 $|t_{376}/t_{373}|$；mpmath 按 Lean 定义实算 $8.89084101757$。区间由三个 $F_0$ 值的 $10^{-7}$ 级界
（`s3b2_fZero_re_373` 等）取指数得出。
分子的前因子 $|t_P|$（$P=373$）与分母 $|t_{373}|$ 相消，比值只剩指数和。前因子换成别的项，或基点 $H(hP)$ 改动，
比值的真值离开区间。$H$ 里的 $1/h$ 写错、末项变号、核常数写错时，真值也离开区间。
证明经 `hFn_lattice_sum`，所以这条锚点是证明链在一个点上的推论，不是独立于证明链的检查。
这条锚点不检查 $|t_{376}|$ 的绝对值：那要同时夹住约 200 个正弦值，工作量不合理。 -/
theorem pFn_anchor :
    8.8908397 ≤ ‖pFn (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373
        ((stepH 2 401 * ((376 : ℕ) : ℝ) : ℝ) : ℂ)‖ /
        |racahTerm (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373| ∧
      ‖pFn (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373
        ((stepH 2 401 * ((376 : ℕ) : ℝ) : ℝ) : ℂ)‖ /
        |racahTerm (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373| ≤ 8.8908433 := by
  have hh : 0 < stepH 2 401 := s3b2_stepH_pos (by norm_num) (by norm_num)
  have hhε : stepH 2 401 < 3 / 10 / 8 := by
    unfold stepH; push_cast
    have := Real.pi_lt_d2
    rw [div_lt_iff₀ (by norm_num)]; linarith
  have ht : racahTerm (stepH 2 401) ![272, 114, 210, 298, 154, 300] 373 ≠ 0 :=
    racahTerm_ne_zero (by norm_num) (by decide) (by norm_num) (by norm_num) admissible_witness
      isMaxRun_witness.2.1 (isMaxRun_witness.1.trans isMaxRun_witness.2.2.1)
  rw [s3f_norm_pFn_lattice (by norm_num) hh hhε isMaxRun_witness (by norm_num) (by norm_num),
    mul_div_cancel_left₀ _ (abs_ne_zero.mpr ht),
    show Finset.Ico 373 376 = {373, 374, 375} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have f373 := s3b2_fZero_re_373
  have f374 := s3b2_fZero_re_374
  have f375 := s3b2_fZero_re_375
  have e3 : ∀ x : ℝ, Real.exp (3 * x) = Real.exp x * Real.exp x * Real.exp x := fun x => by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have hL : (2.071639867 : ℝ) ≤ Real.exp 0.7283405 :=
    le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (s3b2_exp_ge_poly (by rw [abs_of_pos (by norm_num)]; norm_num))
  have hU : Real.exp (2.1850219 / 3) ≤ (2.071640145 : ℝ) :=
    (s3b2_exp_le_poly (by rw [abs_of_pos (by norm_num)]; norm_num)).trans
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  constructor
  · calc (8.8908397 : ℝ) ≤ 2.071639867 * 2.071639867 * 2.071639867 := by norm_num
      _ ≤ Real.exp 0.7283405 * Real.exp 0.7283405 * Real.exp 0.7283405 := by gcongr
      _ = Real.exp (3 * 0.7283405) := (e3 _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith [f373.1, f374.1, f375.1])
  · calc _ ≤ Real.exp (3 * (2.1850219 / 3)) :=
          Real.exp_le_exp.mpr (by linarith [f373.2, f374.2, f375.2])
      _ = Real.exp (2.1850219 / 3) * Real.exp (2.1850219 / 3) * Real.exp (2.1850219 / 3) := e3 _
      _ ≤ 2.071640145 * 2.071640145 * 2.071640145 := by gcongr
      _ ≤ 8.8908433 := by norm_num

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
