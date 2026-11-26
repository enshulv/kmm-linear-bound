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

/-- 「所有交叉角和 $x_i+y_j$ 保持不变」。 -/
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

/-- 「而移位后的折叠角均在 $(0,\pi)$ 中，故右端为正」，补上 $h\ge0$：没有它时 $y_4-2h$ 可以超过 $\pi$。 -/
theorem s3a_folded_ratio_pos {h : ℝ} (hh : 0 ≤ h) {c : Fin 6 → ℕ} {k : ℕ}
    (hx0 : ∀ i, 0 < foldX h c k i + h) (hx : ∀ i, foldX h c k i + h < π)
    (hy0 : ∀ j : Fin 3, 0 < foldY h c k j.castSucc) (hy : 2 * h < foldY h c k 3) :
    0 < Real.sin (foldY h c k 3 - 2 * h) * (∏ j : Fin 3, Real.sin (foldY h c k j.castSucc)) /
        ∏ i, Real.sin (foldX h c k i + h) := by
  have hY := fun j => (s3a_reducePi_mem (yAng h c k j)).2
  refine div_pos (mul_pos ?_ (Finset.prod_pos fun j _ => ?_)) (Finset.prod_pos fun i _ => ?_)
  · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by have := hY 3; unfold foldY; linarith)
  · exact Real.sin_pos_of_pos_of_lt_pi (hy0 j) (hY j.castSucc)
  · exact Real.sin_pos_of_pos_of_lt_pi (hx0 i) (hx i)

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
  have hh := s3a_stepH_pos ha hr3
  set t : ℕ → ℝ := fun k => racahTerm (stepH a r) c k with ht
  have htne : ∀ k, P ≤ k → k ≤ Q → t k ≠ 0 := fun k hPk hkQ =>
    racahTerm_ne_zero ha hr hr3 hcop hc (le_trans hrun.2.1 hPk) (le_trans hkQ hrun.2.2.1)
  -- 段内相邻项之比为负：相邻项比（`racahTerm_succ_ratio`）等于折叠角的正弦商（`ratio_eq_folded`），后者为正
  have hstep : ∀ k, P ≤ k → k < Q → 0 < -(t (k + 1) / t k) := by
    intro k hPk hkQ
    have hR := hrun.2.2.2.1 k hPk hkQ.le
    obtain ⟨hX, hY⟩ := s3a_not_nearEdge hR.2
    simp only [ht]
    rw [racahTerm_succ_ratio ha hr hr3 hcop hc (le_trans hrun.2.1 hPk) (le_trans hkQ hrun.2.2.1),
      ratio_eq_folded hc k hR.1 (fun i => by linarith [hX i]) (by linarith [hY 3])]
    exact s3a_folded_ratio_pos hh.le (fun i => by linarith [(hX i).1])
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
