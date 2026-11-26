module

public import LinearVolumeBound.RacahSum

/-!
# 偶色 Turaev–Viro 状态和（原稿第 97 至 101 行；文献 [6] 定义 2.8）

原稿第 97 行的 $U_r(P;q)$ 是 Detcherry–Kalfagianni–Yang（原稿 [6]，arXiv:1701.07818）定义 2.8 的 $TV'_r$：
理想剖分的边着色取自 $I'_r=\{0,2,\ldots,r-3\}$，每个四面体上的六元组可容许，
$$TV'_r=\sum_c\frac{\prod_e|e|_c\prod_\Delta|\Delta|_c}{\prod_f|f|_c}.$$
理想剖分没有内部顶点，定义 2.8 的因子 $(\eta'_r)^{2|V|}$ 等于 $1$。边权、面权、四面体权照 [6] 第 2.2 节
（`edgeWeight`、`faceWeight`、`tetWeight`），量子整数 $[n]=(q^n-q^{-n})/(q-q^{-1})$ 作为参数 `br` 传入。

本文件只有组合定义，以及不依赖纽结数据的恒等式与计数：

- `symSixj_eq`：原稿第 97 行「将每个公共三角面的权因子开方分配至两侧四面体，即得本文采用的对称 $6j$-符号规范」
  对单个四面体的恒等式：四面体权的模除以四个面权模的平方根，等于式 (3.1) 的显式和（上限 $\min_jQ_j$）的模。
- `prod_faceWeight_eq`：每个面恰好是两个四面体面位的粘合时，面权模之积等于各四面体四个面权模的平方根之积。
- `card_admissibleColorings_le`：「边着色的总方案数至多为 $r^{\#\text{边}}$」。

## 四面体的记号

同 `RacahSum.lean`：六条棱 $c_0,\ldots,c_5$，四个面 $(0,1,2)$、$(0,4,5)$、$(1,3,5)$、$(2,3,4)$（`faceEdgeList`）。
[6] 把六条棱记作 $(i,j,k,l,m,n)$，面是 $(i,j,k)$、$(j,l,n)$、$(i,m,n)$、$(k,l,m)$；取 $(i,j,k,l,m,n)=(c_0,\ldots,c_5)$
时面的集合相同，[6] 的 $Q_1,Q_2,Q_3$ 依次是 `qHalf c 2`、`qHalf c 1`、`qHalf c 0`。

## 约定值

- `faceWeight` 把 [6] 的 $\frac{i+j-k}2$ 等三项写成 $\frac S2-k$（$S=i+j+k$）：可容许三元组（和为偶数、满足三角不等式）
  时两者相等。自然数减法与除以 2 只在不可容许时截断，不可容许的着色不进状态和。
- [6] 面权的符号 $(-1)^{-S/2}$ 写成 $(-1)^{S/2}$，两者相等。
- 除以 0 得 0：`symSixj_eq` 要求 $r$ 为与 $a$ 互素的奇数，这时可容许着色的 $[c_e]!\ne0$（`qFact_ne_zero`）。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Finset

/-! ### 定义 -/

/-- 四个面各自的三条棱，编号同 `faceSum`。 -/
def faceEdgeList : Fin 4 → Fin 3 → Fin 6 := ![![0, 1, 2], ![0, 4, 5], ![1, 3, 5], ![2, 3, 4]]

/-- 量子阶乘 $[n]!=\prod_{m=1}^n[m]$，量子整数 $[m]$ 由 `br` 给出。 -/
def qFactOf {K : Type*} [CommMonoid K] (br : ℕ → K) (n : ℕ) : K := ∏ m ∈ Icc 1 n, br m

/-- 边权 $|e|_c=(-1)^i[i+1]$（[6] 第 2.2 节）。 -/
def edgeWeight {K : Type*} [CommRing K] (br : ℕ → K) (i : ℕ) : K := (-1) ^ i * br (i + 1)

/-- 面权（[6] 第 2.2 节的 $\theta$ 网络）：三边色 $x_0,x_1,x_2$、$S=x_0+x_1+x_2$ 时
$(-1)^{-S/2}\prod_j[\frac S2-x_j]!\,[\frac S2+1]!/\prod_j[x_j]!$。 -/
def faceWeight {K : Type*} [Field K] (br : ℕ → K) (x : Fin 3 → ℕ) : K :=
  (-1) ^ ((∑ j, x j) / 2) * ((∏ j, qFactOf br ((∑ j', x j') / 2 - x j)) * qFactOf br ((∑ j, x j) / 2 + 1)) /
    ∏ j, qFactOf br (x j)

/-- 四面体权（[6] 第 2.2 节的四面体网络）：
$\frac{\prod_{a,b}[Q_b-T_a]!}{\prod_e[c_e]!}\sum_{z=\max_aT_a}^{\min_bQ_b}\frac{(-1)^z[z+1]!}{\prod_a[z-T_a]!\prod_b[Q_b-z]!}$。 -/
def tetWeight {K : Type*} [Field K] (br : ℕ → K) (c : Fin 6 → ℕ) : K :=
  (∏ i, ∏ j, qFactOf br (qHalf c j - tHalf c i)) / (∏ e, qFactOf br (c e)) *
    ∑ z ∈ Icc (kMin c) (qMin c), (-1) ^ z * qFactOf br (z + 1) /
      ((∏ i, qFactOf br (z - tHalf c i)) * ∏ j, qFactOf br (qHalf c j - z))

/-- 颜色集 $I'_r=\{0,2,\ldots,r-3\}$：不超过 $r-2$ 的非负偶数（[6] 定义 2.8 之前）。 -/
def evenColors (r : ℕ) : Finset ℕ := (range (r - 1)).filter Even

open Classical in
/-- 层级 $r$ 的可容许 $SO(3)$ 着色：每条边取 $I'_r$ 里的颜色，每个四面体上的六元组可容许。 -/
noncomputable def admissibleColorings {E : Type*} [Fintype E] {T : ℕ} (tetEdge : Fin T → Fin 6 → E) (r : ℕ) :
    Finset (E → ℕ) :=
  (Fintype.piFinset fun _ => evenColors r).filter fun c => ∀ t, Admissible r fun i => c (tetEdge t i)

/-- 状态和 $\sum_c\prod_e|e|_c\prod_\Delta|\Delta|_c/\prod_f|f|_c$（[6] 定义 2.8，理想剖分没有内部顶点）。
`tetEdge t` 是第 $t$ 个四面体的六条棱，`faceEdge f` 是面 $f$ 的三条边。 -/
noncomputable def stateSumOf {K : Type*} [Field K] {E F : Type*} [Fintype E] [Fintype F] {T : ℕ}
    (tetEdge : Fin T → Fin 6 → E) (faceEdge : F → Fin 3 → E) (br : ℕ → K) (r : ℕ) : K :=
  ∑ c ∈ admissibleColorings tetEdge r,
    (∏ e, edgeWeight br (c e)) * (∏ t, tetWeight br fun i => c (tetEdge t i)) /
      ∏ f, faceWeight br fun j => c (faceEdge f j)

/-! ### 锚点

取 $[n]=n$（$q\to1$ 的经典极限）算具体值。 -/

/-- 锚点：$[n]=n$ 时 $[4]!=24$。 -/
theorem qFactOf_anchor : qFactOf (fun n : ℕ => (n : ℚ)) 4 = 24 := by
  simp [qFactOf, Finset.prod_Icc_succ_top]
  norm_num

/-- 锚点：$[n]=n$ 时边权 $|2|=3$、$|1|=-2$。 -/
theorem edgeWeight_anchor :
    edgeWeight (fun n : ℕ => (n : ℚ)) 2 = 3 ∧ edgeWeight (fun n : ℕ => (n : ℚ)) 1 = -2 := by
  constructor <;> norm_num [edgeWeight]

/-- 锚点：$[n]=n$ 时面权 $\theta(0,0,0)=1$、$\theta(2,2,2)=-[1]!^3[4]!/[2]!^3=-3$。 -/
theorem faceWeight_anchor :
    faceWeight (fun n : ℕ => (n : ℚ)) ![0, 0, 0] = 1 ∧ faceWeight (fun n : ℕ => (n : ℚ)) ![2, 2, 2] = -3 := by
  constructor
  · simp [faceWeight, qFactOf, Fin.sum_univ_three, Fin.prod_univ_three]
  · simp [faceWeight, qFactOf, Fin.sum_univ_three, Fin.prod_univ_three, Finset.prod_Icc_succ_top]
    norm_num

/-- 锚点：$[n]=n$ 时零着色的四面体权为 $1$；六条棱都取 $2$ 时 $T_a=3$、$Q_b=4$，四面体权为 $(-24+120)/2^6=3/2$。 -/
theorem tetWeight_anchor :
    tetWeight (fun n : ℕ => (n : ℚ)) (fun _ => 0) = 1 ∧ tetWeight (fun n : ℕ => (n : ℚ)) (fun _ => 2) = 3 / 2 := by
  have hk0 : kMin (fun _ => 0) = 0 ∧ qMin (fun _ => 0) = 0 := by decide
  have hk2 : kMin (fun _ => 2) = 3 ∧ qMin (fun _ => 2) = 4 := by decide
  have ht0 : ∀ i, tHalf (fun _ => 0) i = 0 := by decide
  have hq0 : ∀ j, qHalf (fun _ => 0) j = 0 := by decide
  have ht2 : ∀ i, tHalf (fun _ => 2) i = 3 := by decide
  have hq2 : ∀ j, qHalf (fun _ => 2) j = 4 := by decide
  constructor
  · unfold tetWeight
    rw [hk0.1, hk0.2]
    simp [ht0, hq0, qFactOf]
  · unfold tetWeight
    rw [hk2.1, hk2.2]
    simp [ht2, hq2, qFactOf, Finset.prod_Icc_succ_top, Finset.sum_Icc_succ_top]
    norm_num

/-! ### 与量子整数的取值无关的恒等式 -/

/-- 状态和与环同态交换：把每个量子整数用同态送过去，状态和也被送过去。 -/
theorem map_stateSumOf {K L : Type*} [Field K] [Field L] (φ : K →+* L) {E F : Type*} [Fintype E] [Fintype F]
    {T : ℕ} (tetEdge : Fin T → Fin 6 → E) (faceEdge : F → Fin 3 → E) (br : ℕ → K) (r : ℕ) :
    φ (stateSumOf tetEdge faceEdge br r) = stateSumOf tetEdge faceEdge (fun n => φ (br n)) r := by
  simp [stateSumOf, edgeWeight, faceWeight, tetWeight, qFactOf, map_sum, map_prod, map_div₀, map_mul,
    map_pow, map_neg, map_one]

/-- 面权与三条边的排列次序无关。 -/
theorem faceWeight_comp_perm {K : Type*} [Field K] (br : ℕ → K) (y : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3)) :
    faceWeight br (fun j => y (σ j)) = faceWeight br y := by
  unfold faceWeight
  rw [Equiv.sum_comp σ y, Equiv.prod_comp σ (fun j => qFactOf br ((∑ j', y j') / 2 - y j)),
    Equiv.prod_comp σ (fun j => qFactOf br (y j))]

/-- 着色属于 `admissibleColorings` 的条件。 -/
theorem mem_admissibleColorings {E : Type*} [Fintype E] {T : ℕ} {tetEdge : Fin T → Fin 6 → E} {r : ℕ}
    {c : E → ℕ} :
    c ∈ admissibleColorings tetEdge r ↔
      (∀ e, c e < r - 1 ∧ Even (c e)) ∧ ∀ t, Admissible r fun i => c (tetEdge t i) := by
  classical
  unfold admissibleColorings evenColors
  simp [Fintype.mem_piFinset]

/-- 「边着色的总方案数至多为 $r^{\#\text{边}}$」。 -/
theorem card_admissibleColorings_le {E : Type*} [Fintype E] {T : ℕ} (tetEdge : Fin T → Fin 6 → E) (r : ℕ) :
    (admissibleColorings tetEdge r).card ≤ r ^ Fintype.card E := by
  classical
  unfold admissibleColorings
  refine (card_filter_le _ _).trans ?_
  rw [Fintype.card_piFinset, prod_const, card_univ]
  apply Nat.pow_le_pow_left
  unfold evenColors
  refine (card_filter_le _ _).trans ?_
  rw [card_range]
  omega

/-- 锚点：$I'_7=\{0,2,4\}$。 -/
theorem evenColors_anchor : evenColors 7 = {0, 2, 4} := by decide

/-- 锚点：一条边、没有四面体与面、$[n]=n$、$r=5$ 时，可容许着色是 $0$ 与 $2$，状态和为 $|0|+|2|=1+3=4$。 -/
theorem stateSumOf_anchor :
    stateSumOf (Fin.elim0 : Fin 0 → Fin 6 → Unit) (Empty.elim : Empty → Fin 3 → Unit) (fun n : ℕ => (n : ℚ)) 5 = 4 := by
  have hset : admissibleColorings (Fin.elim0 : Fin 0 → Fin 6 → Unit) 5 = {fun _ => 0, fun _ => 2} := by
    ext c
    rw [mem_admissibleColorings]
    simp only [Finset.mem_insert, Finset.mem_singleton, IsEmpty.forall_iff, and_true]
    constructor
    · intro h
      obtain ⟨h1, k, hk⟩ := h ()
      have h02 : c () = 0 ∨ c () = 2 := by omega
      rcases h02 with h0 | h0
      · left
        funext u
        exact h0
      · right
        funext u
        exact h0
    · rintro (rfl | rfl) <;> intro _ <;> exact ⟨by norm_num, by norm_num⟩
  unfold stateSumOf
  rw [hset, Finset.sum_pair (fun h => by simpa using congrFun h ())]
  norm_num [edgeWeight]

/-- 锚点：一个四面体（$T=1$），六条棱叠成一条边，一个面，$[n]=n$、$r=5$。可容许着色是常值 $0$ 与常值 $2$：
常值 $0$ 的项为 $1$；常值 $2$ 的项为边权 $3$ 乘四面体权 $3/2$ 除以面权 $\theta(2,2,2)=-3$，得 $-3/2$。状态和为 $-1/2$。
面权取绝对值时第二项变成 $+3/2$，和为 $5/2$；除以面权改成乘以面权时第二项变成 $-27/2$，和为 $-25/2$。 -/
theorem stateSumOf_tet_anchor :
    stateSumOf (fun (_ : Fin 1) (_ : Fin 6) => ()) (fun (_ : Fin 1) (_ : Fin 3) => ()) (fun n : ℕ => (n : ℚ)) 5 =
      -1 / 2 := by
  have hset : admissibleColorings (fun (_ : Fin 1) (_ : Fin 6) => ()) 5 = {fun _ => 0, fun _ => 2} := by
    ext c
    rw [mem_admissibleColorings]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      obtain ⟨h1, k, hk⟩ := h.1 ()
      have h02 : c () = 0 ∨ c () = 2 := by omega
      rcases h02 with h0 | h0
      · left
        funext u
        exact h0
      · right
        funext u
        exact h0
    · rintro (rfl | rfl)
      · refine ⟨fun _ => ⟨by norm_num, by norm_num⟩, fun _ => ?_⟩
        unfold Admissible Tri
        decide
      · refine ⟨fun _ => ⟨by norm_num, by norm_num⟩, fun _ => ?_⟩
        unfold Admissible Tri
        decide
  have hface2 : faceWeight (fun n : ℕ => (n : ℚ)) (fun _ => 2) = -3 := by
    simp [faceWeight, qFactOf, Finset.prod_Icc_succ_top]
    norm_num
  have hface0 : faceWeight (fun n : ℕ => (n : ℚ)) (fun _ => 0) = 1 := by
    simp [faceWeight, qFactOf]
  unfold stateSumOf
  rw [hset, Finset.sum_pair (fun h => by simpa using congrFun h ())]
  simp only [Fintype.prod_unique]
  rw [tetWeight_anchor.1, tetWeight_anchor.2, hface0, hface2]
  norm_num [edgeWeight]

/-- 原稿第 97 行「将每个公共三角面的权因子开方分配至两侧四面体」对整个剖分：每个面恰好是两个四面体面位的粘合、
面位上的三条棱与面的三条边差一个排列时，面权模之积等于各四面体四个面权模的平方根之积。 -/
theorem prod_faceWeight_eq {E F : Type*} [Fintype E] [Fintype F] {T : ℕ}
    (tetEdge : Fin T → Fin 6 → E) (tetFace : Fin T → Fin 4 → F) (faceEdge : F → Fin 3 → E)
    (hedges : ∀ t i, ∃ σ : Equiv.Perm (Fin 3), ∀ j, faceEdge (tetFace t i) (σ j) = tetEdge t (faceEdgeList i j))
    (htwo : ∀ f, Nat.card {p : Fin T × Fin 4 // tetFace p.1 p.2 = f} = 2) (br : ℕ → ℝ) (c : E → ℕ) :
    ∏ f, |faceWeight br fun j => c (faceEdge f j)| =
      ∏ t, ∏ i, √|faceWeight br fun j => c (tetEdge t (faceEdgeList i j))| := by
  classical
  have hslot : ∀ t i, faceWeight br (fun j => c (tetEdge t (faceEdgeList i j))) =
      faceWeight br (fun j => c (faceEdge (tetFace t i) j)) := by
    intro t i
    obtain ⟨σ, hσ⟩ := hedges t i
    rw [← faceWeight_comp_perm br (fun j => c (faceEdge (tetFace t i) j)) σ]
    simp only [hσ]
  simp only [hslot]
  rw [← Fintype.prod_prod_type' (fun t i => √|faceWeight br fun j => c (faceEdge (tetFace t i) j)|),
    ← Finset.prod_fiberwise' Finset.univ (fun p : Fin T × Fin 4 => tetFace p.1 p.2)
      (fun f => √|faceWeight br fun j => c (faceEdge f j)|)]
  refine Finset.prod_congr rfl fun f _ => ?_
  have hcard : (Finset.univ.filter fun p : Fin T × Fin 4 => tetFace p.1 p.2 = f).card = 2 := by
    rw [← htwo f, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.prod_const, hcard, Real.sq_sqrt (abs_nonneg _)]

/-! ### 原稿第 97 行：单个四面体的对称规范 -/

/-- $r$ 为与 $a$ 互素的奇数、$n\le r-2$ 时 $[n]!\ne0$。 -/
theorem qFact_ne_zero {a r : ℕ} (ha : 1 ≤ a) (hr : Odd r) (hr3 : 3 ≤ r) (hcop : Nat.Coprime a r) {n : ℕ}
    (hn : n ≤ r - 2) : qFact (stepH a r) n ≠ 0 := by
  unfold qFact
  rw [Finset.prod_ne_zero_iff]
  intro m hm
  rw [Finset.mem_Icc] at hm
  have hpos : 0 < Real.sin (π / r) := by
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    apply Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hr0)
    rw [div_lt_iff₀ hr0]
    have : (1 : ℝ) < r := by exact_mod_cast (show 1 < r by omega)
    nlinarith [Real.pi_pos]
  have hm' := abs_sin_ge hr hr3 hcop hm.1 (by omega : m < r)
  unfold qInt
  exact div_ne_zero (fun h0 => by rw [h0, abs_zero] at hm'; linarith)
    (sin_h_ne_zero ha hr hr3 hcop)

/-- 面位 $i$ 上三条棱的颜色之和是 `faceSum c i`。 -/
theorem sum_faceEdgeList (c : Fin 6 → ℕ) (i : Fin 4) : ∑ j, c (faceEdgeList i j) = faceSum c i := by
  fin_cases i <;> simp [faceEdgeList, faceSum, Fin.sum_univ_three]

/-- 每条棱恰好在两个面里：四个面的三边阶乘之积是各棱阶乘之积的平方。 -/
theorem prod_faceEdgeList_qFact (h : ℝ) (c : Fin 6 → ℕ) :
    ∏ i, ∏ j, qFact h (c (faceEdgeList i j)) = (∏ e, qFact h (c e)) ^ 2 := by
  simp [faceEdgeList, Fin.prod_univ_four, Fin.prod_univ_three, Fin.prod_univ_six]
  ring

/-- 可容许着色时，四个面的 $\prod_j[\frac{S_i}2-x_{ij}]!$ 之积等于 $\prod_{a,b}[Q_b-T_a]!$：
每个 $Q_b-T_a$ 恰好是某个面的三色半和减去其中一棱。 -/
theorem prod_face_sub_qFact (h : ℝ) {r : ℕ} {c : Fin 6 → ℕ} (hc : Admissible r c) :
    ∏ i, ∏ j, qFact h ((∑ j', c (faceEdgeList i j')) / 2 - c (faceEdgeList i j)) =
      ∏ i, ∏ j, qFact h (qHalf c j - tHalf c i) := by
  obtain ⟨he, ⟨t1, t2, t3⟩, ⟨t4, t5, t6⟩, ⟨t7, t8, t9⟩, ⟨t10, t11, t12⟩, -⟩ := hc
  obtain ⟨k0, hk0⟩ := (he 0).1
  obtain ⟨k1, hk1⟩ := (he 1).1
  obtain ⟨k2, hk2⟩ := (he 2).1
  obtain ⟨k3, hk3⟩ := (he 3).1
  obtain ⟨k4, hk4⟩ := (he 4).1
  obtain ⟨k5, hk5⟩ := (he 5).1
  simp only [Fin.prod_univ_four, Fin.prod_univ_three, Fin.sum_univ_three, faceEdgeList, qHalf, tHalf, faceSum,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons]
  rw [show (c 1 + c 2 + c 4 + c 5) / 2 - (c 0 + c 1 + c 2) / 2 = (c 0 + c 4 + c 5) / 2 - c 0 by omega,
    show (c 1 + c 2 + c 4 + c 5) / 2 - (c 0 + c 4 + c 5) / 2 = (c 0 + c 1 + c 2) / 2 - c 0 by omega,
    show (c 1 + c 2 + c 4 + c 5) / 2 - (c 1 + c 3 + c 5) / 2 = (c 2 + c 3 + c 4) / 2 - c 3 by omega,
    show (c 1 + c 2 + c 4 + c 5) / 2 - (c 2 + c 3 + c 4) / 2 = (c 1 + c 3 + c 5) / 2 - c 3 by omega,
    show (c 0 + c 2 + c 3 + c 5) / 2 - (c 0 + c 1 + c 2) / 2 = (c 1 + c 3 + c 5) / 2 - c 1 by omega,
    show (c 0 + c 2 + c 3 + c 5) / 2 - (c 0 + c 4 + c 5) / 2 = (c 2 + c 3 + c 4) / 2 - c 4 by omega,
    show (c 0 + c 2 + c 3 + c 5) / 2 - (c 1 + c 3 + c 5) / 2 = (c 0 + c 1 + c 2) / 2 - c 1 by omega,
    show (c 0 + c 2 + c 3 + c 5) / 2 - (c 2 + c 3 + c 4) / 2 = (c 0 + c 4 + c 5) / 2 - c 4 by omega,
    show (c 0 + c 1 + c 3 + c 4) / 2 - (c 0 + c 1 + c 2) / 2 = (c 2 + c 3 + c 4) / 2 - c 2 by omega,
    show (c 0 + c 1 + c 3 + c 4) / 2 - (c 0 + c 4 + c 5) / 2 = (c 1 + c 3 + c 5) / 2 - c 5 by omega,
    show (c 0 + c 1 + c 3 + c 4) / 2 - (c 1 + c 3 + c 5) / 2 = (c 0 + c 4 + c 5) / 2 - c 5 by omega,
    show (c 0 + c 1 + c 3 + c 4) / 2 - (c 2 + c 3 + c 4) / 2 = (c 0 + c 1 + c 2) / 2 - c 2 by omega]
  ring

/-- 面权的模：$|\theta(x)|=\prod_j|[\frac S2-x_j]!|\cdot|[\frac S2+1]!|/\prod_j|[x_j]!|$。 -/
theorem abs_faceWeight (h : ℝ) (x : Fin 3 → ℕ) :
    |faceWeight (qInt h) x| =
      |∏ j, qFact h ((∑ j', x j') / 2 - x j)| * |qFact h ((∑ j, x j) / 2 + 1)| / |∏ j, qFact h (x j)| := by
  unfold faceWeight
  rw [abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rfl

/-- 原稿第 97 行「将每个公共三角面的权因子开方分配至两侧四面体，即得本文采用的对称 $6j$-符号规范 [6, 第 2 节]」：
可容许着色的四面体权的模除以四个面权模的平方根，等于式 (3.1) 的显式和（上限 $\min_jQ_j$）的模。 -/
theorem symSixj_eq {a r : ℕ} (ha : 1 ≤ a) (hr : Odd r) (hr3 : 3 ≤ r) (hcop : Nat.Coprime a r)
    {c : Fin 6 → ℕ} (hc : Admissible r c) :
    |tetWeight (qInt (stepH a r)) c| / ∏ i, √|faceWeight (qInt (stepH a r)) fun j => c (faceEdgeList i j)| =
      |∑ k ∈ Icc (kMin c) (qMin c), racahTerm (stepH a r) c k| := by
  set h := stepH a r with hh
  set P := ∏ i, ∏ j, qFact h (qHalf c j - tHalf c i) with hP
  set E := ∏ e, qFact h (c e) with hE
  set Tf := ∏ i, qFact h (tHalf c i + 1) with hTf
  set S := ∑ k ∈ Icc (kMin c) (qMin c), racahInner h c k with hS
  have hE0 : E ≠ 0 := by
    rw [hE, Finset.prod_ne_zero_iff]
    intro e _
    exact qFact_ne_zero ha hr hr3 hcop ((hc.1 e).2)
  have hEabs : 0 < |E| := abs_pos.mpr hE0
  -- 四面体权
  have htet : tetWeight (qInt h) c = P / E * S := rfl
  -- 四个面权的模之积
  have hfaces : ∏ i, |faceWeight (qInt h) fun j => c (faceEdgeList i j)| = |P| * |Tf| / |E| ^ 2 := by
    simp only [abs_faceWeight, sum_faceEdgeList]
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, ← Finset.abs_prod, ← Finset.abs_prod,
      ← Finset.abs_prod]
    have h1 := prod_face_sub_qFact h hc
    simp only [sum_faceEdgeList] at h1
    rw [h1, prod_faceEdgeList_qFact, abs_pow]
    rfl
  have hsqrt : ∏ i, √|faceWeight (qInt h) fun j => c (faceEdgeList i j)| = √|P| * √|Tf| / |E| := by
    rw [← Real.sqrt_prod _ (fun i _ => abs_nonneg _), hfaces, Real.sqrt_div' _ (by positivity),
      Real.sqrt_sq (abs_nonneg _), Real.sqrt_mul (abs_nonneg _)]
  have hrhs : ∑ k ∈ Icc (kMin c) (qMin c), racahTerm h c k = racahD h c * S := by
    rw [hS, Finset.mul_sum]
    rfl
  have hD : racahD h c = √|P| / √|Tf| := by
    unfold racahD
    rw [abs_div, Real.sqrt_div' _ (abs_nonneg _)]
  rw [htet, hsqrt, hrhs, abs_mul, abs_mul, abs_div, hD, abs_of_nonneg (by positivity : 0 ≤ √|P| / √|Tf|)]
  rcases eq_or_ne (√|P|) 0 with h0 | h0
  · rw [h0]
    have : |P| = 0 := by
      have := Real.sqrt_eq_zero'.mp h0
      linarith [abs_nonneg P]
    rw [this]
    simp
  · rcases eq_or_ne (√|Tf|) 0 with h1 | h1
    · rw [h1]
      simp
    · calc |P| / |E| * |S| / (√|P| * √|Tf| / |E|) = (√|P| * √|P|) / (√|P| * √|Tf|) * |S| := by
            rw [Real.mul_self_sqrt (abs_nonneg P)]
            field_simp
        _ = √|P| / √|Tf| * |S| := by rw [mul_div_mul_left _ _ h0]

end LinearVolumeBound
