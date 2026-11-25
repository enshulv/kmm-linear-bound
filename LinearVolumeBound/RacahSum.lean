module

public import LinearVolumeBound.SectionFourPrime

/-!
# 第 3 节：Racah 和与逐项取模的单项估计（原稿第 157 至 196 行，第 346 行前半）

短版路线（原稿第 75、346 行）：对 Racah 和 (3.1) 逐项取模，每项的大小由 $h\log|t_k|=\Phi+O_a(h\log r)$
控制（式 (3.2)），再用第 4' 节的 $\Phi\le c_{\mathrm{abs}}$，得到对称量子 $6j$-符号的上界
$|\{6j\}|\le C_ar^{b_a}e^{c_{\mathrm{abs}}/h}$。交替分支（第 197 行以后的 Abel–Plana 与围道积分）只服务于加强版，
不在本文件。

## 6j 符号的定义

按 [`docs/证明分析/证明结构.md`](../docs/证明分析/证明结构.md)〈采用的做法〉，本项目直接拿式 (3.1) 的显式和当作
对称量子 $6j$-符号的模：`sixjAbs`。式 (3.1) 与真正的量子 $6j$-符号相等（Racah 阶乘公式，文献 [5]）属于拓扑几何层，
阶段 4 以公理接入。原稿说「略去与求和指标无关的单位模相位」，所以模不受相位影响。

## 约定值

- 自然数减法 `k - T i`、`Q j - k` 在 `0` 截断。和式只取 $k_-\le k\le k_+$，这时 $k\ge T_i$、$k\le Q_j$，截断不发生。
- `Real.log 0 = 0`：$h\log|t_k|$ 只在 $t_k\ne0$ 时有意义；`racahTerm_ne_zero` 证明求和范围内 $t_k\ne0$。
- 除以 0 得 0：$[m]=\sin(mh)/\sin h$ 要求 $\sin h\ne0$，`sin_h_ne_zero` 给出。

## 四面体的记号

六条棱记作 $c_0,\ldots,c_5$，四个面是 $(0,1,2)$、$(0,4,5)$、$(1,3,5)$、$(2,3,4)$，三组对棱是 $(0,3)$、$(1,4)$、$(2,5)$。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Finset

/-! ### 量子整数与阶乘（第 167、177 行） -/

/-- $[m]=\sin(mh)/\sin h$。 -/
noncomputable def qInt (h : ℝ) (m : ℕ) : ℝ := Real.sin (m * h) / Real.sin h

/-- $[n]!=\prod_{m=1}^n[m]$，$[0]!=1$。 -/
noncomputable def qFact (h : ℝ) (n : ℕ) : ℝ := ∏ m ∈ Finset.Icc 1 n, qInt h m

/-- $F(n)=\prod_{m=1}^n|2\sin(mh)|$，$F(0)=1$（第 177 行）。 -/
noncomputable def fProd (h : ℝ) (n : ℕ) : ℝ := ∏ m ∈ Finset.Icc 1 n, |2 * Real.sin (m * h)|

/-- 步长 $h=2\pi a/r$（第 83 行）。 -/
noncomputable def stepH (a r : ℕ) : ℝ := 2 * π * a / r

/-! ### 着色（第 167 行） -/

/-- 四个面的三色和。 -/
def faceSum (c : Fin 6 → ℕ) : Fin 4 → ℕ :=
  ![c 0 + c 1 + c 2, c 0 + c 4 + c 5, c 1 + c 3 + c 5, c 2 + c 3 + c 4]

/-- 「四个面的三色半和为 $T_i$」。 -/
def tHalf (c : Fin 6 → ℕ) (i : Fin 4) : ℕ := faceSum c i / 2

/-- 「对三组对棱分别删去该组两棱，记剩余四棱颜色的半和为 $Q_j$」。 -/
def qHalf (c : Fin 6 → ℕ) : Fin 3 → ℕ :=
  ![(c 1 + c 2 + c 4 + c 5) / 2, (c 0 + c 2 + c 3 + c 5) / 2, (c 0 + c 1 + c 3 + c 4) / 2]

/-- 三角不等式。 -/
def Tri (x y z : ℕ) : Prop := x ≤ y + z ∧ y ≤ x + z ∧ z ≤ x + y

/-- 可容许着色：「六条边的颜色取自 $\{0,\ldots,r-2\}$，在偶色理论中均为偶数；每个三角面的三边色满足三角不等式，
且其和为不超过 $2r-4$ 的偶数」。 -/
def Admissible (r : ℕ) (c : Fin 6 → ℕ) : Prop :=
  (∀ e, Even (c e) ∧ c e ≤ r - 2) ∧
  Tri (c 0) (c 1) (c 2) ∧ Tri (c 0) (c 4) (c 5) ∧ Tri (c 1) (c 3) (c 5) ∧ Tri (c 2) (c 3) (c 4) ∧
  (∀ i, faceSum c i ≤ 2 * r - 4)

/-- 「每条棱在四个面和三个四棱组中各出现两次，故 $\sum_iT_i=\sum_jQ_j$」。 -/
theorem sum_tHalf_eq_sum_qHalf {r : ℕ} {c : Fin 6 → ℕ} (hc : Admissible r c) :
    ∑ i, tHalf c i = ∑ j, qHalf c j := by
  have he : ∀ e, c e % 2 = 0 := fun e => Nat.even_iff.mp (hc.1 e).1
  have h0 := he 0
  have h1 := he 1
  have h2 := he 2
  have h3 := he 3
  have h4 := he 4
  have h5 := he 5
  simp [tHalf, qHalf, faceSum, Fin.sum_univ_four, Fin.sum_univ_three]
  omega

/-- 「每个 $Q_j-T_i$ 均可表为某面的三色半和减去其中一棱颜色，从而满足 $0\le Q_j-T_i\le r-2$」。 -/
theorem tHalf_le_qHalf {r : ℕ} {c : Fin 6 → ℕ} (hc : Admissible r c) (i : Fin 4) (j : Fin 3) :
    tHalf c i ≤ qHalf c j ∧ qHalf c j - tHalf c i ≤ r - 2 := by
  obtain ⟨hev, t0, t1, t2, t3, hsum⟩ := hc
  obtain ⟨p0, p1, p2⟩ := t0
  obtain ⟨q0, q1, q2⟩ := t1
  obtain ⟨s0, s1, s2⟩ := t2
  obtain ⟨u0, u1, u2⟩ := t3
  have he : ∀ e, c e % 2 = 0 := fun e => Nat.even_iff.mp (hev e).1
  have f0 := hsum 0
  have f1 := hsum 1
  have f2 := hsum 2
  have f3 := hsum 3
  have e0 := he 0
  have e1 := he 1
  have e2 := he 2
  have e3 := he 3
  have e4 := he 4
  have e5 := he 5
  fin_cases i <;> fin_cases j <;> simp [tHalf, qHalf, faceSum] at f0 f1 f2 f3 ⊢ <;> omega

/-- $T_i\le r-2$（面和 $\le 2r-4$；用于 $T_i+1<r$）。 -/
theorem tHalf_le {r : ℕ} {c : Fin 6 → ℕ} (hc : Admissible r c) (i : Fin 4) : tHalf c i ≤ r - 2 := by
  obtain ⟨_, _, _, _, _, hsum⟩ := hc
  have := hsum i
  unfold tHalf
  omega

/-! ### Racah 和（式 (3.1)） -/

/-- 求和下限 $k_-=\max_iT_i$。 -/
def kMin (c : Fin 6 → ℕ) : ℕ := Finset.univ.sup (tHalf c)

/-- 求和上限 $k_+=\min(r-2,Q_1,Q_2,Q_3)$。 -/
def kMax (r : ℕ) (c : Fin 6 → ℕ) : ℕ := min (r - 2) (min (qHalf c 0) (min (qHalf c 1) (qHalf c 2)))

/-- 和式里与 $k$ 有关的部分 $(-1)^k[k+1]!/\left(\prod_i[k-T_i]!\prod_j[Q_j-k]!\right)$。 -/
noncomputable def racahInner (h : ℝ) (c : Fin 6 → ℕ) (k : ℕ) : ℝ :=
  (-1) ^ k * qFact h (k + 1) / ((∏ i, qFact h (k - tHalf c i)) * ∏ j, qFact h (qHalf c j - k))

/-- $|D|=\left|\prod_{i,j}[Q_j-T_i]!/\prod_i[T_i+1]!\right|^{1/2}$。 -/
noncomputable def racahD (h : ℝ) (c : Fin 6 → ℕ) : ℝ :=
  Real.sqrt |(∏ i, ∏ j, qFact h (qHalf c j - tHalf c i)) / ∏ i, qFact h (tHalf c i + 1)|

/-- 单项 $t_k$（略去单位模相位，$D$ 取正的模）。 -/
noncomputable def racahTerm (h : ℝ) (c : Fin 6 → ℕ) (k : ℕ) : ℝ := racahD h c * racahInner h c k

/-- 对称量子 $6j$-符号的模：$\left|\sum_{k=k_-}^{k_+}t_k\right|$（式 (3.1)）。 -/
noncomputable def sixjAbs (a r : ℕ) (c : Fin 6 → ℕ) : ℝ :=
  |∑ k ∈ Finset.Icc (kMin c) (kMax r c), racahTerm (stepH a r) c k|

/-! ### 第 175 至 179 行 -/

/-- $r$ 为奇数、与 $a$ 互素、$r\ge 3$ 时 $\sin h\ne0$。 -/
theorem sin_h_ne_zero {a r : ℕ} (ha : 1 ≤ a) (hr : Odd r) (hr3 : 3 ≤ r) (hcop : Nat.Coprime a r) :
    Real.sin (stepH a r) ≠ 0 := by
  intro hs
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hs
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  unfold stepH at hn
  rw [eq_div_iff hr0.ne'] at hn
  have key : (n : ℝ) * r = 2 * a :=
    mul_right_cancel₀ Real.pi_ne_zero (by linear_combination hn)
  have keyZ : n * (r : ℤ) = 2 * (a : ℤ) := by exact_mod_cast key
  have hdvd : (r : ℤ) ∣ 2 * (a : ℤ) := ⟨n, by rw [← keyZ]; ring⟩
  have hdvdN : r ∣ 2 * a := by exact_mod_cast hdvd
  have h2 : r ∣ 2 := Nat.Coprime.dvd_of_dvd_mul_right hcop.symm hdvdN
  have := Nat.le_of_dvd (by norm_num) h2
  omega

/-- 「当 $k\ge r-1$ 时分子出现因子 $[r]=0$」：$[r]=0$。 -/
theorem qInt_r_eq_zero (a r : ℕ) (hr : r ≠ 0) : qInt (stepH a r) r = 0 := by
  have harg : (r : ℝ) * stepH a r = ((2 * a : ℕ) : ℝ) * π := by
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
    unfold stepH
    push_cast
    field_simp
  unfold qInt
  rw [harg, Real.sin_nat_mul_pi, zero_div]

/-- 「非零采样值满足 $|\sin(mh)|\ge\sin(\pi/r)$」（第 185 行）：$1\le m<r$ 时。 -/
theorem abs_sin_ge {a r m : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) (hcop : Nat.Coprime a r) (hm1 : 1 ≤ m)
    (hm : m < r) : Real.sin (π / r) ≤ |Real.sin (m * stepH a r)| := by
  sorry

/-- $F(n)>0$（$n<r$）。 -/
theorem fProd_pos {a r n : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) (hcop : Nat.Coprime a r) (hn : n < r) :
    0 < fProd (stepH a r) n := by
  unfold fProd
  apply Finset.prod_pos
  intro m hm
  rw [Finset.mem_Icc] at hm
  have hs := abs_sin_ge hr hr3 hcop hm.1 (lt_of_le_of_lt hm.2 hn)
  have hr1 : (1 : ℝ) < r := by exact_mod_cast (by omega : 1 < r)
  have hpos : 0 < Real.sin (π / r) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact div_pos Real.pi_pos (by linarith)
    · exact div_lt_self Real.pi_pos hr1
  rw [abs_mul, abs_two]
  exact mul_pos two_pos (lt_of_lt_of_le hpos hs)

/-- 「将 $|[n]!|=F(n)/|2\sin h|^n$ 代入」。 -/
theorem abs_qFact (h : ℝ) (hh : Real.sin h ≠ 0) (n : ℕ) :
    |qFact h n| = fProd h n / |2 * Real.sin h| ^ n := by
  have hu : |Real.sin h| ≠ 0 := abs_ne_zero.mpr hh
  have h2 : ∀ m : ℕ, |2 * Real.sin (m * h)| = 2 * |Real.sin (m * h)| :=
    fun m => by rw [abs_mul, abs_two]
  unfold qFact qInt fProd
  simp only [Finset.prod_div_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel,
    abs_div, abs_pow, Finset.abs_prod, h2, Finset.prod_mul_distrib, mul_pow, abs_mul, abs_two]
  rw [mul_div_mul_left _ _ (pow_ne_zero n two_ne_zero)]

/-- 逐项商的乘积：$\prod_i f_i/u^{n_i}=(\prod_i f_i)/u^{\sum_i n_i}$。 -/
theorem s3a_prod_div_pow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (n : ι → ℕ) (u : ℝ) :
    ∏ i ∈ s, f i / u ^ n i = (∏ i ∈ s, f i) / u ^ (∑ i ∈ s, n i) := by
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]

/-- 求和范围内的下标界，以及两条指数恒等式：$\sum_i(k-T_i)+\sum_j(Q_j-k)=k$，
$\sum_i(T_i+1)=\sum_{i,j}(Q_j-T_i)+4$。 -/
theorem s3a_bounds {r : ℕ} (hr3 : 3 ≤ r) {c : Fin 6 → ℕ} (hc : Admissible r c) {k : ℕ}
    (hk0 : kMin c ≤ k) (hk1 : k ≤ kMax r c) :
    (∀ i, tHalf c i ≤ k) ∧ (∀ j, k ≤ qHalf c j) ∧ k + 1 < r ∧ (∀ i, tHalf c i + 1 < r) ∧
      (∀ i j, qHalf c j - tHalf c i < r) ∧ (∀ i, k - tHalf c i < r) ∧ (∀ j, qHalf c j - k < r) ∧
      (∑ i, (k - tHalf c i)) + (∑ j, (qHalf c j - k)) = k ∧
      (∑ i, (tHalf c i + 1)) = (∑ i, ∑ j, (qHalf c j - tHalf c i)) + 4 := by
  have hkT : ∀ i, tHalf c i ≤ k := fun i => le_trans (Finset.le_sup (Finset.mem_univ i)) hk0
  have hkMQ : ∀ j : Fin 3, kMax r c ≤ qHalf c j := by
    intro j
    unfold kMax
    fin_cases j <;> simp [min_le_iff]
  have hkQ : ∀ j : Fin 3, k ≤ qHalf c j := fun j => le_trans hk1 (hkMQ j)
  have hkr : k ≤ r - 2 := le_trans hk1 (min_le_left _ _)
  have hTQ : ∀ i j, tHalf c i ≤ qHalf c j := fun i j => (tHalf_le_qHalf hc i j).1
  have hTQ' : ∀ i j, qHalf c j - tHalf c i ≤ r - 2 := fun i j => (tHalf_le_qHalf hc i j).2
  have hT2 : ∀ i, tHalf c i ≤ r - 2 := fun i => tHalf_le hc i
  have hS4 : tHalf c 0 + tHalf c 1 + tHalf c 2 + tHalf c 3 = qHalf c 0 + qHalf c 1 + qHalf c 2 := by
    have := sum_tHalf_eq_sum_qHalf hc
    simp only [Fin.sum_univ_four, Fin.sum_univ_three] at this
    exact this
  have t00 := hTQ 0 0
  have t01 := hTQ 0 1
  have t02 := hTQ 0 2
  have t10 := hTQ 1 0
  have t11 := hTQ 1 1
  have t12 := hTQ 1 2
  have t20 := hTQ 2 0
  have t21 := hTQ 2 1
  have t22 := hTQ 2 2
  have t30 := hTQ 3 0
  have t31 := hTQ 3 1
  have t32 := hTQ 3 2
  have a0 := hkT 0
  have a1 := hkT 1
  have a2 := hkT 2
  have a3 := hkT 3
  have b0 := hkQ 0
  have b1 := hkQ 1
  have b2 := hkQ 2
  refine ⟨hkT, hkQ, by omega, fun i => by have := hT2 i; omega,
    fun i j => by have := hTQ' i j; omega, fun i => by omega,
    fun j => by have := hTQ' 0 j; have := hkT 0; omega, ?_, ?_⟩
  · simp only [Fin.sum_univ_four, Fin.sum_univ_three]
    omega
  · simp only [Fin.sum_univ_four, Fin.sum_univ_three]
    omega

/-- 「并约去 $|2\sin h|$ 的公幂，得」第 179 行：
$|t_k|=|2\sin h|\left(\frac{\prod_{i,j}F(Q_j-T_i)}{\prod_iF(T_i+1)}\right)^{1/2}\frac{F(k+1)}{\prod_iF(k-T_i)\prod_jF(Q_j-k)}$。 -/
theorem abs_racahTerm {a r : ℕ} (ha : 1 ≤ a) (hr : Odd r) (hr3 : 3 ≤ r) (hcop : Nat.Coprime a r)
    {c : Fin 6 → ℕ} (hc : Admissible r c) {k : ℕ} (hk0 : kMin c ≤ k) (hk1 : k ≤ kMax r c) :
    |racahTerm (stepH a r) c k| =
      |2 * Real.sin (stepH a r)| *
        Real.sqrt ((∏ i, ∏ j, fProd (stepH a r) (qHalf c j - tHalf c i)) /
          ∏ i, fProd (stepH a r) (tHalf c i + 1)) *
        (fProd (stepH a r) (k + 1) /
          ((∏ i, fProd (stepH a r) (k - tHalf c i)) * ∏ j, fProd (stepH a r) (qHalf c j - k))) := by
  obtain ⟨hkT, hkQ, hk1r, hTp, hQT, hkTi, hQk, hK, hAB⟩ := s3a_bounds hr3 hc hk0 hk1
  have hsin : Real.sin (stepH a r) ≠ 0 := sin_h_ne_zero ha hr hr3 hcop
  have hu : 0 < |2 * Real.sin (stepH a r)| := abs_pos.mpr (mul_ne_zero two_ne_zero hsin)
  have hu0 : |2 * Real.sin (stepH a r)| ≠ 0 := hu.ne'
  have hq : ∀ n : ℕ, |qFact (stepH a r) n| = fProd (stepH a r) n / |2 * Real.sin (stepH a r)| ^ n :=
    fun n => abs_qFact _ hsin n
  have hX : 0 < ∏ i, ∏ j, fProd (stepH a r) (qHalf c j - tHalf c i) :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => fProd_pos hr hr3 hcop (hQT i j)
  have hY : 0 < ∏ i, fProd (stepH a r) (tHalf c i + 1) :=
    Finset.prod_pos fun i _ => fProd_pos hr hr3 hcop (hTp i)
  have hP : 0 < ∏ i, fProd (stepH a r) (k - tHalf c i) :=
    Finset.prod_pos fun i _ => fProd_pos hr hr3 hcop (hkTi i)
  have hQ : 0 < ∏ j, fProd (stepH a r) (qHalf c j - k) :=
    Finset.prod_pos fun j _ => fProd_pos hr hr3 hcop (hQk j)
  have hY0 : ∏ i, fProd (stepH a r) (tHalf c i + 1) ≠ 0 := hY.ne'
  have hP0 : ∏ i, fProd (stepH a r) (k - tHalf c i) ≠ 0 := hP.ne'
  have hQ0 : ∏ j, fProd (stepH a r) (qHalf c j - k) ≠ 0 := hQ.ne'
  have hNM : |(∏ i, ∏ j, qFact (stepH a r) (qHalf c j - tHalf c i)) /
      ∏ i, qFact (stepH a r) (tHalf c i + 1)| =
      ((∏ i, ∏ j, fProd (stepH a r) (qHalf c j - tHalf c i)) /
        ∏ i, fProd (stepH a r) (tHalf c i + 1)) * |2 * Real.sin (stepH a r)| ^ 4 := by
    have hN : |∏ i, ∏ j, qFact (stepH a r) (qHalf c j - tHalf c i)| =
        (∏ i, ∏ j, fProd (stepH a r) (qHalf c j - tHalf c i)) /
          |2 * Real.sin (stepH a r)| ^ (∑ i, ∑ j, (qHalf c j - tHalf c i)) := by
      simp only [Finset.abs_prod, hq, s3a_prod_div_pow]
    have hM : |∏ i, qFact (stepH a r) (tHalf c i + 1)| =
        (∏ i, fProd (stepH a r) (tHalf c i + 1)) /
          |2 * Real.sin (stepH a r)| ^ (∑ i, (tHalf c i + 1)) := by
      simp only [Finset.abs_prod, hq, s3a_prod_div_pow]
    rw [abs_div, hN, hM, hAB, pow_add]
    field_simp
  have hD : |racahD (stepH a r) c| =
      Real.sqrt ((∏ i, ∏ j, fProd (stepH a r) (qHalf c j - tHalf c i)) /
        ∏ i, fProd (stepH a r) (tHalf c i + 1)) * |2 * Real.sin (stepH a r)| ^ 2 := by
    unfold racahD
    rw [abs_of_nonneg (Real.sqrt_nonneg _), hNM, Real.sqrt_mul (div_pos hX hY).le,
      show |2 * Real.sin (stepH a r)| ^ 4 = (|2 * Real.sin (stepH a r)| ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hI : |racahInner (stepH a r) c k| =
      fProd (stepH a r) (k + 1) /
        (|2 * Real.sin (stepH a r)| *
          ((∏ i, fProd (stepH a r) (k - tHalf c i)) * ∏ j, fProd (stepH a r) (qHalf c j - k))) := by
    unfold racahInner
    rw [abs_div, abs_mul ((-1 : ℝ) ^ k), abs_mul (∏ i, qFact (stepH a r) (k - tHalf c i))]
    simp only [abs_pow, abs_neg, abs_one, one_pow, one_mul, Finset.abs_prod, hq,
      s3a_prod_div_pow]
    have hup : |2 * Real.sin (stepH a r)| ^ (k + 1) =
        |2 * Real.sin (stepH a r)| *
          (|2 * Real.sin (stepH a r)| ^ (∑ i, (k - tHalf c i)) *
            |2 * Real.sin (stepH a r)| ^ (∑ j, (qHalf c j - k))) := by
      rw [← pow_add, hK, pow_succ, mul_comm]
    rw [hup]
    field_simp
  rw [racahTerm, abs_mul, hD, hI]
  field_simp

/-- 求和范围内 $t_k\ne0$（约定值说明用）。 -/
theorem racahTerm_ne_zero {a r : ℕ} (ha : 1 ≤ a) (hr : Odd r) (hr3 : 3 ≤ r) (hcop : Nat.Coprime a r)
    {c : Fin 6 → ℕ} (hc : Admissible r c) {k : ℕ} (hk0 : kMin c ≤ k) (hk1 : k ≤ kMax r c) :
    racahTerm (stepH a r) c k ≠ 0 := by
  obtain ⟨hkT, hkQ, hk1r, hTp, hQT, hkTi, hQk, hK, hAB⟩ := s3a_bounds hr3 hc hk0 hk1
  have hu : 0 < |2 * Real.sin (stepH a r)| :=
    abs_pos.mpr (mul_ne_zero two_ne_zero (sin_h_ne_zero ha hr hr3 hcop))
  have hX : 0 < ∏ i, ∏ j, fProd (stepH a r) (qHalf c j - tHalf c i) :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => fProd_pos hr hr3 hcop (hQT i j)
  have hY : 0 < ∏ i, fProd (stepH a r) (tHalf c i + 1) :=
    Finset.prod_pos fun i _ => fProd_pos hr hr3 hcop (hTp i)
  have hP : 0 < ∏ i, fProd (stepH a r) (k - tHalf c i) :=
    Finset.prod_pos fun i _ => fProd_pos hr hr3 hcop (hkTi i)
  have hQ : 0 < ∏ j, fProd (stepH a r) (qHalf c j - k) :=
    Finset.prod_pos fun j _ => fProd_pos hr hr3 hcop (hQk j)
  have hF1 : 0 < fProd (stepH a r) (k + 1) := fProd_pos hr hr3 hcop hk1r
  refine abs_pos.mp ?_
  rw [abs_racahTerm ha hr hr3 hcop hc hk0 hk1]
  exact mul_pos (mul_pos hu (Real.sqrt_pos.mpr (div_pos hX hY))) (div_pos hF1 (mul_pos hP hQ))

/-! ### 第 183 至 187 行：黎曼和渐近

原文（第 185 行）：「将 $[0,nh]$ 划分为长为 $h$ 的子区间，$h\log F(n)$ 即对应的右端点黎曼和。邻近 $\pi\mathbb Z$ 的网格区间
仅 $O_a(1)$ 个，其上对数奇点的积分绝对值为 $O(h(1+|\log h|))$；因 $r$ 为奇数且与 $a$ 互素，非零采样值满足
$|\sin(mh)|\ge\sin(\pi/r)$，对数绝对值不超过 $O_a(\log r)$。其余部分可拆为有限个单调段，各段求积误差不超过步长与
总变差之积，仍为 $O_a(h\log r)$。指标平移 $1$ 个单位产生的误差同样吸收在 $O_a(h\log r)$ 中。」

下面四条把这段的每个零件写成陈述，`riemann_sum_estimate` 由它们拼出。 -/

/-- 「非零采样值……对数绝对值不超过 $O_a(\log r)$」：$1\le m<r$ 时 $|\log|2\sin(mh)||\le\log r$
（由 `abs_sin_ge` 与 $\sin(\pi/r)\ge 2/r$）。 -/
theorem abs_log_sample_le {a r m : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) (hcop : Nat.Coprime a r) (hm1 : 1 ≤ m)
    (hm : m < r) : abs (Real.log |2 * Real.sin (m * stepH a r)|) ≤ Real.log r := by
  sorry

/-- 「其上对数奇点的积分绝对值为 $O(h(1+|\log h|))$」：长为 $h\le1$ 的任一区间上
$\left|\int_u^{u+h}\log|2\sin w|\,dw\right|\le Ch(1+|\log h|)$，$C$ 是绝对常数。 -/
theorem abs_integral_log_cell_le :
    ∃ C : ℝ, ∀ u h : ℝ, 0 < h → h ≤ 1 →
      abs (∫ w in u..u + h, Real.log |2 * Real.sin w|) ≤ C * h * (1 + |Real.log h|) := by
  sorry

/-- 「各段求积误差不超过步长与总变差之积」的单格形式：$\varphi$ 在 $[u,u+h]$ 上单调增时，右端点值乘 $h$ 与积分之差
不超过 $h|\varphi(u+h)-\varphi(u)|$。 -/
theorem abs_right_sub_integral_le_of_monotoneOn {φ : ℝ → ℝ} {u h : ℝ} (hh : 0 ≤ h)
    (hφ : MonotoneOn φ (Set.Icc u (u + h))) :
    |h * φ (u + h) - ∫ w in u..u + h, φ w| ≤ h * |φ (u + h) - φ u| := by
  sorry

/-- 同上，单调减的情形。 -/
theorem abs_right_sub_integral_le_of_antitoneOn {φ : ℝ → ℝ} {u h : ℝ} (hh : 0 ≤ h)
    (hφ : AntitoneOn φ (Set.Icc u (u + h))) :
    |h * φ (u + h) - ∫ w in u..u + h, φ w| ≤ h * |φ (u + h) - φ u| := by
  sorry

/-- 「可拆为有限个单调段」：$\varphi(w)=\log|2\sin w|$ 在 $(k\pi,k\pi+\pi/2]$ 上增。 -/
theorem log_abs_two_sin_monotoneOn (k : ℤ) :
    MonotoneOn (fun w => Real.log |2 * Real.sin w|) (Set.Ioc (k * π) (k * π + π / 2)) := by
  sorry

/-- $\varphi$ 在 $[k\pi+\pi/2,(k+1)\pi)$ 上减。 -/
theorem log_abs_two_sin_antitoneOn (k : ℤ) :
    AntitoneOn (fun w => Real.log |2 * Real.sin w|) (Set.Ico (k * π + π / 2) ((k + 1) * π)) := by
  sorry

/-- 「指标平移 $1$ 个单位产生的误差」：$|\Lambda(t+h)-\Lambda(t)|\le Ch(1+|\log h|)$（由 `abs_integral_log_cell_le`）。 -/
theorem abs_lobachevsky_shift_le :
    ∃ C : ℝ, ∀ t h : ℝ, 0 < h → h ≤ 1 →
      |lobachevsky (t + h) - lobachevsky t| ≤ C * h * (1 + |Real.log h|) := by
  sorry

/-- 「对所有 $0\le n<r$，有一致估计 $h\log F(n)=-\Lambda(nh)+O_a(h\log r)$」：对每个 $a\ge1$，存在常数 $C$，
使得对所有与 $a$ 互素的奇数 $r\ge3$ 与 $0\le n<r$，$|h\log F(n)+\Lambda(nh)|\le Ch\log r$。 -/
theorem riemann_sum_estimate (a : ℕ) (ha : 1 ≤ a) :
    ∃ C : ℝ, ∀ r : ℕ, Odd r → 3 ≤ r → Nat.Coprime a r → ∀ n : ℕ, n < r →
      |stepH a r * Real.log (fProd (stepH a r) n) + lobachevsky (n * stepH a r)| ≤
        C * stepH a r * Real.log r := by
  sorry

/-! ### 第 191 至 193 行：化成 Φ（式 (3.2)） -/

/-- 未折叠的八个角：$x_i=h(k-T_i)$。 -/
noncomputable def xAng (h : ℝ) (c : Fin 6 → ℕ) (k : ℕ) (i : Fin 4) : ℝ := h * ((k : ℝ) - tHalf c i)

/-- 未折叠的八个角：$y_j=h(Q_j-k)$（$j\le3$），$y_4=-hk$。 -/
noncomputable def yAng (h : ℝ) (c : Fin 6 → ℕ) (k : ℕ) : Fin 4 → ℝ :=
  ![h * ((qHalf c 0 : ℝ) - k), h * ((qHalf c 1 : ℝ) - k), h * ((qHalf c 2 : ℝ) - k), -(h * k)]

/-- 「原八数之和为 $0$」。 -/
theorem sum_angles_eq_zero {r : ℕ} {c : Fin 6 → ℕ} (hc : Admissible r c) (h : ℝ) (k : ℕ) :
    ∑ i, xAng h c k i + ∑ j, yAng h c k j = 0 := by
  have hR : ∑ i, (tHalf c i : ℝ) = ∑ j, (qHalf c j : ℝ) := by
    exact_mod_cast sum_tHalf_eq_sum_qHalf hc
  simp [xAng, yAng, Fin.sum_univ_four, Fin.sum_univ_three] at hR ⊢
  linear_combination (-h) * hR

/-- 模 $\pi$ 归约到 $[0,\pi)$。 -/
noncomputable def reducePi (t : ℝ) : ℝ := toIcoMod Real.pi_pos 0 t

/-- $\Lambda(t-n\pi)=\Lambda(t)$，$n\in\mathbb Z$（由 $\Lambda$ 以 $\pi$ 为周期）。 -/
theorem s3a_lobachevsky_sub_intPi (t : ℝ) (n : ℤ) : lobachevsky (t - n * π) = lobachevsky t :=
  Function.Periodic.sub_int_mul_eq (lobachevsky_add_pi : Function.Periodic lobachevsky π) n

/-- 归约写成减去整数倍的 $\pi$。 -/
theorem s3a_reducePi_eq (t : ℝ) : reducePi t = t - (toIcoDiv Real.pi_pos 0 t : ℝ) * π := by
  have h := toIcoMod_sub_self Real.pi_pos 0 t
  rw [zsmul_eq_mul] at h
  push_cast at h
  unfold reducePi
  linarith

/-- 归约落在 $[0,\pi)$。 -/
theorem s3a_reducePi_mem (t : ℝ) : 0 ≤ reducePi t ∧ reducePi t < π := by
  have h := toIcoMod_mem_Ico Real.pi_pos 0 t
  rw [zero_add] at h
  exact h

theorem s3a_lobachevsky_reducePi (t : ℝ) : lobachevsky (reducePi t) = lobachevsky t := by
  rw [s3a_reducePi_eq t]
  exact s3a_lobachevsky_sub_intPi t _

theorem s3a_lobachevsky_reducePi_add (s t : ℝ) :
    lobachevsky (reducePi s + reducePi t) = lobachevsky (s + t) := by
  rw [s3a_reducePi_eq s, s3a_reducePi_eq t]
  have e : (s - (toIcoDiv Real.pi_pos 0 s : ℝ) * π) + (t - (toIcoDiv Real.pi_pos 0 t : ℝ) * π)
      = (s + t) - ((toIcoDiv Real.pi_pos 0 s + toIcoDiv Real.pi_pos 0 t : ℤ) : ℝ) * π := by
    push_cast
    ring
  rw [e]
  exact s3a_lobachevsky_sub_intPi _ _

/-- 「将八个实数……模 $\pi$ 归约至 $[0,\pi)$」后 Φ 不变（Λ 以 π 为周期），归约后的角满足 `Reduced`。 -/
theorem octaPhi_reducePi (x y : Fin 4 → ℝ) :
    octaPhi (fun i => reducePi (x i)) (fun j => reducePi (y j)) = octaPhi x y ∧
      Reduced (fun i => reducePi (x i)) (fun j => reducePi (y j)) := by
  constructor
  · unfold octaPhi
    simp only [s3a_lobachevsky_reducePi, s3a_lobachevsky_reducePi_add]
  · exact ⟨fun i => s3a_reducePi_mem (x i), fun j => s3a_reducePi_mem (y j)⟩

/-- 「原八数之和为 $0$，故折后总角 $S$ 为 $\pi$ 的整数倍」。 -/
theorem totalAngle_reducePi {x y : Fin 4 → ℝ} (h : ∑ i, x i + ∑ j, y j = 0) :
    ∃ N : ℕ, totalAngle (fun i => reducePi (x i)) (fun j => reducePi (y j)) = N * π := by
  have hnn : 0 ≤ totalAngle (fun i => reducePi (x i)) (fun j => reducePi (y j)) :=
    add_nonneg (Finset.sum_nonneg fun i _ => (s3a_reducePi_mem (x i)).1)
      (Finset.sum_nonneg fun j _ => (s3a_reducePi_mem (y j)).1)
  obtain ⟨M, hM⟩ : ∃ M : ℤ,
      M = -(∑ i, toIcoDiv Real.pi_pos 0 (x i) + ∑ j, toIcoDiv Real.pi_pos 0 (y j)) := ⟨_, rfl⟩
  have hS : totalAngle (fun i => reducePi (x i)) (fun j => reducePi (y j)) = (M : ℝ) * π := by
    rw [hM]
    unfold totalAngle
    simp only [s3a_reducePi_eq]
    push_cast
    simp only [Fin.sum_univ_four] at h ⊢
    linear_combination h
  have hM0 : 0 ≤ M := by
    have h1 : (0 : ℝ) ≤ (M : ℝ) * π := hS ▸ hnn
    have h2 : (0 : ℝ) ≤ M := by nlinarith [Real.pi_pos]
    exact_mod_cast h2
  refine ⟨M.toNat, ?_⟩
  have hc : ((M.toNat : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hM0
  rw [hS, hc]

/-- 步长 $h=2\pi a/r$ 为正（$a\ge1$，$r\ge3$）。 -/
theorem s3a_stepH_pos {a r : ℕ} (ha : 1 ≤ a) (hr3 : 3 ≤ r) : 0 < stepH a r := by
  unfold stepH
  have ha' : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  exact div_pos (mul_pos (mul_pos two_pos Real.pi_pos) ha') hr'

/-- $r\ge3$ 时 $1\le\log r$。 -/
theorem s3a_log_ge_one {r : ℕ} (hr3 : 3 ≤ r) : 1 ≤ Real.log r := by
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr3
  have h3 : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)]
    exact Real.exp_one_lt_d9.trans (by norm_num)
  exact h3.le.trans (Real.log_le_log (by norm_num) hr')

/-- 指标平移一格的界，对一切步长 $h$ 统一：$|\Lambda(s)-\Lambda(t)|\le K h\log r$，$s=t+h$，
$K=2|C_s|+2\Lambda(\pi/6)$。$h\le1$ 时由 `abs_lobachevsky_shift_le`（$C_s$ 为其常数）；$h>1$ 时由 $|\Lambda|\le\Lambda(\pi/6)$。 -/
theorem s3a_shift {Cs : ℝ}
    (hS : ∀ t h : ℝ, 0 < h → h ≤ 1 →
      |lobachevsky (t + h) - lobachevsky t| ≤ Cs * h * (1 + |Real.log h|))
    {a r : ℕ} (ha : 1 ≤ a) (hr3 : 3 ≤ r) (t s : ℝ) (hst : s = t + stepH a r) :
    |lobachevsky s - lobachevsky t| ≤
      (2 * |Cs| + 2 * lobachevsky (π / 6)) * stepH a r * Real.log r := by
  have hpos : 0 < stepH a r := s3a_stepH_pos ha hr3
  have hL1 : 1 ≤ Real.log r := s3a_log_ge_one hr3
  have hL0 : 0 ≤ Real.log r := by linarith
  have hM0 : 0 ≤ lobachevsky (π / 6) := lobachevsky_pi_div_six_pos.le
  have hA0 : 0 ≤ 2 * |Cs| + 2 * lobachevsky (π / 6) := by positivity
  have hhL : 0 ≤ stepH a r * Real.log r := mul_nonneg hpos.le hL0
  subst hst
  rcases le_total (stepH a r) 1 with hle | hle
  · have h1 := hS t (stepH a r) hpos hle
    have hlog : |Real.log (stepH a r)| ≤ Real.log r := by
      have hneg : Real.log (stepH a r) ≤ 0 := Real.log_nonpos hpos.le hle
      have hinv : (stepH a r)⁻¹ ≤ (r : ℝ) := by
        have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
        have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
        have hpi := Real.pi_gt_three
        have hform : (stepH a r)⁻¹ = (r : ℝ) / (2 * π * a) := by
          unfold stepH
          rw [inv_div]
        rw [hform]
        apply div_le_self hr0.le
        nlinarith
      rw [abs_of_nonpos hneg, ← Real.log_inv]
      exact Real.log_le_log (inv_pos.mpr hpos) hinv
    have h3 : 1 + |Real.log (stepH a r)| ≤ 2 * Real.log r := by linarith
    have h4 : Cs * stepH a r * (1 + |Real.log (stepH a r)|) ≤
        |Cs| * stepH a r * (2 * Real.log r) := by
      have h5 : Cs * stepH a r ≤ |Cs| * stepH a r :=
        mul_le_mul_of_nonneg_right (le_abs_self Cs) hpos.le
      have h6 : Cs * stepH a r * (1 + |Real.log (stepH a r)|) ≤
          |Cs| * stepH a r * (1 + |Real.log (stepH a r)|) :=
        mul_le_mul_of_nonneg_right h5 (by positivity)
      exact h6.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    have h7 : |Cs| * stepH a r * (2 * Real.log r) ≤
        (2 * |Cs| + 2 * lobachevsky (π / 6)) * stepH a r * Real.log r := by
      nlinarith [mul_nonneg hM0 hhL]
    linarith
  · have hh1 : 1 ≤ stepH a r * Real.log r := by nlinarith
    have hs := abs_le.mp (abs_lobachevsky_le (t + stepH a r))
    have ht := abs_le.mp (abs_lobachevsky_le t)
    have hb : |lobachevsky (t + stepH a r) - lobachevsky t| ≤ 2 * lobachevsky (π / 6) :=
      abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
    have hK1 : (2 * |Cs| + 2 * lobachevsky (π / 6)) * 1 ≤
        (2 * |Cs| + 2 * lobachevsky (π / 6)) * (stepH a r * Real.log r) :=
      mul_le_mul_of_nonneg_left hh1 hA0
    nlinarith [abs_nonneg Cs]

/-- 式 (3.2) 的对数展开：$\log|t_k|=\log|2\sin h|+\tfrac12\sum_{i,j}\log F(Q_j-T_i)-\tfrac12\sum_i\log F(T_i+1)
+\log F(k+1)-\sum_i\log F(k-T_i)-\sum_j\log F(Q_j-k)$（由 `abs_racahTerm` 取对数）。 -/
theorem s3a_log_racahTerm {a r : ℕ} (ha : 1 ≤ a) (hr : Odd r) (hr3 : 3 ≤ r) (hcop : Nat.Coprime a r)
    {c : Fin 6 → ℕ} (hc : Admissible r c) {k : ℕ} (hk0 : kMin c ≤ k) (hk1 : k ≤ kMax r c) :
    Real.log |racahTerm (stepH a r) c k| =
      Real.log |2 * Real.sin (stepH a r)| +
        (1 / 2) * (∑ i, ∑ j, Real.log (fProd (stepH a r) (qHalf c j - tHalf c i))) -
        (1 / 2) * ∑ i, Real.log (fProd (stepH a r) (tHalf c i + 1)) +
        Real.log (fProd (stepH a r) (k + 1)) -
        ∑ i, Real.log (fProd (stepH a r) (k - tHalf c i)) -
        ∑ j, Real.log (fProd (stepH a r) (qHalf c j - k)) := by
  obtain ⟨-, -, hk1r, hTp, hQT, hkTi, hQk, -, -⟩ := s3a_bounds hr3 hc hk0 hk1
  have hu : 0 < |2 * Real.sin (stepH a r)| :=
    abs_pos.mpr (mul_ne_zero two_ne_zero (sin_h_ne_zero ha hr hr3 hcop))
  have hF : ∀ n : ℕ, n < r → fProd (stepH a r) n ≠ 0 :=
    fun n hn => (fProd_pos hr hr3 hcop hn).ne'
  have hXi : ∀ i : Fin 4, ∏ j, fProd (stepH a r) (qHalf c j - tHalf c i) ≠ 0 :=
    fun i => Finset.prod_ne_zero_iff.mpr fun j _ => hF _ (hQT i j)
  have hX : ∏ i, ∏ j, fProd (stepH a r) (qHalf c j - tHalf c i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hXi i
  have hY : ∏ i, fProd (stepH a r) (tHalf c i + 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hF _ (hTp i)
  have hP : ∏ i, fProd (stepH a r) (k - tHalf c i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hF _ (hkTi i)
  have hQ : ∏ j, fProd (stepH a r) (qHalf c j - k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => hF _ (hQk j)
  have hF1 : fProd (stepH a r) (k + 1) ≠ 0 := hF _ hk1r
  have hXpos : 0 < ∏ i, ∏ j, fProd (stepH a r) (qHalf c j - tHalf c i) :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => fProd_pos hr hr3 hcop (hQT i j)
  have hYpos : 0 < ∏ i, fProd (stepH a r) (tHalf c i + 1) :=
    Finset.prod_pos fun i _ => fProd_pos hr hr3 hcop (hTp i)
  have hsq : Real.sqrt ((∏ i, ∏ j, fProd (stepH a r) (qHalf c j - tHalf c i)) /
      ∏ i, fProd (stepH a r) (tHalf c i + 1)) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos hXpos hYpos)).ne'
  have hlX : Real.log (∏ i, ∏ j, fProd (stepH a r) (qHalf c j - tHalf c i)) =
      ∑ i, ∑ j, Real.log (fProd (stepH a r) (qHalf c j - tHalf c i)) := by
    rw [Real.log_prod (fun i _ => hXi i)]
    exact Finset.sum_congr rfl fun i _ => Real.log_prod (fun j _ => hF _ (hQT i j))
  have hlY : Real.log (∏ i, fProd (stepH a r) (tHalf c i + 1)) =
      ∑ i, Real.log (fProd (stepH a r) (tHalf c i + 1)) :=
    Real.log_prod (fun i _ => hF _ (hTp i))
  have hlP : Real.log (∏ i, fProd (stepH a r) (k - tHalf c i)) =
      ∑ i, Real.log (fProd (stepH a r) (k - tHalf c i)) :=
    Real.log_prod (fun i _ => hF _ (hkTi i))
  have hlQ : Real.log (∏ j, fProd (stepH a r) (qHalf c j - k)) =
      ∑ j, Real.log (fProd (stepH a r) (qHalf c j - k)) :=
    Real.log_prod (fun j _ => hF _ (hQk j))
  rw [abs_racahTerm ha hr hr3 hcop hc hk0 hk1,
    Real.log_mul (mul_ne_zero hu.ne' hsq) (div_ne_zero hF1 (mul_ne_zero hP hQ)),
    Real.log_mul hu.ne' hsq, Real.log_sqrt (div_pos hXpos hYpos).le,
    Real.log_div hX hY, Real.log_div hF1 (mul_ne_zero hP hQ), Real.log_mul hP hQ,
    hlX, hlY, hlP, hlQ]
  ring

/-- 式 (3.2)：「代入 $F(n)$ 的渐近式并利用 $\Lambda(-hk)=-\Lambda(hk)$，得到 $h\log|t_k|=\Phi+O_a(h\log r)$」。 -/
theorem log_racahTerm_estimate (a : ℕ) (ha : 1 ≤ a) :
    ∃ C : ℝ, ∀ r : ℕ, Odd r → 3 ≤ r → Nat.Coprime a r → ∀ c : Fin 6 → ℕ, Admissible r c →
      ∀ k : ℕ, kMin c ≤ k → k ≤ kMax r c →
        |stepH a r * Real.log |racahTerm (stepH a r) c k| -
            octaPhi (xAng (stepH a r) c k) (yAng (stepH a r) c k)| ≤ C * stepH a r * Real.log r := by
  obtain ⟨CR, hR⟩ := riemann_sum_estimate a ha
  obtain ⟨Cs, hS⟩ := abs_lobachevsky_shift_le
  refine ⟨1 + 3 * (2 * |Cs| + 2 * lobachevsky (π / 6)) + 16 * |CR|, ?_⟩
  intro r hr hr3 hcop c hc k hk0 hk1
  obtain ⟨hkT, hkQ, hk1r, hTp, hQT, hkTi, hQk, -, -⟩ := s3a_bounds hr3 hc hk0 hk1
  have hTQ : ∀ i j, tHalf c i ≤ qHalf c j := fun i j => (tHalf_le_qHalf hc i j).1
  have hpos : 0 < stepH a r := s3a_stepH_pos ha hr3
  have hL0 : 0 ≤ Real.log r := by linarith [s3a_log_ge_one hr3]
  -- 每个 F(n) 的渐近式（riemann_sum_estimate），v 为 Λ 的自变量
  have hKE : ∀ (n : ℕ) (v : ℝ), n < r → v = (n : ℝ) * stepH a r →
      -(|CR| * stepH a r * Real.log r) ≤ stepH a r * Real.log (fProd (stepH a r) n) + lobachevsky v ∧
        stepH a r * Real.log (fProd (stepH a r) n) + lobachevsky v ≤
          |CR| * stepH a r * Real.log r := by
    intro n v hn hv
    rw [hv]
    exact abs_le.mp ((hR r hr hr3 hcop n hn).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self CR) hpos.le) hL0))
  -- 取对数后的单格误差：$h\log|2\sin h|$ 的界（abs_log_sample_le，m=1）
  have hlu : abs (stepH a r * Real.log |2 * Real.sin (stepH a r)|) ≤ stepH a r * Real.log r := by
    have h1 := abs_log_sample_le (m := 1) hr hr3 hcop le_rfl (by omega : 1 < r)
    simp only [Nat.cast_one, one_mul] at h1
    rw [abs_mul (stepH a r), abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_left h1 hpos.le
  obtain ⟨hlu1, hlu2⟩ := abs_le.mp hlu
  -- 指标平移的界
  have sT0 := abs_le.mp (s3a_shift hS ha hr3 (((tHalf c 0 : ℕ) : ℝ) * stepH a r)
    ((((tHalf c 0 : ℕ) : ℝ) + 1) * stepH a r) (by ring))
  have sT1 := abs_le.mp (s3a_shift hS ha hr3 (((tHalf c 1 : ℕ) : ℝ) * stepH a r)
    ((((tHalf c 1 : ℕ) : ℝ) + 1) * stepH a r) (by ring))
  have sT2 := abs_le.mp (s3a_shift hS ha hr3 (((tHalf c 2 : ℕ) : ℝ) * stepH a r)
    ((((tHalf c 2 : ℕ) : ℝ) + 1) * stepH a r) (by ring))
  have sT3 := abs_le.mp (s3a_shift hS ha hr3 (((tHalf c 3 : ℕ) : ℝ) * stepH a r)
    ((((tHalf c 3 : ℕ) : ℝ) + 1) * stepH a r) (by ring))
  have sK := abs_le.mp (s3a_shift hS ha hr3 ((k : ℝ) * stepH a r)
    (((k : ℝ) + 1) * stepH a r) (by ring))
  -- Φ 中 y_4 = -hk 及交叉项 x_i + y_4 = -hT_i 的化简
  have hy3 : lobachevsky (yAng (stepH a r) c k 3) = -lobachevsky ((k : ℝ) * stepH a r) := by
    rw [(by simp [yAng]; ring : yAng (stepH a r) c k 3 = -((k : ℝ) * stepH a r)),
      lobachevsky_neg]
  have c30 : lobachevsky (xAng (stepH a r) c k 0 + yAng (stepH a r) c k 3) =
      -lobachevsky (((tHalf c 0 : ℕ) : ℝ) * stepH a r) := by
    rw [(by simp [xAng, yAng]; ring :
      xAng (stepH a r) c k 0 + yAng (stepH a r) c k 3 = -(((tHalf c 0 : ℕ) : ℝ) * stepH a r)),
      lobachevsky_neg]
  have c31 : lobachevsky (xAng (stepH a r) c k 1 + yAng (stepH a r) c k 3) =
      -lobachevsky (((tHalf c 1 : ℕ) : ℝ) * stepH a r) := by
    rw [(by simp [xAng, yAng]; ring :
      xAng (stepH a r) c k 1 + yAng (stepH a r) c k 3 = -(((tHalf c 1 : ℕ) : ℝ) * stepH a r)),
      lobachevsky_neg]
  have c32 : lobachevsky (xAng (stepH a r) c k 2 + yAng (stepH a r) c k 3) =
      -lobachevsky (((tHalf c 2 : ℕ) : ℝ) * stepH a r) := by
    rw [(by simp [xAng, yAng]; ring :
      xAng (stepH a r) c k 2 + yAng (stepH a r) c k 3 = -(((tHalf c 2 : ℕ) : ℝ) * stepH a r)),
      lobachevsky_neg]
  have c33 : lobachevsky (xAng (stepH a r) c k 3 + yAng (stepH a r) c k 3) =
      -lobachevsky (((tHalf c 3 : ℕ) : ℝ) * stepH a r) := by
    rw [(by simp [xAng, yAng]; ring :
      xAng (stepH a r) c k 3 + yAng (stepH a r) c k 3 = -(((tHalf c 3 : ℕ) : ℝ) * stepH a r)),
      lobachevsky_neg]
  -- 交叉项 F(Q_j - T_i) 的渐近式（12 条）
  obtain ⟨e00a, e00b⟩ := hKE (qHalf c 0 - tHalf c 0)
    (xAng (stepH a r) c k 0 + yAng (stepH a r) c k 0) (hQT 0 0)
    (by rw [Nat.cast_sub (hTQ 0 0)]; simp [xAng, yAng]; ring)
  obtain ⟨e01a, e01b⟩ := hKE (qHalf c 1 - tHalf c 0)
    (xAng (stepH a r) c k 0 + yAng (stepH a r) c k 1) (hQT 0 1)
    (by rw [Nat.cast_sub (hTQ 0 1)]; simp [xAng, yAng]; ring)
  obtain ⟨e02a, e02b⟩ := hKE (qHalf c 2 - tHalf c 0)
    (xAng (stepH a r) c k 0 + yAng (stepH a r) c k 2) (hQT 0 2)
    (by rw [Nat.cast_sub (hTQ 0 2)]; simp [xAng, yAng]; ring)
  obtain ⟨e10a, e10b⟩ := hKE (qHalf c 0 - tHalf c 1)
    (xAng (stepH a r) c k 1 + yAng (stepH a r) c k 0) (hQT 1 0)
    (by rw [Nat.cast_sub (hTQ 1 0)]; simp [xAng, yAng]; ring)
  obtain ⟨e11a, e11b⟩ := hKE (qHalf c 1 - tHalf c 1)
    (xAng (stepH a r) c k 1 + yAng (stepH a r) c k 1) (hQT 1 1)
    (by rw [Nat.cast_sub (hTQ 1 1)]; simp [xAng, yAng]; ring)
  obtain ⟨e12a, e12b⟩ := hKE (qHalf c 2 - tHalf c 1)
    (xAng (stepH a r) c k 1 + yAng (stepH a r) c k 2) (hQT 1 2)
    (by rw [Nat.cast_sub (hTQ 1 2)]; simp [xAng, yAng]; ring)
  obtain ⟨e20a, e20b⟩ := hKE (qHalf c 0 - tHalf c 2)
    (xAng (stepH a r) c k 2 + yAng (stepH a r) c k 0) (hQT 2 0)
    (by rw [Nat.cast_sub (hTQ 2 0)]; simp [xAng, yAng]; ring)
  obtain ⟨e21a, e21b⟩ := hKE (qHalf c 1 - tHalf c 2)
    (xAng (stepH a r) c k 2 + yAng (stepH a r) c k 1) (hQT 2 1)
    (by rw [Nat.cast_sub (hTQ 2 1)]; simp [xAng, yAng]; ring)
  obtain ⟨e22a, e22b⟩ := hKE (qHalf c 2 - tHalf c 2)
    (xAng (stepH a r) c k 2 + yAng (stepH a r) c k 2) (hQT 2 2)
    (by rw [Nat.cast_sub (hTQ 2 2)]; simp [xAng, yAng]; ring)
  obtain ⟨e30a, e30b⟩ := hKE (qHalf c 0 - tHalf c 3)
    (xAng (stepH a r) c k 3 + yAng (stepH a r) c k 0) (hQT 3 0)
    (by rw [Nat.cast_sub (hTQ 3 0)]; simp [xAng, yAng]; ring)
  obtain ⟨e31a, e31b⟩ := hKE (qHalf c 1 - tHalf c 3)
    (xAng (stepH a r) c k 3 + yAng (stepH a r) c k 1) (hQT 3 1)
    (by rw [Nat.cast_sub (hTQ 3 1)]; simp [xAng, yAng]; ring)
  obtain ⟨e32a, e32b⟩ := hKE (qHalf c 2 - tHalf c 3)
    (xAng (stepH a r) c k 3 + yAng (stepH a r) c k 2) (hQT 3 2)
    (by rw [Nat.cast_sub (hTQ 3 2)]; simp [xAng, yAng]; ring)
  -- F(T_i + 1) 的渐近式（4 条）
  obtain ⟨f0a, f0b⟩ := hKE (tHalf c 0 + 1) ((((tHalf c 0 : ℕ) : ℝ) + 1) * stepH a r) (hTp 0)
    (by push_cast; ring)
  obtain ⟨f1a, f1b⟩ := hKE (tHalf c 1 + 1) ((((tHalf c 1 : ℕ) : ℝ) + 1) * stepH a r) (hTp 1)
    (by push_cast; ring)
  obtain ⟨f2a, f2b⟩ := hKE (tHalf c 2 + 1) ((((tHalf c 2 : ℕ) : ℝ) + 1) * stepH a r) (hTp 2)
    (by push_cast; ring)
  obtain ⟨f3a, f3b⟩ := hKE (tHalf c 3 + 1) ((((tHalf c 3 : ℕ) : ℝ) + 1) * stepH a r) (hTp 3)
    (by push_cast; ring)
  -- F(k + 1)（1 条）
  obtain ⟨gka, gkb⟩ := hKE (k + 1) (((k : ℝ) + 1) * stepH a r) hk1r (by push_cast; ring)
  -- F(k - T_i)（4 条）
  obtain ⟨h0a, h0b⟩ := hKE (k - tHalf c 0) (xAng (stepH a r) c k 0) (hkTi 0)
    (by rw [Nat.cast_sub (hkT 0)]; simp [xAng]; ring)
  obtain ⟨h1a, h1b⟩ := hKE (k - tHalf c 1) (xAng (stepH a r) c k 1) (hkTi 1)
    (by rw [Nat.cast_sub (hkT 1)]; simp [xAng]; ring)
  obtain ⟨h2a, h2b⟩ := hKE (k - tHalf c 2) (xAng (stepH a r) c k 2) (hkTi 2)
    (by rw [Nat.cast_sub (hkT 2)]; simp [xAng]; ring)
  obtain ⟨h3a, h3b⟩ := hKE (k - tHalf c 3) (xAng (stepH a r) c k 3) (hkTi 3)
    (by rw [Nat.cast_sub (hkT 3)]; simp [xAng]; ring)
  -- F(Q_j - k)（3 条）
  obtain ⟨q0a, q0b⟩ := hKE (qHalf c 0 - k) (yAng (stepH a r) c k 0) (hQk 0)
    (by rw [Nat.cast_sub (hkQ 0)]; simp [yAng]; ring)
  obtain ⟨q1a, q1b⟩ := hKE (qHalf c 1 - k) (yAng (stepH a r) c k 1) (hQk 1)
    (by rw [Nat.cast_sub (hkQ 1)]; simp [yAng]; ring)
  obtain ⟨q2a, q2b⟩ := hKE (qHalf c 2 - k) (yAng (stepH a r) c k 2) (hQk 2)
    (by rw [Nat.cast_sub (hkQ 2)]; simp [yAng]; ring)
  rw [s3a_log_racahTerm ha hr hr3 hcop hc hk0 hk1]
  unfold octaPhi
  simp only [Fin.sum_univ_four, Fin.sum_univ_three]
  rw [abs_le]
  constructor <;> linarith

/-! ### 第 346 行前半：逐项取模的单项估计 -/

/-- 单项：$|t_k|\le r^Ce^{c_{\mathrm{abs}}/h}$（由式 (3.2) 与第 4' 节 `octaPhi_le_cAbs`）。 -/
theorem abs_racahTerm_le (a : ℕ) (ha : 1 ≤ a) :
    ∃ C : ℝ, ∀ r : ℕ, Odd r → 3 ≤ r → Nat.Coprime a r → ∀ c : Fin 6 → ℕ, Admissible r c →
      ∀ k : ℕ, kMin c ≤ k → k ≤ kMax r c →
        |racahTerm (stepH a r) c k| ≤ (r : ℝ) ^ C * Real.exp (cAbs / stepH a r) := by
  obtain ⟨C, hC⟩ := log_racahTerm_estimate a ha
  refine ⟨C, fun r hr hr3 hcop c hc k hk0 hk1 => ?_⟩
  have hpos : 0 < stepH a r := s3a_stepH_pos ha hr3
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hne : racahTerm (stepH a r) c k ≠ 0 := racahTerm_ne_zero ha hr hr3 hcop hc hk0 hk1
  have hΦ : octaPhi (xAng (stepH a r) c k) (yAng (stepH a r) c k) ≤ cAbs := by
    obtain ⟨hEq, hRed⟩ := octaPhi_reducePi (xAng (stepH a r) c k) (yAng (stepH a r) c k)
    obtain ⟨N, hN⟩ := totalAngle_reducePi (sum_angles_eq_zero hc (stepH a r) k)
    rw [← hEq]
    exact octaPhi_le_cAbs hRed hN
  have hle := (abs_le.mp (hC r hr hr3 hcop c hc k hk0 hk1)).2
  have hlog : Real.log |racahTerm (stepH a r) c k| ≤ cAbs / stepH a r + C * Real.log r := by
    refine le_of_mul_le_mul_left ?_ hpos
    have e : stepH a r * (cAbs / stepH a r + C * Real.log r) =
        cAbs + C * stepH a r * Real.log r := by
      have hh : stepH a r ≠ 0 := hpos.ne'
      rw [mul_add, mul_div_cancel₀ _ hh]
      ring
    rw [e]
    linarith
  calc |racahTerm (stepH a r) c k|
      ≤ Real.exp (cAbs / stepH a r + C * Real.log r) :=
        (Real.log_le_iff_le_exp (abs_pos.mpr hne)).mp hlog
    _ = Real.exp (cAbs / stepH a r) * (r : ℝ) ^ C := by
        rw [Real.exp_add, Real.rpow_def_of_pos hrpos, mul_comm C]
    _ = (r : ℝ) ^ C * Real.exp (cAbs / stepH a r) := mul_comm _ _

/-- 求和项数至多 $r$。 -/
theorem card_range_le {r : ℕ} {c : Fin 6 → ℕ} : (Finset.Icc (kMin c) (kMax r c)).card ≤ r := by
  sorry

/-- 求和项数至多 $r$，前提 $1\le r$。`card_range_le` 无此前提，在 $r=0$、$c\equiv0$ 时基数为 $1>0$。 -/
theorem s3a_card_le {r : ℕ} {c : Fin 6 → ℕ} (hr1 : 1 ≤ r) :
    (Finset.Icc (kMin c) (kMax r c)).card ≤ r := by
  rw [Nat.card_Icc]
  have hk : kMax r c ≤ r - 2 := min_le_left _ _
  omega

/-- 「将 (3.2) 的误差 $O_a(h\log r)$ 及至多 $r$ 项求和一并吸收进多项式前因子」：命题 3.1 的逐项取模版，
$|\{6j\}_q|\le C_ar^{b_a}e^{c_{\mathrm{abs}}/h}$。 -/
theorem sixjAbs_le (a : ℕ) (ha : 1 ≤ a) :
    ∃ Ca ba : ℝ, ∀ r : ℕ, Odd r → 3 ≤ r → Nat.Coprime a r → ∀ c : Fin 6 → ℕ, Admissible r c →
      sixjAbs a r c ≤ Ca * (r : ℝ) ^ ba * Real.exp (cAbs / stepH a r) := by
  obtain ⟨C, hC⟩ := abs_racahTerm_le a ha
  refine ⟨1, C + 1, fun r hr hr3 hcop c hc => ?_⟩
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hM0 : 0 ≤ (r : ℝ) ^ C * Real.exp (cAbs / stepH a r) := by positivity
  have hterm : ∀ k ∈ Finset.Icc (kMin c) (kMax r c),
      |racahTerm (stepH a r) c k| ≤ (r : ℝ) ^ C * Real.exp (cAbs / stepH a r) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact hC r hr hr3 hcop c hc k hk.1 hk.2
  have hcard : ((Finset.Icc (kMin c) (kMax r c)).card : ℝ) ≤ r := by
    exact_mod_cast s3a_card_le (c := c) (by omega : 1 ≤ r)
  unfold sixjAbs
  calc |∑ k ∈ Finset.Icc (kMin c) (kMax r c), racahTerm (stepH a r) c k|
      ≤ ∑ k ∈ Finset.Icc (kMin c) (kMax r c), |racahTerm (stepH a r) c k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Icc (kMin c) (kMax r c), (r : ℝ) ^ C * Real.exp (cAbs / stepH a r) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Icc (kMin c) (kMax r c)).card : ℝ) *
        ((r : ℝ) ^ C * Real.exp (cAbs / stepH a r)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (r : ℝ) * ((r : ℝ) ^ C * Real.exp (cAbs / stepH a r)) :=
        mul_le_mul_of_nonneg_right hcard hM0
    _ = 1 * (r : ℝ) ^ (C + 1) * Real.exp (cAbs / stepH a r) := by
        rw [Real.rpow_add hrpos, Real.rpow_one]
        ring

/-- 见证：可容许着色存在（全为 0），且求和范围非空（$k_-=k_+=0$）。 -/
theorem admissible_zero_witness : Admissible 3 (fun _ => 0) ∧ kMin (fun _ => 0) ≤ kMax 3 (fun _ => 0) := by
  have h0 : kMin (fun _ => 0) ≤ 0 :=
    Finset.sup_le fun i _ => by fin_cases i <;> simp [tHalf, faceSum]
  refine ⟨⟨fun _ => ⟨⟨0, rfl⟩, by norm_num⟩, by simp [Tri], by simp [Tri], by simp [Tri],
    by simp [Tri], ?_⟩, le_trans h0 (Nat.zero_le _)⟩
  intro i
  fin_cases i <;> simp [faceSum]

end LinearVolumeBound
