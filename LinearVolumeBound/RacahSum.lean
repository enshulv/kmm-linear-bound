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

/-- $r$ 为奇数、与 $a$ 互素、$1\le m<r$ 时 $r\nmid 2am$。 -/
private theorem s3b_not_dvd_two_mul {a r m : ℕ} (hr : Odd r) (hcop : Nat.Coprime a r) (hm1 : 1 ≤ m)
    (hm : m < r) : ¬ r ∣ 2 * a * m := by
  intro hdvd
  have h2a : Nat.Coprime r (2 * a) :=
    Nat.Coprime.mul_right (Nat.coprime_two_right.mpr hr) hcop.symm
  have hdm : r ∣ m := Nat.Coprime.dvd_of_dvd_mul_left h2a hdvd
  have hle : r ≤ m := Nat.le_of_dvd (by omega) hdm
  omega

/-- 若 $0\le w-k\pi\le\pi$，则 $|\sin w|=\sin(w-k\pi)$。 -/
private theorem s3b_abs_sin_shift (k : ℤ) (w : ℝ) (h0 : 0 ≤ w - k * π) (h1 : w - k * π ≤ π) :
    |Real.sin w| = Real.sin (w - k * π) := by
  have hs : Real.sin w = (-1) ^ k * Real.sin (w - k * π) := by
    have := Real.sin_add_int_mul_pi (w - k * π) k
    rw [sub_add_cancel] at this
    exact this
  have hone : |(-1 : ℝ) ^ k| = 1 := by simp
  rw [hs, abs_mul, hone, one_mul, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 h1)]

/-- 「非零采样值满足 $|\sin(mh)|\ge\sin(\pi/r)$」（第 185 行）：$1\le m<r$ 时。 -/
theorem abs_sin_ge {a r m : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) (hcop : Nat.Coprime a r) (hm1 : 1 ≤ m)
    (hm : m < r) : Real.sin (π / r) ≤ |Real.sin (m * stepH a r)| := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hr0' : (r : ℝ) ≠ 0 := hr0.ne'
  have hmh : (m : ℝ) * stepH a r = π * ((2 * a * m : ℝ) / r) := by
    unfold stepH; ring
  rw [hmh]
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (2 * a * m : ℝ) / r := ⟨_, rfl⟩
  rw [← hq]
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = round q := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = q - n := ⟨_, rfl⟩
  have hdabs : |d| ≤ 1 / 2 := by rw [hd, hn]; exact abs_sub_round q
  have hd1 : d ≤ 1 / 2 := (abs_le.mp hdabs).2
  have hd2 : -(1 / 2) ≤ d := (abs_le.mp hdabs).1
  -- d·r 是整数 2am − rn，且非零
  have hNR : ((2 * a * m - r * n : ℤ) : ℝ) = d * r := by
    rw [hd, hq]; push_cast; field_simp
  have hNne : (2 * a * m - r * n : ℤ) ≠ 0 := by
    intro h0
    apply s3b_not_dvd_two_mul hr hcop hm1 hm
    have h1 : ((r : ℕ) : ℤ) ∣ ((2 * a * m : ℕ) : ℤ) := ⟨n, by push_cast; linarith⟩
    exact Int.natCast_dvd_natCast.mp h1
  have hdr : 1 ≤ |d| * r := by
    have h1 : (1 : ℝ) ≤ |((2 * a * m - r * n : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hNne
    rw [hNR, abs_mul, abs_of_pos hr0] at h1
    exact h1
  have hlow : 1 / (r : ℝ) ≤ |d| := by
    rw [div_le_iff₀ hr0]; linarith
  have hsin : Real.sin (π * q) = (-1) ^ n * Real.sin (π * d) := by
    have h1 : π * q = π * d + (n : ℝ) * π := by rw [hd]; ring
    rw [h1, Real.sin_add_int_mul_pi]
  have habs : |Real.sin (π * q)| = Real.sin (π * |d|) := by
    have hone : |(-1 : ℝ) ^ n| = 1 := by simp
    rw [hsin, abs_mul, hone, one_mul]
    rcases le_total 0 d with hd0 | hd0
    · rw [abs_of_nonneg hd0]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (by nlinarith [pi_pos]) (by nlinarith [pi_pos]))
    · rw [abs_of_nonpos hd0]
      have hneg : Real.sin (π * d) = -Real.sin (π * -d) := by
        rw [← Real.sin_neg]; congr 1; ring
      rw [hneg, abs_neg]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (by nlinarith [pi_pos]) (by nlinarith [pi_pos]))
  have hJ : Real.sin (π / r) ≤ Real.sin (π * |d|) := by
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · have : 0 < π / (r : ℝ) := div_pos pi_pos hr0
      linarith [pi_pos]
    · nlinarith [pi_pos, abs_nonneg d]
    · have e : π / (r : ℝ) = π * (1 / r) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left hlow pi_pos.le
  rw [habs]
  exact hJ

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
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hr3' : (3 : ℝ) ≤ r := by exact_mod_cast hr3
  have hlow := abs_sin_ge hr hr3 hcop hm1 hm
  have hpr : π / (r : ℝ) ≤ π / 2 := by
    have h12 : (1 : ℝ) / r ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
    calc π / (r : ℝ) = π * (1 / r) := by ring
      _ ≤ π * (1 / 2) := mul_le_mul_of_nonneg_left h12 pi_pos.le
      _ = π / 2 := by ring
  -- 由 Jordan 不等式 sin(π/r) ≥ 2/r
  have hjord : 2 / π * (π / (r : ℝ)) ≤ Real.sin (π / r) :=
    Real.mul_le_sin (by positivity) hpr
  have hsin2 : 2 / (r : ℝ) ≤ Real.sin (π / r) := by
    have e : 2 / π * (π / (r : ℝ)) = 2 / r := by field_simp
    linarith [hjord, e]
  have e4 : 4 / (r : ℝ) = 2 * (2 / r) := by ring
  have hxlow : 4 / (r : ℝ) ≤ |2 * Real.sin (m * stepH a r)| := by
    rw [abs_mul, abs_two]; linarith
  have hxup : |2 * Real.sin (m * stepH a r)| ≤ 2 := by
    rw [abs_mul, abs_two]; linarith [Real.abs_sin_le_one (m * stepH a r)]
  have hxpos : 0 < |2 * Real.sin (m * stepH a r)| :=
    lt_of_lt_of_le (div_pos (by norm_num) hr0) hxlow
  have hup : Real.log |2 * Real.sin (m * stepH a r)| ≤ Real.log r := by
    have h2r : Real.log 2 ≤ Real.log r := Real.log_le_log two_pos (by linarith)
    exact le_trans (Real.log_le_log hxpos hxup) h2r
  have hdown : Real.log (4 / (r : ℝ)) ≤ Real.log |2 * Real.sin (m * stepH a r)| :=
    Real.log_le_log (div_pos (by norm_num) hr0) hxlow
  rw [Real.log_div (by norm_num) hr0.ne'] at hdown
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]
  constructor <;> linarith

/-- $|t|\le\pi$ 时 $|\sin t|=\sin|t|$。 -/
private theorem s3b_abs_sin_eq_sin_abs {t : ℝ} (ht : |t| ≤ π) : |Real.sin t| = Real.sin |t| := by
  rcases le_total 0 t with h0 | h0
  · have h2 : t ≤ π := by have := le_abs_self t; linarith
    rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 h2)]
  · have h2 : -t ≤ π := by have := neg_le_abs t; linarith
    have h1 : 0 ≤ Real.sin (-t) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) h2
    rw [Real.sin_neg] at h1
    rw [abs_of_nonpos h0, Real.sin_neg]
    exact abs_of_nonpos (by linarith)

/-- $|\sin w|=|\sin(w-k\pi)|$，$k\in\mathbb Z$。 -/
private theorem s3b_abs_sin_sub_int (k : ℤ) (w : ℝ) :
    |Real.sin w| = |Real.sin (w - k * π)| := by
  have := Real.sin_add_int_mul_pi (w - k * π) k
  rw [sub_add_cancel] at this
  rw [this, abs_mul]
  simp

/-- 对 $|t|\le\pi/2$：$|\log|2\sin t||\le|\log t|+1$。 -/
private theorem s3b_log_two_sin_le_small {t : ℝ} (ht : |t| ≤ π / 2) :
    abs (Real.log |2 * Real.sin t|) ≤ |Real.log t| + 1 := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  have hpi := pi_pos
  have hpi4 := Real.pi_le_four
  have hx0 : 0 < |t| := abs_pos.mpr ht0
  have hsabs : |Real.sin t| = Real.sin |t| := s3b_abs_sin_eq_sin_abs (by linarith)
  have hjord : 2 / π * |t| ≤ Real.sin |t| := Real.mul_le_sin hx0.le ht
  have hsle : Real.sin |t| ≤ |t| := (Real.sin_lt hx0).le
  have hsx : 0 < Real.sin |t| := by
    have : 0 < 2 / π * |t| := by positivity
    linarith
  have h2s : |2 * Real.sin t| = 2 * Real.sin |t| := by rw [abs_mul, abs_two, hsabs]
  have h2π : (1 : ℝ) / 2 ≤ 2 / π := by rw [le_div_iff₀ hpi]; linarith
  have hhalf : 1 / 2 * |t| ≤ 2 / π * |t| := mul_le_mul_of_nonneg_right h2π hx0.le
  have hlow : Real.log |t| ≤ Real.log (2 * Real.sin |t|) :=
    Real.log_le_log hx0 (by linarith)
  have hupp : Real.log (2 * Real.sin |t|) ≤ Real.log |t| + 1 := by
    have h1 : Real.log (2 * Real.sin |t|) ≤ Real.log (2 * |t|) :=
      Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log (2 * |t|) = Real.log 2 + Real.log |t| :=
      Real.log_mul two_ne_zero hx0.ne'
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos two_pos; linarith
    linarith
  rw [h2s, ← Real.log_abs t, abs_le]
  constructor
  · have := neg_abs_le (Real.log |t|); linarith
  · have := le_abs_self (Real.log |t|); linarith

/-- 对 $\pi/2\le|t|$ 且 $4|t|\le3\pi$：$|\log|2\sin t||\le1$。 -/
private theorem s3b_log_two_sin_le_one_outer {t : ℝ} (h1 : π / 2 ≤ |t|) (h2 : 4 * |t| ≤ 3 * π) :
    abs (Real.log |2 * Real.sin t|) ≤ 1 := by
  have hpi := pi_pos
  have ht : |t| ≤ π := by linarith
  have hsabs : |Real.sin t| = Real.sin |t| := s3b_abs_sin_eq_sin_abs ht
  have hsp : Real.sin |t| = Real.sin (π - |t|) := (Real.sin_pi_sub _).symm
  have hjord : 2 / π * (π - |t|) ≤ Real.sin (π - |t|) :=
    Real.mul_le_sin (by linarith) (by linarith)
  have hhalf : (1 : ℝ) / 2 ≤ 2 / π * (π - |t|) := by
    rw [show 2 / π * (π - |t|) = 2 * (π - |t|) / π by ring, le_div_iff₀ hpi]
    linarith
  have hs1 : 1 ≤ 2 * |Real.sin t| := by
    rw [hsabs, hsp]; linarith
  have h2s : |2 * Real.sin t| = 2 * |Real.sin t| := by rw [abs_mul, abs_two]
  rw [h2s, abs_of_nonneg (Real.log_nonneg hs1)]
  have hle : Real.log (2 * |Real.sin t|) ≤ Real.log 2 :=
    Real.log_le_log (by linarith) (by linarith [Real.abs_sin_le_one t])
  have h3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos two_pos; linarith
  linarith

/-- 对 $|t|\le 9/4$：$|\log|2\sin t||\le|\log t|+1$。 -/
private theorem s3b_log_two_sin_le {t : ℝ} (ht : |t| ≤ 9 / 4) :
    abs (Real.log |2 * Real.sin t|) ≤ |Real.log t| + 1 := by
  have hpi3 := Real.pi_gt_three
  rcases le_total |t| (π / 2) with h | h
  · exact s3b_log_two_sin_le_small h
  · have := s3b_log_two_sin_le_one_outer h (by linarith)
    linarith [abs_nonneg (Real.log t)]

/-- $|\log s|$ 在任何有界区间上可积。 -/
private theorem s3b_intervalIntegrable_abs_log (a b : ℝ) :
    IntervalIntegrable (fun s => |Real.log s|) MeasureTheory.volume a b :=
  intervalIntegral.intervalIntegrable_log'.abs

/-- $0<s\le1$ 时 $|\log s|=-\log s$。 -/
private theorem s3b_abs_log_of_le_one {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    |Real.log s| = -Real.log s :=
  abs_of_nonpos (Real.log_nonpos h0 h1)

/-- $\int_0^h|\log s|\,ds=h(1+|\log h|)$，$0<h\le1$。 -/
private theorem s3b_int_zero {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) :
    ∫ s in (0 : ℝ)..h, |Real.log s| = h * (1 + |Real.log h|) := by
  have hlogh : |Real.log h| = -Real.log h := s3b_abs_log_of_le_one hh0.le hh1
  rw [intervalIntegral.integral_congr (g := fun s => -Real.log s), intervalIntegral.integral_neg,
    integral_log, hlogh]
  · ring
  · intro s hs
    rw [Set.uIcc_of_le hh0.le] at hs
    rcases hs.1.eq_or_lt with h0 | h0
    · subst h0; simp
    · exact s3b_abs_log_of_le_one h0.le (hs.2.trans hh1)

/-- 单调性：$0\le c\le d\le h$ 时 $\int_c^d|\log s|\le\int_0^h|\log s|$。 -/
private theorem s3b_int_abs_log_mono {c d h : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) (hdh : d ≤ h) :
    ∫ s in c..d, |Real.log s| ≤ ∫ s in (0 : ℝ)..h, |Real.log s| := by
  apply intervalIntegral.integral_mono_interval hc hcd hdh
  · exact Filter.Eventually.of_forall (fun s => abs_nonneg (Real.log s))
  · exact s3b_intervalIntegrable_abs_log 0 h

/-- $h\le s\le3$ 时 $|\log s|\le|\log h|+2$。 -/
private theorem s3b_abs_log_le_of_ge {s h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) (hs : h ≤ s)
    (hs3 : s ≤ 3) : |Real.log s| ≤ |Real.log h| + 2 := by
  have hs0 : 0 < s := lt_of_lt_of_le hh0 hs
  have hlogh : Real.log h ≤ 0 := Real.log_nonpos hh0.le hh1
  have hlogs : Real.log h ≤ Real.log s := Real.log_le_log hh0 hs
  rw [abs_of_nonpos hlogh]
  rcases le_total s 1 with h1 | h1
  · rw [s3b_abs_log_of_le_one hs0.le h1]; linarith
  · have hlog3 : Real.log s ≤ 2 := by
      have := Real.log_le_sub_one_of_pos hs0; linarith
    rw [abs_of_nonneg (Real.log_nonneg h1)]; linarith

/-- 非负位置：$0\le a$、$a+h\le3$ 时 $\int_a^{a+h}|\log s|\le4h(1+|\log h|)$。 -/
private theorem s3b_int_abs_log_pos {a h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) (ha : 0 ≤ a)
    (hb : a + h ≤ 3) : ∫ s in a..a + h, |Real.log s| ≤ 4 * h * (1 + |Real.log h|) := by
  have hL : 0 ≤ |Real.log h| := abs_nonneg _
  have hhL : 0 ≤ h * |Real.log h| := mul_nonneg hh0.le hL
  rcases lt_or_ge a h with hah | hha
  · have hint1 := s3b_intervalIntegrable_abs_log a h
    have hint2 := s3b_intervalIntegrable_abs_log h (a + h)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hA : ∫ s in a..h, |Real.log s| ≤ h * (1 + |Real.log h|) := by
      rw [← s3b_int_zero hh0 hh1]; exact s3b_int_abs_log_mono ha hah.le le_rfl
    have hB : ∫ s in h..a + h, |Real.log s| ≤ ∫ s in h..a + h, (|Real.log h| + 2) :=
      intervalIntegral.integral_mono_on (by linarith) hint2 intervalIntegrable_const
        (fun x hx => s3b_abs_log_le_of_ge hh0 hh1 hx.1 (hx.2.trans hb))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hB
    have e : a + h - h = a := by ring
    rw [e] at hB
    have hal : a * (|Real.log h| + 2) ≤ h * (|Real.log h| + 2) :=
      mul_le_mul_of_nonneg_right hah.le (by linarith)
    nlinarith
  · have hC : ∫ s in a..a + h, |Real.log s| ≤ ∫ s in a..a + h, (|Real.log h| + 2) :=
      intervalIntegral.integral_mono_on (by linarith) (s3b_intervalIntegrable_abs_log a (a + h))
        intervalIntegrable_const
        (fun x hx => s3b_abs_log_le_of_ge hh0 hh1 (hha.trans hx.1) (hx.2.trans hb))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hC
    have e : a + h - a = h := by ring
    rw [e] at hC
    nlinarith

/-- 一般位置：$-3\le a$、$a+h\le3$ 时 $\int_a^{a+h}|\log s|\le4h(1+|\log h|)$。 -/
private theorem s3b_int_abs_log_le {a h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) (ha : -3 ≤ a)
    (hb : a + h ≤ 3) : ∫ s in a..a + h, |Real.log s| ≤ 4 * h * (1 + |Real.log h|) := by
  have hL : 0 ≤ |Real.log h| := abs_nonneg _
  have hhL : 0 ≤ h * |Real.log h| := mul_nonneg hh0.le hL
  rcases le_total 0 a with ha0 | ha0
  · exact s3b_int_abs_log_pos hh0 hh1 ha0 hb
  · rcases le_total 0 (a + h) with hb0 | hb0
    · have hint1 := s3b_intervalIntegrable_abs_log a 0
      have hint2 := s3b_intervalIntegrable_abs_log 0 (a + h)
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have hneg : ∫ s in a..0, |Real.log s| = ∫ s in (0 : ℝ)..(-a), |Real.log s| := by
        have := intervalIntegral.integral_comp_neg (a := 0) (b := -a)
          (f := fun x => |Real.log x|)
        simp only [Real.log_neg_eq_log, neg_neg, neg_zero] at this
        exact this.symm
      rw [hneg]
      have h1 := s3b_int_abs_log_mono (c := 0) (d := -a) (h := h) le_rfl (by linarith) (by linarith)
      have h2 := s3b_int_abs_log_mono (c := 0) (d := a + h) (h := h) le_rfl (by linarith) (by linarith)
      rw [s3b_int_zero hh0 hh1] at h1 h2
      nlinarith
    · have e : ∫ s in a..a + h, |Real.log s| = ∫ s in -(a + h)..-a, |Real.log s| := by
        have := intervalIntegral.integral_comp_neg (a := a) (b := a + h)
          (f := fun x => |Real.log x|)
        simpa only [Real.log_neg_eq_log] using this
      have e2 : -(a + h) + h = -a := by ring
      have hp := s3b_int_abs_log_pos hh0 hh1 (a := -(a + h)) (by linarith) (by linarith)
      rw [e2] at hp
      rw [e]; exact hp

/-- 「其上对数奇点的积分绝对值为 $O(h(1+|\log h|))$」：长为 $h\le1$ 的任一区间上
$\left|\int_u^{u+h}\log|2\sin w|\,dw\right|\le Ch(1+|\log h|)$，$C$ 是绝对常数。 -/
theorem abs_integral_log_cell_le :
    ∃ C : ℝ, ∀ u h : ℝ, 0 < h → h ≤ 1 →
      abs (∫ w in u..u + h, Real.log |2 * Real.sin w|) ≤ C * h * (1 + |Real.log h|) := by
  refine ⟨5, fun u h hh0 hh1 => ?_⟩
  have hpi := pi_pos
  have hpi0 : π ≠ 0 := hpi.ne'
  have hpi3 := Real.pi_gt_three
  have hpi315 := Real.pi_lt_d2
  have hle : u ≤ u + h := by linarith
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = round ((u + h / 2) / π) := ⟨_, rfl⟩
  have hcen : |u + h / 2 - k * π| ≤ π / 2 := by
    have h1 := abs_sub_round ((u + h / 2) / π)
    rw [← hk] at h1
    have e : u + h / 2 - k * π = π * ((u + h / 2) / π - k) := by field_simp
    rw [e, abs_mul, abs_of_pos hpi]
    have := mul_le_mul_of_nonneg_left h1 hpi.le
    linarith
  have hrange : ∀ w ∈ Set.Icc u (u + h), |w - k * π| ≤ 9 / 4 := by
    intro w hw
    obtain ⟨hw1, hw2⟩ := hw
    have hc := abs_le.mp hcen
    rw [abs_le]
    constructor <;> linarith [hc.1, hc.2]
  have hpt : ∀ w ∈ Set.Icc u (u + h),
      abs (Real.log |2 * Real.sin w|) ≤ |Real.log (w - k * π)| + 1 := by
    intro w hw
    have hw' := hrange w hw
    have e : |2 * Real.sin w| = |2 * Real.sin (w - k * π)| := by
      rw [abs_mul, abs_mul, abs_two, s3b_abs_sin_sub_int k w]
    rw [e]
    rcases le_total |w - k * π| (π / 2) with h1 | h1
    · exact s3b_log_two_sin_le_small h1
    · have := s3b_log_two_sin_le_one_outer h1 (by linarith)
      linarith [abs_nonneg (Real.log (w - k * π))]
  have hint_f : IntervalIntegrable (fun w => Real.log |2 * Real.sin w|) MeasureTheory.volume
      u (u + h) := intervalIntegrable_log_abs_two_sin u (u + h)
  have hGabs : IntervalIntegrable (fun w => |Real.log (w - k * π)|) MeasureTheory.volume
      u (u + h) := by
    have h0 := (s3b_intervalIntegrable_abs_log (u - k * π) (u + h - k * π)).comp_sub_right (k * π)
    simp only [sub_add_cancel] at h0
    exact h0
  have hint_G : IntervalIntegrable (fun w => |Real.log (w - k * π)| + 1) MeasureTheory.volume
      u (u + h) := hGabs.add intervalIntegrable_const
  have hsub : ∫ w in u..u + h, |Real.log (w - k * π)|
      = ∫ s in (u - k * π)..(u - k * π + h), |Real.log s| := by
    rw [intervalIntegral.integral_comp_sub_right (fun s => |Real.log s|) (k * π),
      show u + h - k * π = u - k * π + h by ring]
  have hu := abs_le.mp (hrange u ⟨le_refl u, hle⟩)
  have hv := abs_le.mp (hrange (u + h) ⟨hle, le_refl _⟩)
  calc abs (∫ w in u..u + h, Real.log |2 * Real.sin w|)
      ≤ ∫ w in u..u + h, abs (Real.log |2 * Real.sin w|) :=
        intervalIntegral.abs_integral_le_integral_abs hle
    _ ≤ ∫ w in u..u + h, (|Real.log (w - k * π)| + 1) :=
        intervalIntegral.integral_mono_on hle hint_f.abs hint_G (fun w hw => hpt w hw)
    _ = (∫ w in u..u + h, |Real.log (w - k * π)|) + h := by
        rw [intervalIntegral.integral_add hGabs intervalIntegrable_const]
        simp
    _ = (∫ s in (u - k * π)..(u - k * π + h), |Real.log s|) + h := by rw [hsub]
    _ ≤ 4 * h * (1 + |Real.log h|) + h := by
        have := s3b_int_abs_log_le hh0 hh1 (a := u - k * π) (by linarith [hu.1]) (by linarith [hv.2])
        linarith
    _ ≤ 5 * h * (1 + |Real.log h|) := by nlinarith [abs_nonneg (Real.log h)]

/-- 「各段求积误差不超过步长与总变差之积」的单格形式：$\varphi$ 在 $[u,u+h]$ 上单调增时，右端点值乘 $h$ 与积分之差
不超过 $h|\varphi(u+h)-\varphi(u)|$。 -/
theorem abs_right_sub_integral_le_of_monotoneOn {φ : ℝ → ℝ} {u h : ℝ} (hh : 0 ≤ h)
    (hφ : MonotoneOn φ (Set.Icc u (u + h))) :
    |h * φ (u + h) - ∫ w in u..u + h, φ w| ≤ h * |φ (u + h) - φ u| := by
  have hle : u ≤ u + h := by linarith
  have hu : u ∈ Set.Icc u (u + h) := ⟨le_refl u, hle⟩
  have hv : u + h ∈ Set.Icc u (u + h) := ⟨hle, le_refl _⟩
  have hφ' : MonotoneOn φ (Set.uIcc u (u + h)) := by rw [Set.uIcc_of_le hle]; exact hφ
  have hint : IntervalIntegrable φ MeasureTheory.volume u (u + h) := hφ'.intervalIntegrable
  have hlo : h * φ u ≤ ∫ w in u..u + h, φ w := by
    have := intervalIntegral.integral_mono_on hle intervalIntegrable_const hint
      (fun x hx => hφ hu hx hx.1)
    simpa [intervalIntegral.integral_const] using this
  have hup : ∫ w in u..u + h, φ w ≤ h * φ (u + h) := by
    have := intervalIntegral.integral_mono_on hle hint intervalIntegrable_const
      (fun x hx => hφ hx hv hx.2)
    simpa [intervalIntegral.integral_const] using this
  have hmono : φ u ≤ φ (u + h) := hφ hu hv hle
  have hmul : h * φ u ≤ h * φ (u + h) := mul_le_mul_of_nonneg_left hmono hh
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ φ (u + h) - φ u), mul_sub, abs_le]
  constructor <;> linarith

/-- 同上，单调减的情形。 -/
theorem abs_right_sub_integral_le_of_antitoneOn {φ : ℝ → ℝ} {u h : ℝ} (hh : 0 ≤ h)
    (hφ : AntitoneOn φ (Set.Icc u (u + h))) :
    |h * φ (u + h) - ∫ w in u..u + h, φ w| ≤ h * |φ (u + h) - φ u| := by
  have hle : u ≤ u + h := by linarith
  have hu : u ∈ Set.Icc u (u + h) := ⟨le_refl u, hle⟩
  have hv : u + h ∈ Set.Icc u (u + h) := ⟨hle, le_refl _⟩
  have hφ' : AntitoneOn φ (Set.uIcc u (u + h)) := by rw [Set.uIcc_of_le hle]; exact hφ
  have hint : IntervalIntegrable φ MeasureTheory.volume u (u + h) := hφ'.intervalIntegrable
  have hlo : h * φ (u + h) ≤ ∫ w in u..u + h, φ w := by
    have := intervalIntegral.integral_mono_on hle intervalIntegrable_const hint
      (fun x hx => hφ hx hv hx.2)
    simpa [intervalIntegral.integral_const] using this
  have hup : ∫ w in u..u + h, φ w ≤ h * φ u := by
    have := intervalIntegral.integral_mono_on hle hint intervalIntegrable_const
      (fun x hx => hφ hu hx hx.1)
    simpa [intervalIntegral.integral_const] using this
  have hmono : φ (u + h) ≤ φ u := hφ hu hv hle
  have hmul : h * φ (u + h) ≤ h * φ u := mul_le_mul_of_nonneg_left hmono hh
  rw [abs_of_nonpos (by linarith : φ (u + h) - φ u ≤ 0), mul_neg, ← neg_sub, mul_sub, abs_le]
  constructor <;> linarith

/-- 「可拆为有限个单调段」：$\varphi(w)=\log|2\sin w|$ 在 $(k\pi,k\pi+\pi/2]$ 上增。 -/
theorem log_abs_two_sin_monotoneOn (k : ℤ) :
    MonotoneOn (fun w => Real.log |2 * Real.sin w|) (Set.Ioc (k * π) (k * π + π / 2)) := by
  intro x hx y hy hxy
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  have hpi := pi_pos
  have hsx : |2 * Real.sin x| = 2 * Real.sin (x - k * π) := by
    rw [abs_mul, abs_two, s3b_abs_sin_shift k x (by linarith) (by linarith)]
  have hsy : |2 * Real.sin y| = 2 * Real.sin (y - k * π) := by
    rw [abs_mul, abs_two, s3b_abs_sin_shift k y (by linarith) (by linarith)]
  show Real.log |2 * Real.sin x| ≤ Real.log |2 * Real.sin y|
  rw [hsx, hsy]
  apply Real.log_le_log
  · have := Real.sin_pos_of_pos_of_lt_pi (x := x - k * π) (by linarith) (by linarith)
    linarith
  · have hle : Real.sin (x - k * π) ≤ Real.sin (y - k * π) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    linarith

/-- $\varphi$ 在 $[k\pi+\pi/2,(k+1)\pi)$ 上减。 -/
theorem log_abs_two_sin_antitoneOn (k : ℤ) :
    AntitoneOn (fun w => Real.log |2 * Real.sin w|) (Set.Ico (k * π + π / 2) ((k + 1) * π)) := by
  intro x hx y hy hxy
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  have hpi := pi_pos
  have e1 : ((k : ℝ) + 1) * π = k * π + π := by ring
  rw [e1] at hx2 hy2
  have hsx : |2 * Real.sin x| = 2 * Real.sin (π - (x - k * π)) := by
    rw [abs_mul, abs_two, s3b_abs_sin_shift k x (by linarith) (by linarith), Real.sin_pi_sub]
  have hsy : |2 * Real.sin y| = 2 * Real.sin (π - (y - k * π)) := by
    rw [abs_mul, abs_two, s3b_abs_sin_shift k y (by linarith) (by linarith), Real.sin_pi_sub]
  show Real.log |2 * Real.sin y| ≤ Real.log |2 * Real.sin x|
  rw [hsx, hsy]
  apply Real.log_le_log
  · apply mul_pos two_pos
    apply Real.sin_pos_of_pos_of_lt_pi <;> linarith
  · have hle : Real.sin (π - (y - k * π)) ≤ Real.sin (π - (x - k * π)) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    linarith

/-- 「指标平移 $1$ 个单位产生的误差」：$|\Lambda(t+h)-\Lambda(t)|\le Ch(1+|\log h|)$（由 `abs_integral_log_cell_le`）。 -/
theorem abs_lobachevsky_shift_le :
    ∃ C : ℝ, ∀ t h : ℝ, 0 < h → h ≤ 1 →
      |lobachevsky (t + h) - lobachevsky t| ≤ C * h * (1 + |Real.log h|) := by
  obtain ⟨C, hC⟩ := abs_integral_log_cell_le
  refine ⟨C, fun t h hh0 hh1 => ?_⟩
  rw [lobachevsky_sub t (t + h), abs_neg]
  exact hC t h hh0 hh1

/-- $1\le m<r$ 时 $|2\sin(mh)|>0$。 -/
private theorem s3b_two_sin_pos {a r m : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) (hcop : Nat.Coprime a r)
    (hm1 : 1 ≤ m) (hm : m < r) : 0 < |2 * Real.sin (m * stepH a r)| := by
  have h1 := abs_sin_ge hr hr3 hcop hm1 hm
  have hr1 : (1 : ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  have hp : 0 < Real.sin (π / r) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos pi_pos (by linarith)) (div_lt_self pi_pos hr1)
  rw [abs_mul, abs_two]
  linarith

/-- 和式恒等式：$h\log F(n)+\Lambda(nh)=\sum_{k<n}\bigl(h\varphi((k+1)h)-\int_{kh}^{(k+1)h}\varphi\bigr)$（$n<r$）。 -/
private theorem s3b_identity (a r : ℕ) (hr : Odd r) (hr3 : 3 ≤ r) (hcop : Nat.Coprime a r) (n : ℕ)
    (hn : n < r) :
    stepH a r * Real.log (fProd (stepH a r) n) + lobachevsky (n * stepH a r) =
      ∑ k ∈ Finset.range n, (stepH a r * Real.log |2 * Real.sin (((k : ℝ) + 1) * stepH a r)|
        - ∫ w in ((k : ℝ) * stepH a r)..(((k : ℝ) + 1) * stepH a r), Real.log |2 * Real.sin w|) := by
  induction n with
  | zero => simp [fProd, lobachevsky_zero]
  | succ m ih =>
    have hm : m < r := by omega
    have ih' := ih hm
    have hpos : ∀ j ∈ Finset.Icc 1 m, 0 < |2 * Real.sin ((j : ℝ) * stepH a r)| := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      exact s3b_two_sin_pos hr hr3 hcop hj.1 (by omega)
    have hF : fProd (stepH a r) m ≠ 0 := by
      unfold fProd
      exact (Finset.prod_pos (fun j hj => hpos j hj)).ne'
    have hlast : 0 < |2 * Real.sin (((m + 1 : ℕ) : ℝ) * stepH a r)| :=
      s3b_two_sin_pos hr hr3 hcop (by omega) (by omega)
    have hFs : fProd (stepH a r) (m + 1) =
        fProd (stepH a r) m * |2 * Real.sin (((m + 1 : ℕ) : ℝ) * stepH a r)| := by
      unfold fProd
      rw [Finset.prod_Icc_succ_top (by omega)]
    have hlog : Real.log (fProd (stepH a r) (m + 1)) =
        Real.log (fProd (stepH a r) m) + Real.log |2 * Real.sin (((m + 1 : ℕ) : ℝ) * stepH a r)| := by
      rw [hFs, Real.log_mul hF hlast.ne']
    have hcast : ((m + 1 : ℕ) : ℝ) * stepH a r = ((m : ℝ) + 1) * stepH a r := by push_cast; ring
    have hL := lobachevsky_sub ((m : ℝ) * stepH a r) (((m : ℝ) + 1) * stepH a r)
    rw [Finset.sum_range_succ, ← ih', hlog, hcast]
    simp only [mul_add, mul_sub]
    linarith

/-- Abel 分部求和恒等式。 -/
private theorem s3b_abel (c v : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), c k * (v (k + 1) - v k)
      = c n * v (n + 1) - c 0 * v 0 - ∑ k ∈ Finset.range n, (c (k + 1) - c k) * v (k + 1) := by
  induction n with
  | zero => simp only [zero_add, Finset.range_zero, Finset.sum_empty, sub_zero, Finset.sum_range_one]; ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-- Abel 界：$|\sum_{k<n}c_k(v_{k+1}-v_k)|\le M\bigl(2+\sum_{k<n}|c_{k+1}-c_k|\bigr)$，前提 $|c_k|\le1$，$|v_k|\le M$（$k\le n$）。 -/
private theorem s3b_abel_bound (c v : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (n : ℕ)
    (hc : ∀ k, |c k| ≤ 1) (hv : ∀ k ≤ n, |v k| ≤ M) :
    |∑ k ∈ Finset.range n, c k * (v (k + 1) - v k)| ≤
      M * (2 + ∑ k ∈ Finset.range n, |c (k + 1) - c k|) := by
  cases n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, abs_zero, add_zero]; linarith
  | succ m =>
    rw [s3b_abel c v m]
    have h1 : |c m * v (m + 1)| ≤ M := by
      rw [abs_mul]
      have := mul_le_mul (hc m) (hv (m + 1) le_rfl) (abs_nonneg _) zero_le_one
      linarith
    have h2 : |c 0 * v 0| ≤ M := by
      rw [abs_mul]
      have := mul_le_mul (hc 0) (hv 0 (Nat.zero_le _)) (abs_nonneg _) zero_le_one
      linarith
    have h3 : |∑ k ∈ Finset.range m, (c (k + 1) - c k) * v (k + 1)| ≤
        M * ∑ k ∈ Finset.range m, |c (k + 1) - c k| := by
      calc |∑ k ∈ Finset.range m, (c (k + 1) - c k) * v (k + 1)|
          ≤ ∑ k ∈ Finset.range m, |(c (k + 1) - c k) * v (k + 1)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range m, M * |c (k + 1) - c k| := by
            apply Finset.sum_le_sum
            intro k hk
            rw [abs_mul, mul_comm]
            have hk' : k + 1 ≤ m + 1 := by rw [Finset.mem_range] at hk; omega
            exact mul_le_mul_of_nonneg_right (hv (k + 1) hk') (abs_nonneg _)
        _ = M * ∑ k ∈ Finset.range m, |c (k + 1) - c k| := by rw [Finset.mul_sum]
    have h4 : ∑ k ∈ Finset.range m, |c (k + 1) - c k| ≤
        ∑ k ∈ Finset.range (m + 1), |c (k + 1) - c k| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
        (fun _ _ _ => abs_nonneg _)
    have h5 := mul_le_mul_of_nonneg_left h4 hM
    have key : ∀ X Y Z : ℝ, |X - Y - Z| ≤ |X| + |Y| + |Z| := by
      intro X Y Z
      have := abs_sub (X - Y) Z
      have := abs_sub X Y
      linarith
    have hk := key (c m * v (m + 1)) (c 0 * v 0) (∑ k ∈ Finset.range m, (c (k + 1) - c k) * v (k + 1))
    rw [mul_add]
    linarith

/-- 好格指示：$\lfloor\theta k\rfloor<\theta k$ 且 $\theta(k+1)<\lfloor\theta k\rfloor+1$ 时为 $1$，否则为 $0$。 -/
private noncomputable def s3bGood (θ : ℝ) (k : ℕ) : ℝ :=
  if ((⌊θ * (k : ℝ)⌋ : ℤ) : ℝ) < θ * (k : ℝ) ∧ θ * ((k : ℝ) + 1) < ((⌊θ * (k : ℝ)⌋ : ℤ) : ℝ) + 1
  then 1 else 0

/-- 通用的望远镜式界：若 $g_k\le D_k+[k=0]\cdot1+[k\ge1]\cdot D_{k-1}$，$D\ge0$，则 $\sum_{k\le N}g_k\le2\sum_{k\le N}D_k+1$。 -/
private theorem s3b_telescope (g D : ℕ → ℝ) (N : ℕ) (hD : ∀ k, 0 ≤ D k)
    (hterm : ∀ k, g k ≤ D k + (if k = 0 then 1 else D (k - 1))) :
    ∑ k ∈ Finset.range (N + 1), g k ≤ 2 * ∑ k ∈ Finset.range (N + 1), D k + 1 := by
  have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.range (N + 1)) => hterm k)
  have e1 : ∑ k ∈ Finset.range (N + 1), (if k = 0 then (1 : ℝ) else D (k - 1)) =
      ∑ k ∈ Finset.range N, D k + 1 := by
    rw [Finset.sum_range_succ']
    simp
  rw [Finset.sum_add_distrib, e1] at hsum
  have h3 : ∑ k ∈ Finset.range N, D k ≤ ∑ k ∈ Finset.range (N + 1), D k := by
    rw [Finset.sum_range_succ]; linarith [hD N]
  linarith

/-- 取整计数：$\sum_{k\le N}(1-g_k)\le2\lfloor\theta(N+1)\rfloor+1$（$\theta>0$）。 -/
private theorem s3b_count (θ : ℝ) (hθ : 0 < θ) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (1 - s3bGood θ k) ≤ 2 * ((⌊θ * ((N : ℝ) + 1)⌋ : ℤ) : ℝ) + 1 := by
  have hF : ∀ k : ℕ, ((⌊θ * (k : ℝ)⌋ : ℤ) : ℝ) ≤ ((⌊θ * ((k + 1 : ℕ) : ℝ)⌋ : ℤ) : ℝ) := by
    intro k
    have hle : θ * (k : ℝ) ≤ θ * ((k + 1 : ℕ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast Int.floor_mono hle
  have hD : ∀ k : ℕ, 0 ≤ ((⌊θ * ((k + 1 : ℕ) : ℝ)⌋ : ℤ) : ℝ) - ((⌊θ * (k : ℝ)⌋ : ℤ) : ℝ) :=
    fun k => by linarith [hF k]
  have hterm : ∀ k : ℕ, 1 - s3bGood θ k ≤
      (((⌊θ * ((k + 1 : ℕ) : ℝ)⌋ : ℤ) : ℝ) - ((⌊θ * (k : ℝ)⌋ : ℤ) : ℝ)) +
        (if k = 0 then 1 else ((⌊θ * (((k - 1) + 1 : ℕ) : ℝ)⌋ : ℤ) : ℝ)
          - ((⌊θ * ((k - 1 : ℕ) : ℝ)⌋ : ℤ) : ℝ)) := by
    intro k
    unfold s3bGood
    by_cases hg : ((⌊θ * (k : ℝ)⌋ : ℤ) : ℝ) < θ * (k : ℝ) ∧
        θ * ((k : ℝ) + 1) < ((⌊θ * (k : ℝ)⌋ : ℤ) : ℝ) + 1
    · rw [if_pos hg]
      have h1 : 0 ≤ (if k = 0 then (1 : ℝ) else ((⌊θ * (((k - 1) + 1 : ℕ) : ℝ)⌋ : ℤ) : ℝ)
          - ((⌊θ * ((k - 1 : ℕ) : ℝ)⌋ : ℤ) : ℝ)) := by
        split_ifs with hk
        · norm_num
        · exact hD (k - 1)
      linarith [hD k]
    · rw [if_neg hg]
      by_cases hx : ((⌊θ * (k : ℝ)⌋ : ℤ) : ℝ) < θ * (k : ℝ)
      · have hθk : ((⌊θ * (k : ℝ)⌋ : ℤ) : ℝ) + 1 ≤ θ * ((k : ℝ) + 1) := by
          by_contra hc
          push_neg at hc
          exact hg ⟨hx, hc⟩
        have hint : ⌊θ * (k : ℝ)⌋ + 1 ≤ ⌊θ * ((k + 1 : ℕ) : ℝ)⌋ := by
          apply Int.le_floor.mpr
          push_cast
          linarith
        have hcast : ((⌊θ * (k : ℝ)⌋ + 1 : ℤ) : ℝ) ≤ ((⌊θ * ((k + 1 : ℕ) : ℝ)⌋ : ℤ) : ℝ) := by
          exact_mod_cast hint
        rw [Int.cast_add, Int.cast_one] at hcast
        have h1 : 0 ≤ (if k = 0 then (1 : ℝ) else ((⌊θ * (((k - 1) + 1 : ℕ) : ℝ)⌋ : ℤ) : ℝ)
            - ((⌊θ * ((k - 1 : ℕ) : ℝ)⌋ : ℤ) : ℝ)) := by
          split_ifs with hk
          · norm_num
          · exact hD (k - 1)
        linarith [hD k]
      · have hxq : θ * (k : ℝ) = ((⌊θ * (k : ℝ)⌋ : ℤ) : ℝ) :=
          le_antisymm (not_lt.mp hx) (Int.floor_le _)
        cases k with
        | zero =>
          rw [if_pos rfl]
          linarith [hD 0]
        | succ j =>
          have hjlt : ((⌊θ * (j : ℝ)⌋ : ℤ) : ℝ) < ((⌊θ * ((j + 1 : ℕ) : ℝ)⌋ : ℤ) : ℝ) := by
            have h1 := Int.floor_le (θ * (j : ℝ))
            have h2 : θ * (j : ℝ) < θ * ((j + 1 : ℕ) : ℝ) := by push_cast; nlinarith
            linarith [hxq]
          have hlt : ⌊θ * (j : ℝ)⌋ < ⌊θ * ((j + 1 : ℕ) : ℝ)⌋ := by exact_mod_cast hjlt
          have hint : ⌊θ * (j : ℝ)⌋ + 1 ≤ ⌊θ * ((j + 1 : ℕ) : ℝ)⌋ := Int.add_one_le_iff.mpr hlt
          have hcast : ((⌊θ * (j : ℝ)⌋ + 1 : ℤ) : ℝ) ≤ ((⌊θ * ((j + 1 : ℕ) : ℝ)⌋ : ℤ) : ℝ) := by
            exact_mod_cast hint
          rw [Int.cast_add, Int.cast_one] at hcast
          rw [if_neg (by omega : j + 1 ≠ 0)]
          have hj1 : j + 1 - 1 = j := by omega
          rw [hj1]
          have := hD (j + 1)
          linarith
  have hs := s3b_telescope (fun k => 1 - s3bGood θ k)
    (fun k => ((⌊θ * ((k + 1 : ℕ) : ℝ)⌋ : ℤ) : ℝ) - ((⌊θ * (k : ℝ)⌋ : ℤ) : ℝ)) N hD hterm
  have hsD : ∑ k ∈ Finset.range (N + 1), (((⌊θ * ((k + 1 : ℕ) : ℝ)⌋ : ℤ) : ℝ) - ((⌊θ * (k : ℝ)⌋ : ℤ) : ℝ))
      = ((⌊θ * ((N + 1 : ℕ) : ℝ)⌋ : ℤ) : ℝ) - ((⌊θ * ((0 : ℕ) : ℝ)⌋ : ℤ) : ℝ) :=
    Finset.sum_range_sub (fun k : ℕ => ((⌊θ * (k : ℝ)⌋ : ℤ) : ℝ)) (N + 1)
  have e : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
  rw [e] at hsD
  simp only [Nat.cast_zero, mul_zero, Int.floor_zero, Int.cast_zero, sub_zero] at hsD
  linarith

/-- 符号因子 $(-1)^{\lfloor\theta k\rfloor}$。 -/
private noncomputable def s3bSign (θ : ℝ) (k : ℕ) : ℝ := (-1 : ℝ) ^ (⌊θ * (k : ℝ)⌋)

private theorem s3b_good_zero_one (θ : ℝ) (k : ℕ) : s3bGood θ k = 0 ∨ s3bGood θ k = 1 := by
  unfold s3bGood; split_ifs <;> simp

private theorem s3b_sign_abs (θ : ℝ) (k : ℕ) : |s3bSign θ k| = 1 := by
  unfold s3bSign; simp

private theorem s3b_good_cond {θ : ℝ} {k : ℕ} (hg : s3bGood θ k = 1) :
    ((⌊θ * (k : ℝ)⌋ : ℤ) : ℝ) < θ * (k : ℝ) ∧
      θ * ((k : ℝ) + 1) < ((⌊θ * (k : ℝ)⌋ : ℤ) : ℝ) + 1 := by
  by_contra hc
  unfold s3bGood at hg
  rw [if_neg hc] at hg
  norm_num at hg

/-- 好格时 $\lfloor\theta(k+1)\rfloor=\lfloor\theta k\rfloor$。 -/
private theorem s3b_floor_eq {θ : ℝ} (hθ : 0 < θ) {k : ℕ} (hg : s3bGood θ k = 1) :
    ⌊θ * ((k + 1 : ℕ) : ℝ)⌋ = ⌊θ * (k : ℝ)⌋ := by
  obtain ⟨_, h2⟩ := s3b_good_cond hg
  have hmono : ⌊θ * (k : ℝ)⌋ ≤ ⌊θ * ((k + 1 : ℕ) : ℝ)⌋ := by
    apply Int.floor_mono
    push_cast
    nlinarith
  have hlt : ⌊θ * ((k + 1 : ℕ) : ℝ)⌋ < ⌊θ * (k : ℝ)⌋ + 1 := by
    rw [Int.floor_lt]
    push_cast
    exact h2
  omega

/-- 好格的分段：$\lfloor\theta k\rfloor=q$ 时，$[kh,(k+1)h]$ 落在 $\log|2\sin|$ 的一个单调段内。 -/
private theorem s3b_good_piece (h : ℝ) (hh : 0 < h) (k : ℕ) (hk : s3bGood (2 / π * h) k = 1) :
    (∃ i : ℤ, ⌊2 / π * h * (k : ℝ)⌋ = 2 * i ∧
        MonotoneOn (fun w => Real.log |2 * Real.sin w|)
          (Set.Icc ((k : ℝ) * h) (((k : ℝ) + 1) * h))) ∨
    (∃ i : ℤ, ⌊2 / π * h * (k : ℝ)⌋ = 2 * i + 1 ∧
        AntitoneOn (fun w => Real.log |2 * Real.sin w|)
          (Set.Icc ((k : ℝ) * h) (((k : ℝ) + 1) * h))) := by
  have hpi := pi_pos
  have hpi0 : π ≠ 0 := hpi.ne'
  obtain ⟨hJ1, hJ2⟩ := s3b_good_cond hk
  have hx : π / 2 * ((⌊2 / π * h * (k : ℝ)⌋ : ℤ) : ℝ) < (k : ℝ) * h := by
    have h1 := mul_lt_mul_of_pos_left hJ1 (half_pos hpi)
    have e : π / 2 * (2 / π * h * (k : ℝ)) = (k : ℝ) * h := by field_simp
    linarith
  have hy : ((k : ℝ) + 1) * h < π / 2 * (((⌊2 / π * h * (k : ℝ)⌋ : ℤ) : ℝ) + 1) := by
    have h1 := mul_lt_mul_of_pos_left hJ2 (half_pos hpi)
    have e : π / 2 * (2 / π * h * ((k : ℝ) + 1)) = ((k : ℝ) + 1) * h := by field_simp
    linarith
  obtain ⟨i, hi | hi⟩ := Int.even_or_odd' (⌊2 / π * h * (k : ℝ)⌋)
  · left
    refine ⟨i, hi, ?_⟩
    have hq : ((⌊2 / π * h * (k : ℝ)⌋ : ℤ) : ℝ) = 2 * (i : ℝ) := by rw [hi]; push_cast; ring
    rw [hq] at hx hy
    have e1 : π / 2 * (2 * (i : ℝ)) = (i : ℝ) * π := by ring
    have e2 : π / 2 * (2 * (i : ℝ) + 1) = (i : ℝ) * π + π / 2 := by ring
    rw [e1] at hx
    rw [e2] at hy
    have hsub : Set.Icc ((k : ℝ) * h) (((k : ℝ) + 1) * h) ⊆
        Set.Ioc ((i : ℝ) * π) ((i : ℝ) * π + π / 2) := by
      intro z hz
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    exact (log_abs_two_sin_monotoneOn i).mono hsub
  · right
    refine ⟨i, hi, ?_⟩
    have hq : ((⌊2 / π * h * (k : ℝ)⌋ : ℤ) : ℝ) = 2 * (i : ℝ) + 1 := by rw [hi]; push_cast; ring
    rw [hq] at hx hy
    have e1 : π / 2 * (2 * (i : ℝ) + 1) = (i : ℝ) * π + π / 2 := by ring
    have e2 : π / 2 * (2 * (i : ℝ) + 1 + 1) = ((i : ℝ) + 1) * π := by ring
    rw [e1] at hx
    rw [e2] at hy
    have hsub : Set.Icc ((k : ℝ) * h) (((k : ℝ) + 1) * h) ⊆
        Set.Ico ((i : ℝ) * π + π / 2) (((i : ℝ) + 1) * π) := by
      intro z hz
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    exact (log_abs_two_sin_antitoneOn i).mono hsub

/-- 好格的单格误差与符号：$|E_k|\le h|\Delta_k|$，且 $s_k\Delta_k=|\Delta_k|$。 -/
private theorem s3b_cell_good {h : ℝ} (hh : 0 < h) (k : ℕ) (hk : s3bGood (2 / π * h) k = 1) :
    abs (h * Real.log |2 * Real.sin (((k : ℝ) + 1) * h)|
        - ∫ w in ((k : ℝ) * h)..(((k : ℝ) + 1) * h), Real.log |2 * Real.sin w|) ≤
      h * abs (Real.log |2 * Real.sin (((k : ℝ) + 1) * h)| - Real.log |2 * Real.sin ((k : ℝ) * h)|) ∧
    s3bSign (2 / π * h) k * (Real.log |2 * Real.sin (((k : ℝ) + 1) * h)|
        - Real.log |2 * Real.sin ((k : ℝ) * h)|) =
      abs (Real.log |2 * Real.sin (((k : ℝ) + 1) * h)| - Real.log |2 * Real.sin ((k : ℝ) * h)|) := by
  have e : ((k : ℝ) + 1) * h = (k : ℝ) * h + h := by ring
  have hle : (k : ℝ) * h ≤ ((k : ℝ) + 1) * h := by nlinarith
  rcases s3b_good_piece h hh k hk with ⟨i, hi, hmono⟩ | ⟨i, hi, hanti⟩
  · have hsign : s3bSign (2 / π * h) k = 1 := by
      unfold s3bSign
      rw [hi, zpow_mul]
      norm_num
    have hm : Real.log |2 * Real.sin ((k : ℝ) * h)| ≤ Real.log |2 * Real.sin (((k : ℝ) + 1) * h)| :=
      hmono ⟨le_refl _, hle⟩ ⟨hle, le_refl _⟩ hle
    rw [e] at hmono hm ⊢
    refine ⟨abs_right_sub_integral_le_of_monotoneOn hh.le hmono, ?_⟩
    rw [hsign, one_mul, abs_of_nonneg (sub_nonneg.mpr hm)]
  · have hsign : s3bSign (2 / π * h) k = -1 := by
      unfold s3bSign
      rw [hi, zpow_add₀ (by norm_num), zpow_mul]
      norm_num
    have hm : Real.log |2 * Real.sin (((k : ℝ) + 1) * h)| ≤ Real.log |2 * Real.sin ((k : ℝ) * h)| :=
      hanti ⟨le_refl _, hle⟩ ⟨hle, le_refl _⟩ hle
    rw [e] at hanti hm ⊢
    refine ⟨abs_right_sub_integral_le_of_antitoneOn hh.le hanti, ?_⟩
    rw [hsign, neg_one_mul, abs_of_nonpos (sub_nonpos.mpr hm)]

/-- 相邻格的系数差：$|c_{k+1}-c_k|\le(1-g_k)+(1-g_{k+1})$，其中 $c_k=g_k s_k$。 -/
private theorem s3b_c_diff (θ : ℝ) (hθ : 0 < θ) (k : ℕ) :
    abs (s3bGood θ (k + 1) * s3bSign θ (k + 1) - s3bGood θ k * s3bSign θ k) ≤
      (1 - s3bGood θ k) + (1 - s3bGood θ (k + 1)) := by
  have hs := s3b_sign_abs θ k
  have hs' := s3b_sign_abs θ (k + 1)
  rcases s3b_good_zero_one θ k with hk0 | hk1 <;>
    rcases s3b_good_zero_one θ (k + 1) with hk1' | hk1'
  · rw [hk0, hk1']; simp
  · rw [hk0, hk1']
    simp [hs']
  · rw [hk1, hk1']
    have hfl := s3b_floor_eq hθ hk1
    unfold s3bSign at *
    rw [hfl]
    simp [hs]
  · rw [hk1, hk1']
    have hfl := s3b_floor_eq hθ hk1
    unfold s3bSign at *
    rw [hfl]
    simp

/-- 坏格的单格界：$|E_k|\le(1+|C_1|(1+1/\log3))\,h\log r$（$h\le1$，$k+1<r$）。 -/
private theorem s3b_bad_bound {a r : ℕ} (ha : 1 ≤ a) (hr : Odd r) (hr3 : 3 ≤ r)
    (hcop : Nat.Coprime a r) (hh1 : stepH a r ≤ 1) (k : ℕ) (hk : k + 1 < r) (C1 : ℝ)
    (hC1 : ∀ u h : ℝ, 0 < h → h ≤ 1 →
      abs (∫ w in u..u + h, Real.log |2 * Real.sin w|) ≤ C1 * h * (1 + |Real.log h|)) :
    abs (stepH a r * Real.log |2 * Real.sin (((k : ℝ) + 1) * stepH a r)|
        - ∫ w in ((k : ℝ) * stepH a r)..(((k : ℝ) + 1) * stepH a r), Real.log |2 * Real.sin w|) ≤
      (1 + |C1| * (1 + 1 / Real.log 3)) * stepH a r * Real.log r := by
  have hr1 : (1 : ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  have hrpos : (0 : ℝ) < r := by linarith
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hh0 : 0 < stepH a r := div_pos (mul_pos (mul_pos two_pos pi_pos) (by linarith)) hrpos
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlogr : Real.log 3 ≤ Real.log r := Real.log_le_log (by norm_num) (by exact_mod_cast hr3)
  have hlogr0 : 0 ≤ Real.log r := by linarith
  have hhr : stepH a r * r = 2 * π * a := by unfold stepH; field_simp
  have hlogh : |Real.log (stepH a r)| ≤ Real.log r := by
    have hneg : Real.log (stepH a r) ≤ 0 := Real.log_nonpos hh0.le hh1
    rw [abs_of_nonpos hneg]
    have h1 : 1 / (r : ℝ) ≤ stepH a r := by
      rw [div_le_iff₀ hrpos, hhr]
      nlinarith [Real.pi_gt_three]
    have h2 := Real.log_le_log (by positivity) h1
    rw [one_div, Real.log_inv] at h2
    linarith
  have hsamp := abs_log_sample_le hr hr3 hcop (m := k + 1) (by omega) hk
  push_cast at hsamp
  have hcell := hC1 ((k : ℝ) * stepH a r) (stepH a r) hh0 hh1
  have e : ((k : ℝ) + 1) * stepH a r = (k : ℝ) * stepH a r + stepH a r := by ring
  rw [e] at hsamp ⊢
  have hpsi : abs (stepH a r * Real.log |2 * Real.sin ((k : ℝ) * stepH a r + stepH a r)|) ≤
      stepH a r * Real.log r := by
    rw [abs_mul, abs_of_pos hh0]
    exact mul_le_mul_of_nonneg_left hsamp hh0.le
  have hk1 : 1 + Real.log r ≤ (1 + 1 / Real.log 3) * Real.log r := by
    have h3 : 1 ≤ Real.log r / Real.log 3 := (one_le_div hlog3).mpr hlogr
    have e3 : (1 + 1 / Real.log 3) * Real.log r = Real.log r + Real.log r / Real.log 3 := by ring
    linarith
  have hI : abs (∫ w in ((k : ℝ) * stepH a r)..((k : ℝ) * stepH a r + stepH a r),
      Real.log |2 * Real.sin w|) ≤ |C1| * (1 + 1 / Real.log 3) * (stepH a r * Real.log r) := by
    have hpos : 0 ≤ stepH a r * (1 + |Real.log (stepH a r)|) := mul_nonneg hh0.le (by positivity)
    have h4 : C1 * stepH a r * (1 + |Real.log (stepH a r)|) ≤
        |C1| * stepH a r * (1 + Real.log r) := by
      have h5 : C1 * stepH a r * (1 + |Real.log (stepH a r)|) ≤
          |C1| * (stepH a r * (1 + |Real.log (stepH a r)|)) := by
        have := mul_le_mul_of_nonneg_right (le_abs_self C1) hpos
        linarith [this, show C1 * stepH a r * (1 + |Real.log (stepH a r)|) =
          C1 * (stepH a r * (1 + |Real.log (stepH a r)|)) by ring]
      have h6 : |C1| * (stepH a r * (1 + |Real.log (stepH a r)|)) ≤
          |C1| * (stepH a r * (1 + Real.log r)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hh0.le) (abs_nonneg _)
      linarith [show |C1| * (stepH a r * (1 + Real.log r)) = |C1| * stepH a r * (1 + Real.log r) by ring]
    have h7 : |C1| * stepH a r * (1 + Real.log r) ≤
        |C1| * stepH a r * ((1 + 1 / Real.log 3) * Real.log r) :=
      mul_le_mul_of_nonneg_left hk1 (by positivity)
    have e4 : |C1| * stepH a r * ((1 + 1 / Real.log 3) * Real.log r) =
        |C1| * (1 + 1 / Real.log 3) * (stepH a r * Real.log r) := by ring
    linarith [hcell]
  have e5 : (1 + |C1| * (1 + 1 / Real.log 3)) * stepH a r * Real.log r =
      stepH a r * Real.log r + |C1| * (1 + 1 / Real.log 3) * (stepH a r * Real.log r) := by ring
  rw [e5]
  linarith [abs_sub (stepH a r * Real.log |2 * Real.sin ((k : ℝ) * stepH a r + stepH a r)|)
    (∫ w in ((k : ℝ) * stepH a r)..((k : ℝ) * stepH a r + stepH a r), Real.log |2 * Real.sin w|)]

/-- 「对所有 $0\le n<r$，有一致估计 $h\log F(n)=-\Lambda(nh)+O_a(h\log r)$」：对每个 $a\ge1$，存在常数 $C$，
使得对所有与 $a$ 互素的奇数 $r\ge3$ 与 $0\le n<r$，$|h\log F(n)+\Lambda(nh)|\le Ch\log r$。 -/
theorem riemann_sum_estimate (a : ℕ) (ha : 1 ≤ a) :
    ∃ C : ℝ, ∀ r : ℕ, Odd r → 3 ≤ r → Nat.Coprime a r → ∀ n : ℕ, n < r →
      |stepH a r * Real.log (fProd (stepH a r) n) + lobachevsky (n * stepH a r)| ≤
        C * stepH a r * Real.log r := by
  obtain ⟨C1, hC1⟩ := abs_integral_log_cell_le
  have hpi := pi_pos
  have hpi3 := Real.pi_gt_three
  have hΛ : 0 < lobachevsky (π / 6) := lobachevsky_pi_div_six_pos
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hinv3 : 0 < 1 / Real.log 3 := one_div_pos.mpr hlog3
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  obtain ⟨K0, hK0def⟩ : ∃ K0 : ℝ, K0 = 1 + |C1| * (1 + 1 / Real.log 3) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K0 := by rw [hK0def]; nlinarith [abs_nonneg C1]
  obtain ⟨Kc, hKcdef⟩ : ∃ Kc : ℝ, Kc = 2 * π * a * (1 + 2 * lobachevsky (π / 6) / Real.log 3) :=
    ⟨_, rfl⟩
  have hKc : 0 ≤ Kc := by
    rw [hKcdef]
    have h2 : 0 ≤ 2 * lobachevsky (π / 6) / Real.log 3 := div_nonneg (by linarith) hlog3.le
    exact mul_nonneg (by positivity) (by linarith)
  refine ⟨(K0 * (8 * a + 1) + (16 * a + 4)) + Kc, fun r hr hr3 hcop n hn => ?_⟩
  have hr1 : (1 : ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  have hrpos : (0 : ℝ) < r := by linarith
  have hlogr : Real.log 3 ≤ Real.log r := Real.log_le_log (by norm_num) (by exact_mod_cast hr3)
  have hlogr0 : 0 ≤ Real.log r := by linarith
  have hh0 : 0 < stepH a r := div_pos (mul_pos (mul_pos two_pos hpi) (by linarith)) hrpos
  have hhr : stepH a r * r = 2 * π * a := by unfold stepH; field_simp
  have hid := s3b_identity a r hr hr3 hcop n hn
  rw [hid]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rcases le_total (stepH a r) 1 with hh1 | hh1
  · -- 主情形：h ≤ 1
    have hθ0 : 0 < 2 / π * stepH a r := mul_pos (div_pos two_pos hpi) hh0
    have hper : ∀ k ∈ Finset.range n,
        abs (stepH a r * Real.log |2 * Real.sin (((k : ℝ) + 1) * stepH a r)|
          - ∫ w in ((k : ℝ) * stepH a r)..(((k : ℝ) + 1) * stepH a r), Real.log |2 * Real.sin w|) ≤
          K0 * stepH a r * Real.log r * (1 - s3bGood (2 / π * stepH a r) k) +
            stepH a r * (s3bGood (2 / π * stepH a r) k * s3bSign (2 / π * stepH a r) k *
              (Real.log |2 * Real.sin (((k : ℝ) + 1) * stepH a r)|
                - Real.log |2 * Real.sin ((k : ℝ) * stepH a r)|)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rcases s3b_good_zero_one (2 / π * stepH a r) k with hg0 | hg1
      · have hb := s3b_bad_bound ha hr hr3 hcop hh1 k (by omega) C1 hC1
        rw [← hK0def] at hb
        rw [hg0]
        simp only [sub_zero, zero_mul, mul_zero, add_zero, mul_one]
        exact hb
      · obtain ⟨hc1, hc2⟩ := s3b_cell_good hh0 k hg1
        rw [hg1, one_mul, hc2]
        simp only [sub_self, mul_zero, zero_add]
        exact hc1
    have hsumE := Finset.sum_le_sum hper
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsumE
    have hθr : 2 / π * stepH a r * r = 4 * a := by
      have e : 2 / π * stepH a r * r = 2 / π * (stepH a r * r) := by ring
      rw [e, hhr]
      field_simp
      ring
    have hn1 : n + 1 ≤ r := hn
    have hnr' : (n : ℝ) + 1 ≤ r := by exact_mod_cast hn1
    have hT1 : ∑ k ∈ Finset.range (n + 1), (1 - s3bGood (2 / π * stepH a r) k) ≤ 8 * a + 1 := by
      have hc := s3b_count (2 / π * stepH a r) hθ0 n
      have hfl := Int.floor_le (2 / π * stepH a r * ((n : ℝ) + 1))
      have hmul : 2 / π * stepH a r * ((n : ℝ) + 1) ≤ 2 / π * stepH a r * r :=
        mul_le_mul_of_nonneg_left hnr' hθ0.le
      linarith
    have hnn0 : ∀ k, 0 ≤ 1 - s3bGood (2 / π * stepH a r) k := by
      intro k
      rcases s3b_good_zero_one (2 / π * stepH a r) k with h0 | h0 <;> rw [h0] <;> norm_num
    have hT : ∑ k ∈ Finset.range n, (1 - s3bGood (2 / π * stepH a r) k) ≤ 8 * a + 1 := by
      rw [Finset.sum_range_succ] at hT1
      linarith [hnn0 n]
    have hX : ∑ k ∈ Finset.range n,
        abs (s3bGood (2 / π * stepH a r) (k + 1) * s3bSign (2 / π * stepH a r) (k + 1)
          - s3bGood (2 / π * stepH a r) k * s3bSign (2 / π * stepH a r) k) ≤ 2 * (8 * a + 1) := by
      have h1 := Finset.sum_le_sum
        (fun k (_ : k ∈ Finset.range n) => s3b_c_diff (2 / π * stepH a r) hθ0 k)
      have h2 : ∑ k ∈ Finset.range n, (1 - s3bGood (2 / π * stepH a r) (k + 1)) ≤ 8 * a + 1 := by
        rw [Finset.sum_range_succ'] at hT1
        linarith [hnn0 0]
      rw [Finset.sum_add_distrib] at h1
      linarith
    obtain ⟨c, hcdef⟩ : ∃ c : ℕ → ℝ,
        c = fun k => s3bGood (2 / π * stepH a r) k * s3bSign (2 / π * stepH a r) k := ⟨_, rfl⟩
    obtain ⟨v, hvdef⟩ : ∃ v : ℕ → ℝ,
        v = fun k : ℕ => Real.log |2 * Real.sin ((k : ℝ) * stepH a r)| := ⟨_, rfl⟩
    have hc : ∀ k, |c k| ≤ 1 := by
      intro k
      rw [hcdef]
      simp only
      rw [abs_mul]
      rcases s3b_good_zero_one (2 / π * stepH a r) k with h0 | h0 <;> rw [h0] <;>
        simp [s3b_sign_abs]
    have hv : ∀ k ≤ n, |v k| ≤ Real.log r := by
      intro k hk
      rw [hvdef]
      simp only
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · rw [hk0]; simp [hlogr0]
      · exact abs_log_sample_le hr hr3 hcop hkpos (by omega)
    have hA := s3b_abel_bound c v (Real.log r) hlogr0 n hc hv
    have hAeq : ∑ k ∈ Finset.range n, s3bGood (2 / π * stepH a r) k * s3bSign (2 / π * stepH a r) k *
        (Real.log |2 * Real.sin (((k : ℝ) + 1) * stepH a r)|
          - Real.log |2 * Real.sin ((k : ℝ) * stepH a r)|)
        = ∑ k ∈ Finset.range n, c k * (v (k + 1) - v k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hcdef, hvdef]
      simp only [Nat.cast_succ]
    rw [← hAeq] at hA
    have hXc : ∑ k ∈ Finset.range n, |c (k + 1) - c k| ≤ 2 * (8 * a + 1) := by
      rw [hcdef]
      exact hX
    have hSabs : ∑ k ∈ Finset.range n, s3bGood (2 / π * stepH a r) k * s3bSign (2 / π * stepH a r) k *
        (Real.log |2 * Real.sin (((k : ℝ) + 1) * stepH a r)|
          - Real.log |2 * Real.sin ((k : ℝ) * stepH a r)|) ≤ Real.log r * (16 * a + 4) := by
      have h1 := le_abs_self (∑ k ∈ Finset.range n, s3bGood (2 / π * stepH a r) k *
        s3bSign (2 / π * stepH a r) k *
        (Real.log |2 * Real.sin (((k : ℝ) + 1) * stepH a r)|
          - Real.log |2 * Real.sin ((k : ℝ) * stepH a r)|))
      have h2 := mul_le_mul_of_nonneg_left (by linarith [hXc] : 2 + ∑ k ∈ Finset.range n, |c (k + 1) - c k| ≤ 16 * a + 4) hlogr0
      linarith
    have hK1 : K0 * stepH a r * Real.log r *
        (∑ k ∈ Finset.range n, (1 - s3bGood (2 / π * stepH a r) k)) ≤
        K0 * stepH a r * Real.log r * (8 * a + 1) :=
      mul_le_mul_of_nonneg_left hT (mul_nonneg (mul_nonneg hK0 hh0.le) hlogr0)
    have hK2 : stepH a r * (∑ k ∈ Finset.range n, s3bGood (2 / π * stepH a r) k *
        s3bSign (2 / π * stepH a r) k *
        (Real.log |2 * Real.sin (((k : ℝ) + 1) * stepH a r)|
          - Real.log |2 * Real.sin ((k : ℝ) * stepH a r)|)) ≤
        stepH a r * (Real.log r * (16 * a + 4)) :=
      mul_le_mul_of_nonneg_left hSabs hh0.le
    have hK3 : 0 ≤ Kc * stepH a r * Real.log r :=
      mul_nonneg (mul_nonneg hKc hh0.le) hlogr0
    linarith
  · -- 粗情形：h ≥ 1，此时 r < 2πa
    have hcr : ∀ k ∈ Finset.range n,
        abs (stepH a r * Real.log |2 * Real.sin (((k : ℝ) + 1) * stepH a r)|
          - ∫ w in ((k : ℝ) * stepH a r)..(((k : ℝ) + 1) * stepH a r), Real.log |2 * Real.sin w|) ≤
          stepH a r * Real.log r + 2 * lobachevsky (π / 6) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hs := abs_log_sample_le hr hr3 hcop (m := k + 1) (by omega) (by omega)
      push_cast at hs
      have hI : abs (∫ w in ((k : ℝ) * stepH a r)..(((k : ℝ) + 1) * stepH a r),
          Real.log |2 * Real.sin w|) ≤ 2 * lobachevsky (π / 6) := by
        have hL := lobachevsky_sub ((k : ℝ) * stepH a r) (((k : ℝ) + 1) * stepH a r)
        have hJ : ∫ w in ((k : ℝ) * stepH a r)..(((k : ℝ) + 1) * stepH a r),
            Real.log |2 * Real.sin w|
            = lobachevsky ((k : ℝ) * stepH a r) - lobachevsky (((k : ℝ) + 1) * stepH a r) := by
          linarith
        rw [hJ]
        have h1 := abs_lobachevsky_le (((k : ℝ) + 1) * stepH a r)
        have h2 := abs_lobachevsky_le ((k : ℝ) * stepH a r)
        have h3 := abs_sub (lobachevsky ((k : ℝ) * stepH a r))
          (lobachevsky (((k : ℝ) + 1) * stepH a r))
        linarith
      have hp : abs (stepH a r * Real.log |2 * Real.sin (((k : ℝ) + 1) * stepH a r)|) ≤
          stepH a r * Real.log r := by
        rw [abs_mul, abs_of_pos hh0]
        exact mul_le_mul_of_nonneg_left hs hh0.le
      have h4 := abs_sub (stepH a r * Real.log |2 * Real.sin (((k : ℝ) + 1) * stepH a r)|)
        (∫ w in ((k : ℝ) * stepH a r)..(((k : ℝ) + 1) * stepH a r), Real.log |2 * Real.sin w|)
      linarith
    have hsum := Finset.sum_le_sum hcr
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hrle : (r : ℝ) ≤ 2 * π * a := by
      rw [← hhr]
      nlinarith
    have hnr : (n : ℝ) ≤ 2 * π * a := by
      have : (n : ℝ) ≤ r := by exact_mod_cast hn.le
      linarith
    have hP : Real.log 3 ≤ stepH a r * Real.log r := by
      have : 1 * Real.log r ≤ stepH a r * Real.log r := mul_le_mul_of_nonneg_right hh1 hlogr0
      linarith
    have hq : 2 * lobachevsky (π / 6) ≤
        2 * lobachevsky (π / 6) / Real.log 3 * (stepH a r * Real.log r) := by
      have h3 := mul_le_mul_of_nonneg_left hP
        (div_nonneg (by linarith : (0 : ℝ) ≤ 2 * lobachevsky (π / 6)) hlog3.le)
      have e : 2 * lobachevsky (π / 6) / Real.log 3 * Real.log 3 = 2 * lobachevsky (π / 6) :=
        div_mul_cancel₀ _ hlog3.ne'
      linarith
    have hpos : 0 ≤ stepH a r * Real.log r + 2 * lobachevsky (π / 6) :=
      add_nonneg (mul_nonneg hh0.le hlogr0) (by linarith)
    have hK : 0 ≤ K0 * (8 * a + 1) + (16 * a + 4) := by
      have : (0 : ℝ) ≤ 8 * a + 1 := by linarith
      nlinarith
    calc _ ≤ (n : ℝ) * (stepH a r * Real.log r + 2 * lobachevsky (π / 6)) := hsum
      _ ≤ 2 * π * a * (stepH a r * Real.log r + 2 * lobachevsky (π / 6)) :=
          mul_le_mul_of_nonneg_right hnr hpos
      _ ≤ (K0 * (8 * a + 1) + (16 * a + 4) + Kc) * stepH a r * Real.log r := by
          rw [hKcdef]
          have h5 := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ 2 * π * a)
          have h6 : 0 ≤ (K0 * (8 * a + 1) + (16 * a + 4)) * (stepH a r * Real.log r) :=
            mul_nonneg hK (mul_nonneg hh0.le hlogr0)
          nlinarith [h5, h6]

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
