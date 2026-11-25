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
  sorry

/-- 「每个 $Q_j-T_i$ 均可表为某面的三色半和减去其中一棱颜色，从而满足 $0\le Q_j-T_i\le r-2$」。 -/
theorem tHalf_le_qHalf {r : ℕ} {c : Fin 6 → ℕ} (hc : Admissible r c) (i : Fin 4) (j : Fin 3) :
    tHalf c i ≤ qHalf c j ∧ qHalf c j - tHalf c i ≤ r - 2 := by
  sorry

/-- $T_i\le r-2$（面和 $\le 2r-4$；用于 $T_i+1<r$）。 -/
theorem tHalf_le {r : ℕ} {c : Fin 6 → ℕ} (hc : Admissible r c) (i : Fin 4) : tHalf c i ≤ r - 2 := by
  sorry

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
  sorry

/-- 「当 $k\ge r-1$ 时分子出现因子 $[r]=0$」：$[r]=0$。 -/
theorem qInt_r_eq_zero (a r : ℕ) (hr : r ≠ 0) : qInt (stepH a r) r = 0 := by
  sorry

/-- 「非零采样值满足 $|\sin(mh)|\ge\sin(\pi/r)$」（第 185 行）：$1\le m<r$ 时。 -/
theorem abs_sin_ge {a r m : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) (hcop : Nat.Coprime a r) (hm1 : 1 ≤ m)
    (hm : m < r) : Real.sin (π / r) ≤ |Real.sin (m * stepH a r)| := by
  sorry

/-- $F(n)>0$（$n<r$）。 -/
theorem fProd_pos {a r n : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) (hcop : Nat.Coprime a r) (hn : n < r) :
    0 < fProd (stepH a r) n := by
  sorry

/-- 「将 $|[n]!|=F(n)/|2\sin h|^n$ 代入」。 -/
theorem abs_qFact (h : ℝ) (hh : Real.sin h ≠ 0) (n : ℕ) :
    |qFact h n| = fProd h n / |2 * Real.sin h| ^ n := by
  sorry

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
  sorry

/-- 求和范围内 $t_k\ne0$（约定值说明用）。 -/
theorem racahTerm_ne_zero {a r : ℕ} (ha : 1 ≤ a) (hr : Odd r) (hr3 : 3 ≤ r) (hcop : Nat.Coprime a r)
    {c : Fin 6 → ℕ} (hc : Admissible r c) {k : ℕ} (hk0 : kMin c ≤ k) (hk1 : k ≤ kMax r c) :
    racahTerm (stepH a r) c k ≠ 0 := by
  sorry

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
  sorry

/-- 模 $\pi$ 归约到 $[0,\pi)$。 -/
noncomputable def reducePi (t : ℝ) : ℝ := toIcoMod Real.pi_pos 0 t

/-- 「将八个实数……模 $\pi$ 归约至 $[0,\pi)$」后 Φ 不变（Λ 以 π 为周期），归约后的角满足 `Reduced`。 -/
theorem octaPhi_reducePi (x y : Fin 4 → ℝ) :
    octaPhi (fun i => reducePi (x i)) (fun j => reducePi (y j)) = octaPhi x y ∧
      Reduced (fun i => reducePi (x i)) (fun j => reducePi (y j)) := by
  sorry

/-- 「原八数之和为 $0$，故折后总角 $S$ 为 $\pi$ 的整数倍」。 -/
theorem totalAngle_reducePi {x y : Fin 4 → ℝ} (h : ∑ i, x i + ∑ j, y j = 0) :
    ∃ N : ℕ, totalAngle (fun i => reducePi (x i)) (fun j => reducePi (y j)) = N * π := by
  sorry

/-- 式 (3.2)：「代入 $F(n)$ 的渐近式并利用 $\Lambda(-hk)=-\Lambda(hk)$，得到 $h\log|t_k|=\Phi+O_a(h\log r)$」。 -/
theorem log_racahTerm_estimate (a : ℕ) (ha : 1 ≤ a) :
    ∃ C : ℝ, ∀ r : ℕ, Odd r → 3 ≤ r → Nat.Coprime a r → ∀ c : Fin 6 → ℕ, Admissible r c →
      ∀ k : ℕ, kMin c ≤ k → k ≤ kMax r c →
        |stepH a r * Real.log |racahTerm (stepH a r) c k| -
            octaPhi (xAng (stepH a r) c k) (yAng (stepH a r) c k)| ≤ C * stepH a r * Real.log r := by
  sorry

/-! ### 第 346 行前半：逐项取模的单项估计 -/

/-- 单项：$|t_k|\le r^Ce^{c_{\mathrm{abs}}/h}$（由式 (3.2) 与第 4' 节 `octaPhi_le_cAbs`）。 -/
theorem abs_racahTerm_le (a : ℕ) (ha : 1 ≤ a) :
    ∃ C : ℝ, ∀ r : ℕ, Odd r → 3 ≤ r → Nat.Coprime a r → ∀ c : Fin 6 → ℕ, Admissible r c →
      ∀ k : ℕ, kMin c ≤ k → k ≤ kMax r c →
        |racahTerm (stepH a r) c k| ≤ (r : ℝ) ^ C * Real.exp (cAbs / stepH a r) := by
  sorry

/-- 求和项数至多 $r$。 -/
theorem card_range_le {r : ℕ} {c : Fin 6 → ℕ} : (Finset.Icc (kMin c) (kMax r c)).card ≤ r := by
  sorry

/-- 「将 (3.2) 的误差 $O_a(h\log r)$ 及至多 $r$ 项求和一并吸收进多项式前因子」：命题 3.1 的逐项取模版，
$|\{6j\}_q|\le C_ar^{b_a}e^{c_{\mathrm{abs}}/h}$。 -/
theorem sixjAbs_le (a : ℕ) (ha : 1 ≤ a) :
    ∃ Ca ba : ℝ, ∀ r : ℕ, Odd r → 3 ≤ r → Nat.Coprime a r → ∀ c : Fin 6 → ℕ, Admissible r c →
      sixjAbs a r c ≤ Ca * (r : ℝ) ^ ba * Real.exp (cAbs / stepH a r) := by
  sorry

/-- 见证：可容许着色存在（全为 0），且求和范围非空（$k_-=k_+=0$）。 -/
theorem admissible_zero_witness : Admissible 3 (fun _ => 0) ∧ kMin (fun _ => 0) ≤ kMax 3 (fun _ => 0) := by
  sorry

end LinearVolumeBound
