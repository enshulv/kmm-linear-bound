module

public import LinearVolumeBound.Section7Sum
public import LinearVolumeBound.MainShort

/-!
# 定理 1.2：$L(K)<25000\,V_K$（原稿第 63 至 73、583、791 至 805 行）

定理 1.2（第 63 至 73 行）：令 $E=\pi\left[\frac{49}{24}(7-4\sqrt3)-\frac12\log\frac43\right]$。对任意双曲纽结
$K\subset S^3$，有 $L(K)\le C_*\left\lfloor\frac{103}{2E}\left(V_K-\frac15\right)\right\rfloor<25000V_K$。

拼接照 `MainShort.lean`，把 $c_{\mathrm{abs}}$ 换成 $C_*$：

1. 第 583 行：加强后的命题 3.1（`sixjAbs_le_cStar`）经 Racah 公式（作者断言 `racah_pow_two`）与第 175 行的截断给出
   命题 2.1 的假设（$c=C_*$），代入命题 2.1 得 $|j_N(K)|\le AN^p\exp(C_*TN/(2\pi))$。
2. 第 799 行：$103/(2E)<6000$（`coreE_bound`）与 $C_*<4.130682$ 相乘，$C_*\cdot\frac{103}{2E}<25000$。
3. 第 802 行：命题 9.1 给出 $T\le\lfloor\frac{103}{2E}(V_K-\frac15)\rfloor$，合起来得定理 1.2。

前提照 `main_short`：文献定理 `LiteraturePremises`、作者未形式化的论证 `AuthorArgumentsUnverified`、第 2 节的纽结理论标准事实
`Sec2Standard`、作者断言 `AuthorAssertions`、构造 `ConstructionFacts`、定理前提 `TheoremPremises`。
前提结构可同时满足的见证是 `exists_premises`（`PremisesToy.lean`），它以 `SphereCapArea`（球冠面积）与 `LensFacts`（透镜面积公式、透镜面积随冠心角距单调）为条件，不是无条件的存在性。$L(K)$ 的写法见 `MainShort.lean` 的 `LLe`。

## Lean 的约定值

- `Int.floor` 对负数向下取整：命题 9.1 给出 $0\le T\le\lfloor\cdot\rfloor$，`theorem_1_2` 里的取整值非负。
  `cStar_floor_lt_of_nonneg` 把这一点写成前提：取整值为负时（$V_K<1/5$）右端的不等式不一定成立。
- `Real.log (4 / 3)` 的自变量为正，`Real.sqrt 3` 的自变量非负，不涉及约定值。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Filter

/-- 第 66 行：定理 1.2 里的 $E=\pi\left[\frac{49}{24}(7-4\sqrt3)-\frac12\log\frac43\right]$ 就是第 664 行的
`coreE`（$E=\pi(49z/24-L)$，$z=7-4\sqrt3$，$L=\frac12\log\frac43$）。 -/
theorem coreE_eq_theorem12 :
    coreE = π * (49 / 24 * (7 - 4 * Real.sqrt 3) - 1 / 2 * Real.log (4 / 3)) := by
  unfold coreE lenL
  rw [zN_eq]; ring

/-! ### 第 583 行：代入命题 2.1

原文：「代入命题 2.1，对钻孔后链环外部 $P$ 的任意含 $T$ 片四面体的理想剖分，均有
$|j_N(K)|\le AN^p\exp(C_*TN/(2\pi))$。」 -/

/-- 命题 2.1 的假设对 $c=C_*$ 成立：Racah 公式用到 $a=2^k$ 的一步（作者断言 `racah_pow_two`，第 169 行）与第 175 行的
截断把 $6j$-符号的模换成 `sixjAbs`，再用加强后的命题 3.1（`sixjAbs_le_cStar`）。写法同 `sixjHyp_cAbs`。 -/
theorem sixjHyp_cStar (D : KnotData) (asr : AuthorAssertions D) : SixjHyp D cStar := by
  unfold SixjHyp SixjHypOf
  intro a ha
  obtain ⟨k, hk2, rfl⟩ := ha
  obtain ⟨r₀, hr₀⟩ := asr.racah_pow_two (2 ^ k) ⟨k, hk2, rfl⟩
  obtain ⟨Ca, ba, hC⟩ := sixjAbs_le_cStar (2 ^ k) Nat.one_le_two_pow
  refine ⟨Ca, ba, max r₀ 3, ?_⟩
  unfold SixjBoundAtOf
  intro r hr hodd col hcol
  have hr3 : 3 ≤ r := le_trans (le_max_right _ _) hr
  have hr0 : r₀ ≤ r := le_trans (le_max_left _ _) hr
  rw [hr₀ r hr0 hodd col hcol, abs_sum_qMin_eq_sixjAbs _ (by omega) col]
  exact hC r hodd hr3 (Nat.Coprime.pow_left k (Nat.coprime_two_left.2 hodd)) col hcol

/-- 第 583 行：$|j_N(K)|\le AN^p\exp(C_*TN/(2\pi))$，对一切 $N\ge1$。$T$ 是 `KnotData` 里给定剖分的四面体数。 -/
theorem jN_le_cStar (D : KnotData) (lit₂ : Sec2Literature D) (s2 : Sec2Standard D) (asr : AuthorAssertions D) :
    ∃ A p : ℝ, ∀ N : ℕ, 1 ≤ N → ‖D.jN N‖ ≤ A * (N : ℝ) ^ p * Real.exp (cStar * D.T * N / (2 * π)) := by
  exact proposition_2_1 D lit₂ s2 asr cStar_nonneg (sixjHyp_cStar D asr)

/-- 中间结论：$L(K)\le C_*T$（第 583 行的界与 `lle_of_bound`）。 -/
theorem L_le_cStar_mul_T (D : KnotData) (lit₂ : Sec2Literature D) (s2 : Sec2Standard D) (asr : AuthorAssertions D) :
    LLe D (cStar * D.T) := by
  obtain ⟨A, p, h⟩ := jN_le_cStar D lit₂ s2 asr
  exact lle_of_bound D (mul_nonneg cStar_nonneg (Nat.cast_nonneg _)) h

/-! ### 第 791 至 805 行：完成定理 1.2

原文：「取前两项并代入 $z>287/4000$、$\pi>157/50$，立得 $103/(2E)<6000$。结合第 7 节末的 $C_*<4.130682$ 与
命题 2.1、9.1，有 $L(K)\le C_*\left\lfloor\frac{103}{2E}\left(V_K-\frac15\right)\right\rfloor<25000V_K$，定理 1.2 得证。」 -/

/-- 「$L(K)\le X$」对 $X$ 单调：$X\le Y$ 时由 `LLe D X` 得 `LLe D Y`。 -/
theorem lle_mono {D : KnotData} {X Y : ℝ} (h : LLe D X) (hXY : X ≤ Y) : LLe D Y := by
  intro ε hε
  filter_upwards [h ε hε] with N hN
  linarith

/-- 第 799 行：「$C_*<4.130682$」与「$103/(2E)<6000$」相乘，$C_*\cdot\frac{103}{2E}<4.130682\cdot6000=24784.092<25000$。
形状同 `cAbs_mul_density_lt`。 -/
theorem cStar_mul_density_lt : cStar * (103 / (2 * coreE)) < 25000 := by
  obtain ⟨hE, hd⟩ := coreE_bound
  have hd0 : 0 < 103 / (2 * coreE) := div_pos (by norm_num) (by linarith)
  calc cStar * (103 / (2 * coreE)) < (4130682 / 1000000) * (103 / (2 * coreE)) :=
        mul_lt_mul_of_pos_right cStar_lt hd0
    _ < (4130682 / 1000000) * 6000 := mul_lt_mul_of_pos_left hd (by norm_num)
    _ < 25000 := by norm_num

/-- 第 802 行的右半「$C_*\lfloor\frac{103}{2E}(V-\frac15)\rfloor<25000V$」，前提是取整值非负。 -/
theorem cStar_floor_lt_of_nonneg {V : ℝ} (h : 0 ≤ ⌊103 / (2 * coreE) * (V - 1 / 5)⌋) :
    cStar * ((⌊103 / (2 * coreE) * (V - 1 / 5)⌋ : ℤ) : ℝ) < 25000 * V := by
  obtain ⟨hE, _⟩ := coreE_bound
  have hd0 : 0 < 103 / (2 * coreE) := div_pos (by norm_num) (by linarith)
  have hfl := Int.floor_le (103 / (2 * coreE) * (V - 1 / 5))
  have hx : 0 ≤ 103 / (2 * coreE) * (V - 1 / 5) := by
    have : (0 : ℝ) ≤ ((⌊103 / (2 * coreE) * (V - 1 / 5)⌋ : ℤ) : ℝ) := by exact_mod_cast h
    linarith
  have hv : 0 ≤ V - 1 / 5 := nonneg_of_mul_nonneg_right (by linarith) hd0
  have h1 := mul_le_mul_of_nonneg_left hfl cStar_nonneg
  have h2 : cStar * (103 / (2 * coreE)) * (V - 1 / 5) ≤ 25000 * (V - 1 / 5) :=
    mul_le_mul_of_nonneg_right cStar_mul_density_lt.le hv
  nlinarith

/-- 见证：$V=10$ 时 `cStar_floor_lt_of_nonneg` 的前提成立。 -/
theorem cStar_floor_lt_of_nonneg_witness : 0 ≤ ⌊103 / (2 * coreE) * ((10 : ℝ) - 1 / 5)⌋ := by
  obtain ⟨hE, _⟩ := coreE_bound
  exact Int.floor_nonneg.2 (mul_nonneg (div_nonneg (by norm_num) (by linarith)) (by norm_num))

/-- **定理 1.2**（第 72、802 行）：$L(K)\le C_*\left\lfloor\frac{103}{2E}\left(V_K-\frac15\right)\right\rfloor<25000V_K$。
$E$ 在 Lean 中写作 `coreE`，与第 66 行的式子相等见 `coreE_eq_theorem12`。
前提结构可同时满足的见证 `exists_premises` 以 `SphereCapArea`、`LensFacts` 为条件（见 `PremisesToy.lean`）。 -/
theorem theorem_1_2 (D : KnotData) (lit : LiteraturePremises D) (au : AuthorArgumentsUnverified D)
    (s2 : Sec2Standard D) (asr : AuthorAssertions D) (con : ConstructionFacts D) (thm : TheoremPremises D) :
    LLe D (cStar * ((⌊103 / (2 * coreE) * (D.volK - 1 / 5)⌋ : ℤ) : ℝ)) ∧
      cStar * ((⌊103 / (2 * coreE) * (D.volK - 1 / 5)⌋ : ℤ) : ℝ) < 25000 * D.volK := by
  have hT := proposition_9_1 D lit.geom au.geom con asr thm
  have hT' : (D.T : ℝ) ≤ ((⌊103 / (2 * coreE) * (D.volK - 1 / 5)⌋ : ℤ) : ℝ) := by exact_mod_cast hT
  have hnn : 0 ≤ ⌊103 / (2 * coreE) * (D.volK - 1 / 5)⌋ := le_trans (by positivity) hT
  exact ⟨lle_mono (L_le_cStar_mul_T D lit.sec2 s2 asr)
      (mul_le_mul_of_nonneg_left hT' cStar_nonneg), cStar_floor_lt_of_nonneg hnn⟩

/-- 定理 1.2 写成与 `main_short` 同形：$L(K)<25000\,V_K$，即存在 $X<25000V_K$ 使 `LLe D X`。 -/
theorem main_theorem (D : KnotData) (lit : LiteraturePremises D) (au : AuthorArgumentsUnverified D)
    (s2 : Sec2Standard D) (asr : AuthorAssertions D) (con : ConstructionFacts D) (thm : TheoremPremises D) :
    ∃ X : ℝ, X < 25000 * D.volK ∧ LLe D X := by
  exact ⟨_, (theorem_1_2 D lit au s2 asr con thm).2, (theorem_1_2 D lit au s2 asr con thm).1⟩

end LinearVolumeBound
