module

public import LinearVolumeBound.Section2
public import LinearVolumeBound.Proposition91

/-!
# 短版主定理 $L(K)<34800\,V_K$（原稿第 75、805 行）

原稿第 75 行：「若仅需较短的证明，在读完第 2、3 节的单项估计后，直接结合第 4' 节的绝对值常数与命题 9.1，
即可得到 $L(K)<34800V_K$」；第 805 行：「若改用第 4' 节的绝对值常数 $c_{\mathrm{abs}}<29/5$，则直接得到 $L(K)<34800V_K$」。

拼接：Racah 公式（文献字段）把 $6j$-符号的模等同于 `sixjAbs`，`sixjAbs_le` 给出命题 2.1 的假设（$c=c_{\mathrm{abs}}$）；
命题 2.1 给出 $L(K)\le c_{\mathrm{abs}}T$；命题 9.1 给出 $T\le\lfloor\frac{103}{2E}(V_K-\frac15)\rfloor$；
再用 $c_{\mathrm{abs}}<29/5$（`cAbs_bounds`）与 $103/(2E)<6000$（`coreE_bound`）。

## $L(K)$ 的写法

$L(K)=\limsup_N\frac{2\pi}{N}\log\max\{1,|j_N(K)|\}$。不用 Lean 的 `limsup`（对无界序列取约定值），
把「$L(K)\le X$」写成 `LLe D X`：对任意 $\varepsilon>0$，最终 $\frac{2\pi}{N}\log\max(1,|j_N|)\le X+\varepsilon$。
「$L(K)<34800V_K$」写成：存在 $X<34800V_K$ 使 `LLe D X`。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Filter

/-- 「$L(K)\le X$」：对任意 $\varepsilon>0$，最终 $\frac{2\pi}{N}\log\max(1,|j_N(K)|)\le X+\varepsilon$。 -/
def LLe (D : KnotData) (X : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, 2 * π / N * Real.log (max 1 ‖D.jN N‖) ≤ X + ε

/-- 锚点（下方向）：$\log\max(1,\cdot)\ge0$，所以 $L(K)\le-1$ 对任何数据都不成立。上方向的锚点见
`PremisesToy.lean` 的 `toyData_LLe_zero`。 -/
theorem not_LLe_neg_one (D : KnotData) : ¬ LLe D (-1) := by
  sorry

/-- 由命题 2.1 形式的界推出增长率上界：$X\ge0$、$|j_N|\le AN^pe^{XN/(2\pi)}$ 对一切 $N\ge1$ 成立时 $L(K)\le X$。
$X<0$ 时结论不成立（左端恒 $\ge0$，见 `not_LLe_neg_one`），所以要 $X\ge0$。 -/
theorem lle_of_bound (D : KnotData) {X A p : ℝ} (hX : 0 ≤ X)
    (h : ∀ N : ℕ, 1 ≤ N → ‖D.jN N‖ ≤ A * (N : ℝ) ^ p * Real.exp (X * N / (2 * π))) : LLe D X := by
  sorry

/-- 命题 2.1 的假设对 $c=c_{\mathrm{abs}}$ 成立：Racah 公式把 $6j$-符号的模等同于 `sixjAbs`，再用 `sixjAbs_le`
（第 3 节逐项取模版，对一切 $a\ge1$、与 $a$ 互素的奇数 $r\ge3$）。 -/
theorem sixjHyp_cAbs (D : KnotData) (lit : Sec3Literature D) : SixjHyp D cAbs := by
  sorry

/-- 中间结论：$L(K)\le c_{\mathrm{abs}}T$（命题 2.1 取 $c=c_{\mathrm{abs}}\ge0$）。 -/
theorem L_le_cAbs_mul_T (D : KnotData) (lit₂ : Sec2Literature D) (lit₃ : Sec3Literature D) (au : Sec2Author D) :
    LLe D (cAbs * D.T) := by
  sorry

/-- 「$c_{\mathrm{abs}}<29/5$」与「$103/(2E)<6000$」相乘：$c_{\mathrm{abs}}\cdot\frac{103}{2E}<\frac{29}{5}\cdot6000=34800$。 -/
theorem cAbs_mul_density_lt : cAbs * (103 / (2 * coreE)) < 34800 := by
  sorry

/-- 短版主定理（原稿第 75、805 行）：$L(K)<34800\,V_K$。 -/
theorem main_short (D : KnotData) (lit : LiteraturePremises D) (au : AuthorArgumentsUnverified D) :
    ∃ X : ℝ, X < 34800 * D.volK ∧ LLe D X := by
  sorry

end LinearVolumeBound
