module

public import LinearVolumeBound.Proposition41

/-!
# 第 4' 节：不借助交替抵消的统一常数 $c_{\mathrm{abs}}$（原稿第 336 至 346 行）

原文（第 338 至 344 行）：「若不借助交替抵消而直接对 Racah 和逐项取模，可得对一切八角配置统一有效的常数
$$c_{\mathrm{abs}}=8\left(\Lambda\!\left(\frac\pi4\right)+\Lambda\!\left(\frac{3\pi}{8}\right)\right)<\frac{29}{5}.$$
证明沿用匹配法：将每对角和模 $\pi$ 归约至 $w\in[0,\pi)$。若原配对和为 $w$，贡献至多 $g(w)$；若为
$w+\pi$，贡献至多 $-\Lambda(w)$，而倍角公式给出 $2\Lambda(w/2)-\Lambda(w)=2\Lambda((\pi-w)/2)\ge 0$，故
$-\Lambda(w)\le g(w)$ 恒成立。每个匹配折后的四数之和仍为 $\pi$ 的整数倍，套用第 4 节的曲率比较，所有非零
候选为 $mg(l\pi/m)$（$2\le m\le 4$，$1\le l<m$）。除第 4 节中已证小于 $41/10$ 的 $l\le 2$ 情形外，唯一新增
候选即 $4g(3\pi/4)=c_{\mathrm{abs}}$。」

第 346 行：「由交错级数前两项得 $C>4/9$，又由 $\cos(\pi/8)>\sqrt3/2$ 与 $\log\sqrt3>1/2$ 得
$\Lambda(3\pi/8)\ge(\pi/8)\log(2\cos(\pi/8))>3/16$，配合第 4 节上界即知 $41/10<c_{\mathrm{abs}}<29/5$
（八角全取 $3\pi/8$ 时等号成立）。」这两个下界与等号情形已在 `LobachevskyBounds.lean`、`Pairing.lean` 证完；
第 346 行后半（吸收误差、推出 $L(K)<34800V_K$）属于阶段 4 的组装，不在本文件。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Finset

/-- $c_{\mathrm{abs}}=8(\Lambda(\pi/4)+\Lambda(3\pi/8))$（原稿第 341 行）。 -/
noncomputable def cAbs : ℝ :=
  8 * (lobachevsky (π / 4) + lobachevsky (3 * π / 8))

/-- 「将每对角和模 $\pi$ 归约至 $w\in[0,\pi)$」：$x+y\in[0,2\pi)$ 折成 $[0,\pi)$。 -/
noncomputable def foldPi (w : ℝ) : ℝ :=
  if w < π then w else w - π

/-- 「倍角公式给出 $2\Lambda(w/2)-\Lambda(w)=2\Lambda((\pi-w)/2)$」。 -/
theorem two_lobachevsky_half_sub_eq (w : ℝ) :
    2 * lobachevsky (w / 2) - lobachevsky w = 2 * lobachevsky ((π - w) / 2) := by
  sorry

/-- 「$\ge 0$」（$0\le w\le\pi$）。与 `neg_lobachevsky_le_gFun` 合起来即「$-\Lambda(w)\le g(w)$ 恒成立」。 -/
theorem two_lobachevsky_pi_sub_half_nonneg {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ π) :
    0 ≤ 2 * lobachevsky ((π - w) / 2) := by
  sorry

/-- 「若原配对和为 $w$，贡献至多 $g(w)$；若为 $w+\pi$，贡献至多 $-\Lambda(w)$……故」每个配对
$f(x,y)\le g(\bar w)$，$\bar w$ 是折后的角和。 -/
theorem pairF_le_gFun_foldPi {x y : ℝ} (hx : x ∈ Set.Ico 0 π) (hy : y ∈ Set.Ico 0 π) :
    pairF x y ≤ gFun (foldPi (x + y)) := by
  sorry

/-- 折后的角和在 $[0,\pi)$ 内。 -/
theorem foldPi_mem {w : ℝ} (h0 : 0 ≤ w) (h1 : w < 2 * π) : foldPi w ∈ Set.Ico 0 π := by
  sorry

/-- 「每个匹配折后的四数之和仍为 $\pi$ 的整数倍」：总角 $N\pi$ 时，折后四数之和为 $n\pi$，$n\le 3$。 -/
theorem exists_sum_foldPi_eq {x y : Fin 4 → ℝ} (hxy : Reduced x y) {N : ℕ}
    (hS : totalAngle x y = N * π) (k : Fin 4) :
    ∃ n : ℕ, n ≤ 3 ∧ ∑ i, foldPi (pairSum x y k i) = n * π := by
  sorry

/-- 「唯一新增候选即 $4g(3\pi/4)=c_{\mathrm{abs}}$」。 -/
theorem four_gFun_three_pi_div_four : 4 * gFun (3 * π / 4) = cAbs := by
  sorry

/-- 「$41/10<c_{\mathrm{abs}}<29/5$」（第 346 行）。 -/
theorem cAbs_bounds : 41 / 10 < cAbs ∧ cAbs < 29 / 5 := by
  sorry

/-- 「所有非零候选为 $mg(l\pi/m)$（$2\le m\le 4$，$1\le l<m$）。除……$l\le 2$ 情形外，唯一新增候选即
$4g(3\pi/4)$」：总和 $n\pi$（$n\le 3$）的每个候选值都不超过 $c_{\mathrm{abs}}$。 -/
theorem candidate_le_cAbs {n m l : ℕ} (hn : n ≤ 3) (h : IsCandidate n m l) :
    (m : ℝ) * gFun (l * π / m) ≤ cAbs := by
  sorry

/-- 单个匹配：匹配和不超过 $c_{\mathrm{abs}}$。 -/
theorem matchingSum_le_cAbs {x y : Fin 4 → ℝ} (hxy : Reduced x y) {N : ℕ}
    (hS : totalAngle x y = N * π) (k : Fin 4) :
    matchingSum x y k ≤ cAbs := by
  sorry

/-- 第 4' 节：「对一切八角配置统一有效的常数」，$\Phi\le c_{\mathrm{abs}}$（八角全取 $3\pi/8$ 时等号成立，
见 `octaPhi_const_three_pi_div_eight`）。 -/
theorem octaPhi_le_cAbs {x y : Fin 4 → ℝ} (hxy : Reduced x y) {N : ℕ}
    (hS : totalAngle x y = N * π) :
    octaPhi x y ≤ cAbs := by
  sorry

end LinearVolumeBound
