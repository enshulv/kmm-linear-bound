module

public import LinearVolumeBound.KnotPremises

/-!
# 第三批：第 9 节第四步的邻点、例外链与短元素

原稿第 720 至 742 行的作者论证转写成定理。陈述照 `KnotPremises.lean` 里的给定与定义；证明体留 `sorry`，由后续填。
每条定理的注释写原稿行号与它用到的给定。
-/

@[expose] public section

namespace LinearVolumeBound

open Real

namespace KnotData

variable (D : KnotData)

/-- 原稿第 728 行「$0<b\le c\le p_0:=\tanh s$」：邻点在以 $v$ 为原点的 Poincaré 球模型里的欧氏模在 $(0,\tanh s]$ 内。
用到的给定：`GeomStandard.nbr_norm_eq`、`ConstructionFacts.nbr_pos`，以及支撑球的存在 `SupportBalls`。 -/
theorem nbr_norm (std : GeomStandard D) (con : ConstructionFacts D) (hsb : D.SupportBalls)
    (v : D.NetPt) (h : D.Nbr v) : 0 < ‖D.nbrPos h‖ ∧ ‖D.nbrPos h‖ ≤ Real.tanh sepS := by
  sorry

/-- 原稿第 728 行「支撑 $v$ 与 $cf$ 的空球在该模型中为过原点的欧氏球，其直径向量 $w$ 满足 $|w|\le p_0$、$w\cdot f=c$
及 $w\cdot e\le b$（因 $be$ 不在球内）」。用到的给定：`GeomStandard.poincare_ball`，以及 `SupportBalls`。 -/
theorem support_diameter (std : GeomStandard D) (hsb : D.SupportBalls)
    (v : D.NetPt) (h₁ h₂ : D.Nbr v) (hne : h₁ ≠ h₂) (hle : ‖D.nbrPos h₁‖ ≤ ‖D.nbrPos h₂‖) :
    ∃ w : EuclideanSpace ℝ (Fin 3), ‖w‖ ≤ Real.tanh sepS ∧
      inner ℝ w (‖D.nbrPos h₂‖⁻¹ • D.nbrPos h₂) = ‖D.nbrPos h₂‖ ∧
      inner ℝ w (‖D.nbrPos h₁‖⁻¹ • D.nbrPos h₁) ≤ ‖D.nbrPos h₁‖ := by
  sorry

/-- 原稿第 720、734、736 行：不同商流形网点间距至少为 $s$；距离小于 $s$ 的邻点对形如 $w,gw$，距离至少为 $\ell(g)\ge L$。
所以任意两个不同邻点的距离至少为 $L$。用到的给定：`NetSeparated`、`Systole`、`ShortCyclic`，以及 `GeomStandard.trans_disp`。 -/
theorem nbr_dist_ge (std : GeomStandard D) (hsep : D.NetSeparated) (hsys : D.Systole) (hcyc : D.ShortCyclic)
    (v : D.NetPt) (h₁ h₂ : D.Nbr v) (hne : h₁ ≠ h₂) : lenL ≤ D.nbrDist h₁ h₂ := by
  sorry

/-- 原稿第 736 行「这样的点对必同属一轨道……每个非平凡连通分量必为连续轨道链 $w,gw,\ldots,g^qw$」：
例外图是森林，边数等于各分量点数减一之和，每个分量至少一点。 -/
theorem chain_structure (std : GeomStandard D) (hsep : D.NetSeparated) (hsys : D.Systole) (hcyc : D.ShortCyclic)
    (v : D.NetPt) : D.excEdgeCount v = ∑ i, (D.chainSize v i - 1) ∧ ∑ i, D.chainSize v i = D.kv v ∧
      ∀ i, 1 ≤ D.chainSize v i := by
  sorry

/-- 原稿第 736 至 742 行「相隔 $j$ 步的两点距离至少为 $|j|L$……$8L\le\ldots\le4s=8L$，等号迫使……矛盾」：
$q+1$ 点链满足 $qL<4s$。用到的给定同 `nbr_dist_ge`。 -/
theorem chain_length (std : GeomStandard D) (hsep : D.NetSeparated) (hsys : D.Systole) (hcyc : D.ShortCyclic)
    (v : D.NetPt) (i : Fin (D.chainCount v)) : ((D.chainSize v i : ℝ) - 1) * lenL < 4 * sepS := by
  sorry

/-- 原稿第 720 行「任一抛物元在高度不超过 $1$ 的网点处位移亦至少为 $s$（因 $W\ge a$）……在 $v$ 处位移小于 $s$ 的覆盖变换彼此交换，
若非平凡则必属同一双曲轴的循环稳定子；又所有闭测地线长不小于 $L=s/2$，故此类非平凡元至多为本原元 $g$ 与 $g^{-1}$」。
用到的给定：`ShortCommuteP`（作者断言的交换性，由 `margulis_0292` 推出）、`Systole`、`GeomStandard.para_disp`。 -/
theorem short_elements (std : GeomStandard D) (hcomm : ShortCommuteP D sepS) (hsys : D.Systole)
    (hw : latA ≤ D.waist) : D.ShortCyclic := by
  sorry

end KnotData

end LinearVolumeBound
