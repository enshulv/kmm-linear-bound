module

public import LinearVolumeBound.CuspBridge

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

/-- 原稿第 728 行「结合 Poincaré 距离公式」：邻点坐标是以 $v$ 为原点的 Poincaré 球坐标（构造 `nbr_pos_coord`），
距离公式（标准事实 `ball_dist`）用于邻点。 -/
theorem poincare_distance (std : GeomStandard D) (con : ConstructionFacts D) (hP : D.hypM D.drillCount)
    (v : D.NetPt) (h₁ h₂ : D.Nbr v) :
    Real.sinh (D.nbrDist h₁ h₂ / 2) =
      ‖D.nbrPos h₁ - D.nbrPos h₂‖ / Real.sqrt ((1 - ‖D.nbrPos h₁‖ ^ 2) * (1 - ‖D.nbrPos h₂‖ ^ 2)) := by
  rw [con.nbr_pos_coord v h₁, con.nbr_pos_coord v h₂]
  exact std.ball_dist hP v h₁ h₂

/-- 原稿第 728 行「$0<b\le c\le p_0:=\tanh s$」：邻点在以 $v$ 为原点的 Poincaré 球模型里的欧氏模在 $(0,\tanh s]$ 内。
用到的给定：`nbr_pos_coord`、`GeomStandard.ball_norm`、`nbr_pos`，以及支撑球 `SupportBalls`（三角不等式 $d(v,h)\le2\rho\le2s$）。 -/
theorem nbr_norm (std : GeomStandard D) (con : ConstructionFacts D) (hP : D.hypM D.drillCount) (hsb : D.SupportBalls)
    (v : D.NetPt) (h : D.Nbr v) : 0 < ‖D.nbrPos h‖ ∧ ‖D.nbrPos h‖ ≤ Real.tanh sepS := by
  sorry

/-- 原稿第 728 行「支撑 $v$ 与 $cf$ 的空球在该模型中为过原点的欧氏球，其直径向量 $w$ 满足 $|w|\le p_0$、$w\cdot f=c$
及 $w\cdot e\le b$（因 $be$ 不在球内）」。用到的给定：`GeomStandard.ball_sphere`（球面方向给 $w\cdot f=c$，球内方向给
$w\cdot e\le b$）、`nbr_pos_coord`、`nbr_mem`（$be$ 是网点提升，不在空球内），以及 `SupportBalls`、`nbr_norm`。 -/
theorem support_diameter (std : GeomStandard D) (con : ConstructionFacts D) (hP : D.hypM D.drillCount)
    (hsb : D.SupportBalls) (v : D.NetPt) (h₁ h₂ : D.Nbr v) (hne : h₁ ≠ h₂) (hle : ‖D.nbrPos h₁‖ ≤ ‖D.nbrPos h₂‖) :
    ∃ w : EuclideanSpace ℝ (Fin 3), ‖w‖ ≤ Real.tanh sepS ∧
      inner ℝ w (‖D.nbrPos h₂‖⁻¹ • D.nbrPos h₂) = ‖D.nbrPos h₂‖ ∧
      inner ℝ w (‖D.nbrPos h₁‖⁻¹ • D.nbrPos h₁) ≤ ‖D.nbrPos h₁‖ := by
  sorry

/-- 原稿第 720、734、736 行：不同商流形网点间距至少为 $s$；距离小于 $s$ 的邻点对形如 $w,gw$，距离至少为 $\ell(g)\ge L$。
所以任意两个不同邻点的距离至少为 $L$。用到的给定：`nbr_mem`、`nbr_inj`、`NetSeparated`、`Systole`、`ShortCyclic`，
以及 `GeomStandard.trans_disp`。 -/
theorem nbr_dist_ge (std : GeomStandard D) (con : ConstructionFacts D) (hP : D.hypM D.drillCount)
    (hsep : D.NetSeparated) (hsys : D.Systole) (hcyc : D.ShortCyclic)
    (v : D.NetPt) (h₁ h₂ : D.Nbr v) (hne : h₁ ≠ h₂) : lenL ≤ D.nbrDist h₁ h₂ := by
  sorry

/-- 原稿第 736 行「这样的点对必同属一轨道……每个非平凡连通分量必为连续轨道链 $w,gw,\ldots,g^qw$」：
例外图是森林，边数等于各分量点数减一之和，每个分量至少一点。用到的给定同 `nbr_dist_ge`（无环：$g^kw=w$ 与
`trans_disp`、`Systole` 矛盾）。 -/
theorem chain_structure (std : GeomStandard D) (con : ConstructionFacts D) (hP : D.hypM D.drillCount)
    (hsep : D.NetSeparated) (hsys : D.Systole) (hcyc : D.ShortCyclic)
    (v : D.NetPt) : D.excEdgeCount v = ∑ i, (D.chainSize v i - 1) ∧ ∑ i, D.chainSize v i = D.kv v ∧
      ∀ i, 1 ≤ D.chainSize v i := by
  sorry

/-- 原稿第 736 至 742 行「因全部邻点均在 $B(v,2s)$ 内，若存在 $9$ 点链 $w,\ldots,g^8w$，则 $8L\le8\ell(g)\le d(w,g^8w)\le
d(w,v)+d(v,g^8w)\le4s=8L$，等号迫使 $w$ 落于 $g$ 轴上且 $v$ 为 $w,g^8w$ 的中点 $g^4w$，与 $g^4w$ 为 $v$ 的邻点矛盾」：
$q+1$ 点链满足 $qL<4s$。用到的给定：`SupportBalls`（邻点在 $B(v,2s)$ 内）、`trans_disp`、`trans_disp_eq`（等号时在轴上）、
`axis_midpoint`（中点唯一）、`nbr_pos`（$v$ 不是邻点），以及 `nbr_dist_ge` 的给定。 -/
theorem chain_length (std : GeomStandard D) (con : ConstructionFacts D) (hP : D.hypM D.drillCount)
    (hsb : D.SupportBalls) (hsep : D.NetSeparated) (hsys : D.Systole) (hcyc : D.ShortCyclic)
    (v : D.NetPt) (i : Fin (D.chainCount v)) : ((D.chainSize v i : ℝ) - 1) * lenL < 4 * sepS := by
  sorry

/-- 原稿第 720 行「任一抛物元在高度不超过 $1$ 的网点处位移亦至少为 $s$（因 $W\ge a$）」。用到的给定：`para_conj`（抛物元共轭到
尖点稳定子，在图卡里是平移 $b$，$|b|\ge W$）、`GeomStandard.para_disp`（$\cosh d=1+|b|^2/(2z^2)$）、`horo_pos`、
`net_height_le_one`（网点高度不超过 $1$）；$1+a^2/2=\cosh s$ 由 $a=2\sinh(s/2)$。 -/
theorem parabolic_disp_ge (std : GeomStandard D) (con : ConstructionFacts D) (hP : D.hypM D.drillCount)
    (hembed : D.cuspEmbeds (D.waist * Real.exp (sepS / 2))) (hw : latA ≤ D.waist) :
    ∀ g : D.ΓP, D.IsParabolic g → g ≠ 1 → ∀ x ∈ D.NetLift, sepS ≤ dist x (g • x) := by
  sorry

/-- 原稿第 720 行「因 $s<0.292$，由 [8, 定理 1.5(4)]，在 $v$ 处位移小于 $s$ 的覆盖变换彼此交换，若非平凡则必属同一双曲轴的
循环稳定子；又所有闭测地线长不小于 $L=s/2$，故此类非平凡元至多为本原元 $g$ 与 $g^{-1}$」。
用到的给定：`ShortCommuteP`（由 `margulis_0292` 推出）、`parabolic_disp_ge`（短元不是抛物元）、`centralizer_cyclic`
（短元都是同一个 $k$ 的幂）、`trans_disp` 与 `Systole`（$|n|\ge2$ 时位移至少 $2L=s$）。 -/
theorem short_elements (std : GeomStandard D) (con : ConstructionFacts D) (hP : D.hypM D.drillCount)
    (hembed : D.cuspEmbeds (D.waist * Real.exp (sepS / 2))) (hcomm : ShortCommuteP D sepS) (hsys : D.Systole)
    (hw : latA ≤ D.waist) : D.ShortCyclic := by
  sorry

end KnotData

end LinearVolumeBound
