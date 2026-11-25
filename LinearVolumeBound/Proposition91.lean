module

public import LinearVolumeBound.KnotPremises

/-!
# 引理 8.1 与命题 9.1 的拼接（原稿第 591 至 652 行、第 662 至 789 行）

命题 9.1：钻孔后的外部 $P$ 有拓扑理想剖分，四面体数 $T\le\lfloor\frac{103}{2E}(V_K-\frac15)\rfloor$。

本文件的每条定理由两个前提结构（`LiteraturePremises`、`AuthorArgumentsUnverified`）的字段、
`HyperboloidModel.lean` 的模型计算与第 8、9 节已证的数值定理推出。陈述顺序照原稿：
引理 8.1（第 595 至 652 行），第 9 节第一步至第五步（第 674 至 789 行）。

钻孔次数 $j$ 是数据 `drillCount`，所以原稿第 700 行「$j$ 必有限」在本模型里以数据的形式预设；
`drill_count_bound` 陈述的是原稿同一句给出的定量内容 $j\le V_K/(v_3-7/25)$。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Finset Matrix

variable (D : KnotData) (lit : GeomLiterature D) (au : GeomAuthor D)
include lit au

/-! ### 引理 8.1（第 595 至 652 行），对每次钻孔的测地线 -/

/-- 原稿第 599 行：「故两个不交换元素在 $x$ 处的位移不能同时小于 $\log3$。改写回 $X,Y$，得
$\max\{d(Xx,Yx),d(X^{-1}x,Y^{-1}x)\}\ge\log3$」。 -/
theorem margulis_pair {i : ℕ} (hi : i < D.drillCount) (pr : D.LiftPair i) {n : ℕ} (hn : 1 ≤ n) :
    Real.log 3 ≤ max (D.dispBwd pr n) (D.dispFwd pr n) := by
  sorry

/-- 式 (8.1)：「$S^2=A^2+(C\sin p-B\cos p)^2\ge\sinh^2(\frac12\log3)=\frac13$」。 -/
theorem eight_one {i : ℕ} (hi : i < D.drillCount) (pr : D.LiftPair i) {n : ℕ} (hn : 1 ≤ n) :
    1 / 3 ≤ sSq n (D.len i) (D.pairTheta pr) (D.pairR pr) (D.pairP pr) := by
  sorry

/-- 原稿第 613 至 650 行：「先证 $r>r_0$……处处与 (8.1) 矛盾」。 -/
theorem pairR_gt_tubeR0 {i : ℕ} (hi : i < D.drillCount) (pr : D.LiftPair i) : tubeR0 < D.pairR pr := by
  sorry

/-- 原稿第 650 行：「因此最大嵌入管半径 $R\ge r_0$」。 -/
theorem tube_ge_tubeR0 {i : ℕ} (hi : i < D.drillCount) : tubeR0 ≤ D.tube i := by
  sorry

/-- 引理 8.1（原稿第 593、652 行）：长度 $\ell\le L$ 的本原闭测地线的最大嵌入管半径严格大于 $\operatorname{artanh}(1/2)$。
这里对每次钻去的测地线陈述。 -/
theorem lemma_8_1 {i : ℕ} (hi : i < D.drillCount) : tubeR1 < D.tube i := by
  sorry

/-! ### 第一步：钻孔体积与终止性（第 674 至 700 行） -/

/-- 原稿第 674 行：「具有大于 $\operatorname{artanh}(1/2)\approx0.549>0.531$ 的嵌入管半径」。 -/
theorem tube_gt_0531 {i : ℕ} (hi : i < D.drillCount) : 531 / 1000 < D.tube i := by
  sorry

omit lit au in
/-- 原稿第 674、677 行的 $B^{-1}(2\pi\ell)$（「反函数取递减支」）存在：$0\le\ell\le L$ 时递减支上有 $z_0$ 使 $B(z_0)=2\pi\ell$。 -/
theorem inverse_branch_exists {ℓ : ℝ} (h0 : 0 ≤ ℓ) (h1 : ℓ ≤ lenL) :
    ∃ z₀ : ℝ, Real.sqrt (Real.sqrt 5 - 2) ≤ z₀ ∧ z₀ ≤ 1 ∧ hkB z₀ = 2 * π * ℓ := by
  sorry

/-- 原稿第 697 行：「$\Delta V\le\ldots<\frac{7}{25}$」：每次钻孔的体积增量小于 $7/25$。 -/
theorem drill_increment_lt {i : ℕ} (hi : i < D.drillCount) : D.vol (i + 1) - D.vol i < 7 / 25 := by
  sorry

/-- 原稿第 700 行：「经 $j$ 次后……体积至多为 $V_K+7j/25$」；$j\ge1$ 时严格。 -/
theorem vol_drill_le :
    D.vol D.drillCount - D.volK ≤ 7 * D.drillCount / 25 ∧
      (1 ≤ D.drillCount → D.vol D.drillCount - D.volK < 7 * D.drillCount / 25) := by
  sorry

/-- 原稿第 700 行：「而由 Adams [1]，$(j+1)$-尖点双曲流形体积至少为 $(j+1)v_3$（$v_3>7/25$）。故 $j$ 必有限」：
$j\le V_K/(v_3-7/25)$。 -/
theorem drill_count_bound : (D.drillCount : ℝ) ≤ D.volK / (v3 - 7 / 25) := by
  sorry

/-! ### 第二步：尖点与紧部分离网（第 702 至 714 行） -/

/-- 原稿第 704 行：「当至少有 $3$ 个尖点时，$b_1(P)\ge3$」：由 $b_1(M)\ge k$（第 595 行，`b1_ge_cusps`）取 $M=P$ 推出。 -/
theorem b1_ge_three : 3 ≤ D.cusps D.drillCount → 3 ≤ D.KlB1 D.groupP := by
  sorry

/-- 原稿第 704 行：「因 $We^{s/2}$ 在两种情形下分别为 $1$ 与 $16/15\le2/\sqrt3$」：所选腰长扩张 $s/2$ 后仍可同时嵌入。 -/
theorem top_embeds : D.cuspEmbeds (D.waist * Real.exp (sepS / 2)) := by
  sorry

/-- 原稿第 704 行：「所选截面（称顶层）界定的极限球内部不交，且普适覆盖中不同顶层极限球间距至少为 $s$」。 -/
theorem top_sep_holds : D.topSep := by
  sorry

/-- 原稿第 706 行：「$n=\lfloor H/a\rfloor\ge2$……每个尖点商截面含 $3n\ge6$ 个网点」。 -/
theorem top_count_ge_six (c : D.Cusp) : 6 ≤ D.topCount c := by
  sorry

/-- 原稿第 706 至 712 行：「必可在长 $p/2$ 的闭弧内选得……得平面覆盖半径平方满足……$<\frac34a^2$」。 -/
theorem planarCovSq_lt (c : D.Cusp) : D.planarCovSq c < 3 / 4 * latA ^ 2 := by
  sorry

/-- 原稿第 714 行：「在 $z_-,z_+$ 处右端除以 $a^2$ 均为 $37/49>3/4$，由关于 $z'$ 的凹性知」：高度带内平面覆盖半径平方
小于 $2z'\cosh s-z'^2-1$。 -/
theorem planarCovSq_lt_band (c : D.Cusp) {z : ℝ} (h0 : zMinus ≤ z) (h1 : z ≤ zPlus) :
    D.planarCovSq c < 2 * z * Real.cosh sepS - z ^ 2 - 1 := by
  sorry

/-- 原稿第 714 行：网点的 $s$-球覆盖全部有限体积部分。 -/
theorem net_covers_holds : D.netCovers := by
  sorry

/-! ### 第三步：等变 Delaunay 剖分（第 716 至 718 行） -/

/-- 原稿第 716 行：紧胞与非紧胞都有半径不超过 $s$ 的空球。 -/
theorem delaunay_small_holds : D.delaunaySmall := by
  sorry

/-- 原稿第 718 行：「$b_1(P)>0$」：由 `b1_ge_cusps` 与 `cusps_succ` 推出。 -/
theorem b1_pos : 0 < D.KlB1 D.groupP := by
  sorry

/-- 原稿第 718 行：混合剖分的每条有限边落在半径至多 $s$ 的空支撑球上。 -/
theorem support_balls_holds : D.supportBalls := by
  sorry

/-! ### 第四步：核心体积与邻点数上界（第 720 至 758 行） -/

/-- 原稿第 720 行：「因 $s<0.292$，由 [8, 定理 1.5(4)]，在 $v$ 处位移小于 $s$ 的覆盖变换彼此交换」。 -/
theorem short_commute_P : ShortCommute D D.groupP sepS := by
  sorry

/-- 原稿第 720 行：「故此类非平凡元至多为本原元 $g$ 与 $g^{-1}$」。 -/
theorem short_cyclic_holds : D.shortCyclic := by
  sorry

/-- 原稿第 723 行：「对体积元 $\sinh^2x\,dx\,d\omega$ 积分得 $\operatorname{Vol}(D_v\cap B(v,L))\ge\pi[(1+\cosh(2L))\tanh(L/2)-L]=E$」。 -/
theorem core_ge_E (v : D.NetPt) : coreE ≤ D.coreVol v := by
  sorry

/-- 原稿第 726、776 行：顶层网点的核心体积是整球体积 $B(L)=\pi(\sinh(2L)-2L)$。 -/
theorem top_core_eq {v : D.NetPt} (hv : (D.topCusp v).isSome) :
    D.coreVol v = π * (Real.sinh (2 * lenL) - 2 * lenL) := by
  sorry

/-- 原稿第 728 至 731 行：「故后一界恒成立，结合 Poincaré 距离公式有 $\sin\frac\vartheta2\ge\frac{\sinh(d(h_1,h_2)/2)}{\sinh(2s)}$」。 -/
theorem nbr_sin_half_angle_ge {v : D.NetPt} {h₁ h₂ : D.Nbr v} (hne : h₁ ≠ h₂) :
    Real.sinh (D.nbrDist h₁ h₂ / 2) / Real.sinh (2 * sepS) ≤ Real.sin (D.nbrAngle h₁ h₂ / 2) := by
  sorry

/-- 原稿第 734 行：「间距不小于 $s$ 的两邻点对应球冠内部不交」：方向角距至少 $2\alpha$。 -/
theorem nbr_caps_disjoint {v : D.NetPt} {h₁ h₂ : D.Nbr v} (hne : h₁ ≠ h₂) (hd : sepS ≤ D.nbrDist h₁ h₂) :
    2 * Real.arcsin capU ≤ D.nbrAngle h₁ h₂ := by
  sorry

/-- 原稿第 734 行：「对于间距小于 $s$ 的例外点对……其方向角距仍至少为 $2\beta$」。 -/
theorem nbr_caps_exceptional {v : D.NetPt} {h₁ h₂ : D.Nbr v} (hne : h₁ ≠ h₂) :
    2 * Real.arcsin capSinBeta ≤ D.nbrAngle h₁ h₂ := by
  sorry

/-- 原稿第 742 行：「故每条链至多 $8$ 个点」。 -/
theorem chainSize_le_eight (v : D.NetPt) (i : Fin (D.chainCount v)) : D.chainSize v i ≤ 8 := by
  sorry

/-- 原稿第 742 行：「例外边数不超过邻点数 $k_v$ 的 $7/8$」。 -/
theorem excEdges_le (v : D.NetPt) : (D.excEdgeCount v : ℝ) ≤ 7 / 8 * D.kv v := by
  sorry

/-- 原稿第 744 行：「故 $k_v(A-7O/8)\le4\pi$」。 -/
theorem kv_cap_ineq (v : D.NetPt) : (D.kv v : ℝ) * (capArea - 7 * lensArea / 8) ≤ 4 * π := by
  sorry

/-- 原稿第 758 行：「从而对所有有限网点一致有 $k_v\le107$」。 -/
theorem kv_le_107 (v : D.NetPt) : D.kv v ≤ 107 := by
  sorry

/-! ### 第五步：骨架坍缩与体积结算（第 760 至 789 行） -/

/-- 原稿第 763 行：「即 $M=\frac12\sum_vk_v-m+b$」。 -/
theorem mixedTetra_eq :
    (D.mixedTetra : ℝ) = 1 / 2 * ∑ v, (D.kv v : ℝ) - Fintype.card D.NetPt + D.topNum := by
  sorry

/-- 原稿第 771 行：「故真顶点数至多为 $M-2b-(m-b)=\sum_v(k_v/2-2)$」。 -/
theorem trueVerts_le_sum : (D.trueVerts : ℝ) ≤ ∑ v, ((D.kv v : ℝ) / 2 - 2) := by
  sorry

/-- 原稿第 774 行：「故存在拓扑理想剖分满足 $T\le\sum_v(k_v/2-2)$」。 -/
theorem T_le_sum : (D.T : ℝ) ≤ ∑ v, ((D.kv v : ℝ) / 2 - 2) := by
  sorry

/-- 原稿第 776 行：「令密度 $D=103/(2E)$。因 $k_v/2-2\le103/2$ 而每个网点核心体积至少为 $E$，按密度 $D$ 分配核心体积即可支付
全部 $T$ 片四面体」：$T\le\frac{103}{2E}\cdot mE$。 -/
theorem T_le_payment : (D.T : ℝ) ≤ 103 / (2 * coreE) * (Fintype.card D.NetPt * coreE) := by
  sorry

/-- 原稿第 782 行：「有 $1$ 或 $2$ 个尖点时（$W=3a$）有 $Q>11/50$；至少 $3$ 个尖点时（$W=16a/5$）有 $Q>13/50$」：深尖点体积的下界。 -/
theorem deep_vol_gt (c : D.Cusp) :
    (D.cusps D.drillCount ≤ 2 → 11 / 50 < D.deepVol c) ∧ (3 ≤ D.cusps D.drillCount → 13 / 50 < D.deepVol c) := by
  sorry

/-- 原稿第 782 行：「每个尖点至少有 $6$ 个顶层点，计入各点 $>1/300$ 的余量，两种情形下每尖点未用于支付四面体的闲置体积分别大于
$6/25$ 与 $7/25$」：闲置体积 = 深尖点体积 + 该尖点各顶层点的余量 $B(L)-E$。 -/
theorem idle_per_cusp (c : D.Cusp) :
    (D.cusps D.drillCount ≤ 2 →
        6 / 25 < D.deepVol c + D.topCount c * (π * (Real.sinh (2 * lenL) - 2 * lenL) - coreE)) ∧
      (3 ≤ D.cusps D.drillCount →
        7 / 25 < D.deepVol c + D.topCount c * (π * (Real.sinh (2 * lenL) - 2 * lenL) - coreE)) := by
  sorry

/-- 原稿第 782、784 行：核心体积按 $E$ 支付四面体，其余（顶层点余量与深尖点）是闲置体积；两者之和不超过 $P$ 的体积。 -/
theorem volume_budget :
    Fintype.card D.NetPt * coreE +
        ∑ c, (D.deepVol c + D.topCount c * (π * (Real.sinh (2 * lenL) - 2 * lenL) - coreE)) ≤
      D.vol D.drillCount := by
  sorry

/-- 原稿第 784 至 789 行：「结算钻孔总代价（每次 $<7/25$）……三种情形均保留至少 $1/5$ 的原始体积」：$mE<V_K-1/5$。 -/
theorem payment_lt : Fintype.card D.NetPt * coreE < D.volK - 1 / 5 := by
  sorry

/-- 命题 9.1（原稿第 666 至 670、789 行）：「又 $T$ 为整数，故 $T\le\lfloor D(V_K-1/5)\rfloor$」。 -/
theorem proposition_9_1 : (D.T : ℤ) ≤ ⌊103 / (2 * coreE) * (D.volK - 1 / 5)⌋ := by
  sorry

end LinearVolumeBound
