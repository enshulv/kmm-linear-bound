module

public import LinearVolumeBound.Section5Interior

/-!
# 第 5 节：命题 5.1(1) 的边界、根的表、Taylor 余项与 $C_*$（原稿第 48、362、385 至 392、577 行：最大值骨架、四条边界、根的表与 Taylor 余项、$C_*$ 与 $Z_*$）
-/

@[expose] public section

namespace LinearVolumeBound

open Real Set Polynomial

/-! ### 命题 5.1(1) 的证明：四条边界（第 385 行） -/

/-- $J(t)=-\Lambda(t)+ut$（第 385 行）。 -/
noncomputable def JFn (t : ℝ) : ℝ :=
  -lobachevsky t + uConst * t

/-- $\beta=\arcsin(1/(2a))$（第 385 行）。 -/
noncomputable def betaConst : ℝ :=
  Real.arcsin (1 / (2 * aConst))

/-- $M=J(\pi-\beta)$（第 385 行）。 -/
noncomputable def MConst : ℝ :=
  JFn (π - betaConst)

/-- 锚点：$J(\pi/2)=\pi u/2\approx0.304734$。 -/
theorem JFn_pi_div_two : 3047 / 10000 < JFn (π / 2) ∧ JFn (π / 2) < 3048 / 10000 := by
  sorry

/-- 锚点：$J(\pi/6)=-\Lambda(\pi/6)+\pi u/6\approx-0.405893$。$\Lambda(t)$ 的系数由此钉住（理由同 `GFn_pi_div_six`）。 -/
theorem JFn_pi_div_six : -4059 / 10000 < JFn (π / 6) ∧ JFn (π / 6) < -4058 / 10000 := by
  sorry

/-- 第 385 行：「$J'(t)=\log(2\sin t)+u$」，$0<t<\pi$。 -/
theorem hasDerivAt_JFn {t : ℝ} (h0 : 0 < t) (h1 : t < π) :
    HasDerivAt JFn (Real.log (2 * Real.sin t) + uConst) t := by
  sorry

/-- 第 385 行：「$\max_{[0,\pi]}J=M:=J(\pi-\beta)=\Lambda(\beta)+u(\pi-\beta)\ge\pi u$」。 -/
theorem JFn_le_MConst :
    (∀ t ∈ Icc 0 π, JFn t ≤ MConst) ∧
      MConst = lobachevsky betaConst + uConst * (π - betaConst) ∧ π * uConst ≤ MConst := by
  sorry

/-- 第 385 行：四边表达式 $G(\pi,t)=4J(t)$、$G(0,t)=4J(t)-3\pi u$、$G(s,\pi)=3J(s)+\pi u$、$G(s,0)=3J(s)-3\pi u$。 -/
theorem GFn_edges (s t : ℝ) :
    GFn π t = 4 * JFn t ∧ GFn 0 t = 4 * JFn t - 3 * π * uConst ∧
      GFn s π = 3 * JFn s + π * uConst ∧ GFn s 0 = 3 * JFn s - 3 * π * uConst := by
  sorry

/-- 第 385 行：「统一受控于 $4M$」。 -/
theorem GFn_edges_le {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π) :
    GFn π t ≤ 4 * MConst ∧ GFn 0 t ≤ 4 * MConst ∧ GFn s π ≤ 4 * MConst ∧ GFn s 0 ≤ 4 * MConst := by
  sorry

/-! ### 命题 5.1(1) 的证明：根的表与 Taylor 余项（第 387 至 392 行） -/

/-- 表第一行：$Z\in(0.38637,0.38639)$ 时 $s_0\in(0.159,0.161)$、$t_0\in(0.098,0.100)$；$Z$ 是根时
$-2.8<G(s_0,t_0)<-2.6$。 -/
theorem quartic_table_row_one {Z : ℝ} (hZ : Z ∈ Ioo (38637 / 100000 : ℝ) (38639 / 100000)) :
    s0Of Z ∈ Ioo (159 / 1000 : ℝ) (161 / 1000) ∧ t0Of Z ∈ Ioo (98 / 1000 : ℝ) (100 / 1000) ∧
      (quarticZ Z = 0 → -28 / 10 < GFn (s0Of Z) (t0Of Z) ∧ GFn (s0Of Z) (t0Of Z) < -26 / 10) := by
  sorry

/-- 表第二行的区间：$Z\in(1.79172,1.79174)$ 时 $s_0\in(0.829,0.831)$、$t_0\in(1.727,1.729)$。 -/
theorem quartic_table_row_two {Z : ℝ} (hZ : Z ∈ Ioo (179172 / 100000 : ℝ) (179174 / 100000)) :
    s0Of Z ∈ Ioo (829 / 1000 : ℝ) (831 / 1000) ∧ t0Of Z ∈ Ioo (1727 / 1000 : ℝ) (1729 / 1000) := by
  sorry

/-- 见证：表第二行的根给出的点满足驻点谓词，说明本节驻点前提可满足。
区间 $(1.79172,1.79174)$ 里的四次式根 $Z$ 给出 $(s_0(Z),t_0(Z))$。 -/
theorem root_isInteriorStationaryG {Z : ℝ} (hZ : Z ∈ Ioo (179172 / 100000 : ℝ) (179174 / 100000))
    (hq : quarticZ Z = 0) :
    IsInteriorStationaryG (s0Of Z) (t0Of Z) := by
  sorry

/-- 表第二行的函数值：$4<G(0.830,1.728)<4.13060$（真值约 $4.1305707$）。 -/
theorem GFn_rational_point_bounds :
    4 < GFn (830 / 1000) (1728 / 1000) ∧ GFn (830 / 1000) (1728 / 1000) < 413060 / 100000 := by
  sorry

/-- 原稿第 390 行表中为 $4<G$；此处在同一点补更精确的下界，原稿第 392、577 行的 $C_*>4.13$ 由它推出。
真值约 $4.1305707$，余量约 $5.7\times10^{-4}$。 -/
theorem GFn_rational_point_gt_413 : 413 / 100 < GFn (830 / 1000) (1728 / 1000) := by
  sorry

/-- 由 `GFn_rational_point_gt_413` 与「$C_*$ 不小于 $G$ 在 $[0,\pi]^2$ 内任一点的值」推出 $C_*>4.13$。
`cStar_gt` 的证明走这条路。 -/
theorem cStar_gt_of_GFn_rational_point
    (hpt : 413 / 100 < GFn (830 / 1000) (1728 / 1000))
    (hmax : ∀ s ∈ Icc 0 π, ∀ t ∈ Icc 0 π, GFn s t ≤ cStar) :
    413 / 100 < cStar := by
  sorry

/-- 第 392 行：「在表内矩形中 $\lvert\cot s\rvert,\lvert\cot t\rvert,\lvert\cot(s+t)\rvert<2$」。 -/
theorem abs_cot_lt_two_of_mem {s t : ℝ} (hs : s ∈ Ioo (829 / 1000 : ℝ) (831 / 1000))
    (ht : t ∈ Ioo (1727 / 1000 : ℝ) (1729 / 1000)) :
    |Real.cot s| < 2 ∧ |Real.cot t| < 2 ∧ |Real.cot (s + t)| < 2 := by
  sorry

/-- $G_{ss}=-3\cot s+6\cot(s+t)$：`hasDerivAt_GFn_fst` 的导数式再对 $s$ 求导。 -/
theorem hasDerivAt_GFn_ss {s t : ℝ} (hs : Real.sin s ≠ 0) (hst : Real.sin (s + t) ≠ 0) :
    HasDerivAt
      (fun s' => -3 * Real.log |2 * Real.sin s'| + 6 * Real.log |2 * Real.sin (s' + t)| + 3 * uConst)
      (-3 * Real.cot s + 6 * Real.cot (s + t)) s := by
  sorry

/-- $G_{tt}=-2\cot t+6\cot(s+t)$。 -/
theorem hasDerivAt_GFn_tt {s t : ℝ} (ht : Real.sin t ≠ 0) (hst : Real.sin (s + t) ≠ 0) :
    HasDerivAt
      (fun t' => -2 * Real.log |2 * Real.sin t'| + 6 * Real.log |2 * Real.sin (s + t')| + 4 * uConst)
      (-2 * Real.cot t + 6 * Real.cot (s + t)) t := by
  sorry

/-- $G_{st}=6\cot(s+t)$：$\partial_sG$ 对 $t$ 求导。 -/
theorem hasDerivAt_GFn_st {s t : ℝ} (hst : Real.sin (s + t) ≠ 0) :
    HasDerivAt
      (fun t' => -3 * Real.log |2 * Real.sin s| + 6 * Real.log |2 * Real.sin (s + t')| + 3 * uConst)
      (6 * Real.cot (s + t)) t := by
  sorry

/-- 第 392 行：「故 $\lvert G_{ss}\rvert\le18$、$\lvert G_{tt}\rvert\le16$、$\lvert G_{st}\rvert\le12$」。 -/
theorem GFn_second_partials_le {s t : ℝ} (hs : s ∈ Ioo (829 / 1000 : ℝ) (831 / 1000))
    (ht : t ∈ Ioo (1727 / 1000 : ℝ) (1729 / 1000)) :
    |-3 * Real.cot s + 6 * Real.cot (s + t)| ≤ 18 ∧ |-2 * Real.cot t + 6 * Real.cot (s + t)| ≤ 16 ∧
      |6 * Real.cot (s + t)| ≤ 12 := by
  sorry

/-- 第 392 行：「从驻点作二阶 Taylor 展开，一阶项为零，二阶余项模长不超过 $(18+24+16)\cdot10^{-6}/2=29\cdot10^{-6}$」。
驻点 $(s,t)$ 取在表第二行的矩形内；一阶项为零由驻点给出，二阶项由 `GFn_second_partials_le` 的界给出。 -/
theorem GFn_taylor_row_two {s t : ℝ} (hs : s ∈ Ioo (829 / 1000 : ℝ) (831 / 1000))
    (ht : t ∈ Ioo (1727 / 1000 : ℝ) (1729 / 1000)) (hst : IsInteriorStationaryG s t) :
    |GFn (830 / 1000) (1728 / 1000) - GFn s t| ≤ 29 / 1000000 := by
  sorry

/-- 第 392 行：「从而 $G(s_0,t_0)<4.130629<g_*$，其补角值亦低于 $g_*$」。陈述对表第二行矩形内的内部驻点 $(s,t)$ 给出；
用于 $(s_0(Z),t_0(Z))$ 时，驻点性由 `root_isInteriorStationaryG` 给出。 -/
theorem GFn_row_two_lt {s t : ℝ} (hs : s ∈ Ioo (829 / 1000 : ℝ) (831 / 1000))
    (ht : t ∈ Ioo (1727 / 1000 : ℝ) (1729 / 1000)) (hst : IsInteriorStationaryG s t) :
    GFn s t < 4130629 / 1000000 ∧ (4130629 / 1000000 : ℝ) < gStar ∧
      π * uConst - GFn s t < gStar := by
  sorry

/-- 第 392 行：「第一行两候选值及边界上界 $4M$（其中 $M<1.027$）均严格小于 $g_*$」。 -/
theorem row_one_and_edges_lt {Z : ℝ} (hZ : Z ∈ Ioo (38637 / 100000 : ℝ) (38639 / 100000))
    (hq : quarticZ Z = 0) :
    GFn (s0Of Z) (t0Of Z) < gStar ∧ π * uConst - GFn (s0Of Z) (t0Of Z) < gStar ∧
      MConst < 1027 / 1000 ∧ 4 * MConst < gStar := by
  sorry

/-- 常规补全：$G$ 在紧集 $[0,\pi]^2$ 上取到最大值（第 48 行的「max」）。 -/
theorem exists_isMaxOn_GFn :
    ∃ s ∈ Icc 0 π, ∃ t ∈ Icc 0 π, ∀ s' ∈ Icc 0 π, ∀ t' ∈ Icc 0 π, GFn s' t' ≤ GFn s t := by
  sorry

/-- 命题 5.1(1) 证明的骨架：最大点在边界上，或是内部驻点（直线 $s+t=\pi$ 由第 362 行排除）。 -/
theorem isMaxOn_GFn_cases {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π)
    (hmax : ∀ s' ∈ Icc 0 π, ∀ t' ∈ Icc 0 π, GFn s' t' ≤ GFn s t) :
    s = 0 ∨ s = π ∨ t = 0 ∨ t = π ∨ IsInteriorStationaryG s t := by
  sorry

/-- $Z_*$：四次方程的较大正根（第 577 行）。写成正根集的上确界。 -/
noncomputable def zStar : ℝ :=
  sSup {Z : ℝ | 0 < Z ∧ quarticZ Z = 0}

/-- $s_*=s_0(Z_*)$（第 577 行）。 -/
noncomputable def sStar : ℝ := s0Of zStar

/-- $t_*=t_0(Z_*)$（第 577 行）。 -/
noncomputable def tStar : ℝ := t0Of zStar

/-- 锚点：$Z_*\in(1.79172,1.79174)$，且是根（真值约 $1.7917302$）。 -/
theorem zStar_mem : zStar ∈ Ioo (179172 / 100000 : ℝ) (179174 / 100000) ∧ quarticZ zStar = 0 := by
  sorry

/-- 锚点：$s_*\in(0.829,0.831)$、$t_*\in(1.727,1.729)$（真值约 $0.8299333$、$1.7277907$）。 -/
theorem sStar_tStar_mem :
    sStar ∈ Ioo (829 / 1000 : ℝ) (831 / 1000) ∧ tStar ∈ Ioo (1727 / 1000 : ℝ) (1729 / 1000) := by
  sorry

/-- 见证：$(s_*,t_*)$ 满足 `IsInteriorStationaryG`（前提可满足）。 -/
theorem isInteriorStationaryG_sStar_tStar : IsInteriorStationaryG sStar tStar := by
  sorry

/-- 第 392 行「结合后文 $C_*>4.13$」与第 460、577 行所用的 $C_*>4.13$（真值约 $4.130571$）。
原稿没有给出这条的推导：第 392 行引「后文」，第 577 行称「第 5 节已证」，第 5 节的表只给 $G(0.830,1.728)>4$。补法见 `GFn_rational_point_gt_413` 与 `cStar_gt_of_GFn_rational_point`。 -/
theorem cStar_gt : 413 / 100 < cStar := by
  sorry

/-- 第 392 行：「可见较大正根对应 $G$ 在 $[0,\pi]^2$ 上的唯一全局最大点」；第 577 行：「第 5 节已证 $C_*=G(s_*,t_*)$」。 -/
theorem cStar_eq :
    sStar ∈ Icc 0 π ∧ tStar ∈ Icc 0 π ∧ cStar = GFn sStar tStar ∧
      ∀ s ∈ Icc 0 π, ∀ t ∈ Icc 0 π, GFn s t ≤ cStar := by
  sorry

/-- 第 392 行的「唯一」：取到 $C_*$ 的点只有 $(s_*,t_*)$。 -/
theorem eq_sStar_tStar_of_GFn_eq {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π)
    (h : GFn s t = cStar) : s = sStar ∧ t = tStar := by
  sorry

/-- 第 577 行：「$4.13<C_*<4.130682$」的上界；由 `GFn_row_two_lt` 的 $4.130629$ 可得。 -/
theorem cStar_lt : cStar < 4130682 / 1000000 := by
  sorry

/-- 第 435 行用到的 $C_*<g_*$。 -/
theorem cStar_lt_gStar : cStar < gStar := by
  sorry

end LinearVolumeBound
