module

public import LinearVolumeBound.Section3Strong
public import LinearVolumeBound.Section6Lemma

/-!
# 第 7 节末：完成命题 3.1 向 $C_*$ 的加强（原稿第 573 至 581 行）

把第 4 至 7 节的结论汇总成第 3 节加强分支的三类实函数上界（`ThreeRealBounds ε cStar`，第 259 至 262 行），
再由 `sixjAbs_le_of_three_bounds` 得到加强后的命题 3.1：$|\{6j\}_q|\le C_ar^{b_a}e^{C_*/h}$。

陈述按原稿顺序：

1. 第 575 行：紧参数空间；$E_\rho$ 连续（`continuousOn_eRho`）；精确 $0$-端角（`lemma_6_1`）与精确 $\pi$-端角的界；
   由紧性与连续性得到与 $r$ 无关的 $\epsilon$。
2. 第 577 行：$Z_*$、$s_*$、$t_*$、$C_*=G(s_*,t_*)$ 与 $4.13<C_*<4.130682$；三类估计逐一对上 $C_*$。
3. 第 579 至 581 行：加强后的命题 3.1。

第 583 行（代入命题 2.1）要用纽结数据，放在 `MainTheorem.lean`。

## 三类估计与原稿出处

`ThreeRealBounds ε cc` 的三个分量（`Section3Strong.lean`）：

1. $S\ne3\pi$ 时 $\Phi\le c$：命题 4.1 前半（$S/\pi\in\{0,1,2,5,6,7,8\}$，或 $S=4\pi$ 且八角都不超过 $5\pi/6$）给出
   $<41/10$；$S=4\pi$ 含大角分支由命题 5.1(3) 的证明加强到 $\le C_*$（第 577 行「中央区间由 $G\le C_*$ 控制，外侧三界
   均小于 $4.13$」），再照第 439 行逐列平均。
2. $S=3\pi$ 时 $E_{e^{-6}}\le c$：命题 4.1 后半给出 $<41/10$。
3. $S=3\pi$、某角距 $0$ 或 $\pi$ 不超过 $2\epsilon$、$0\le\rho\le1$ 时 $E_\rho\le c$：第 575 行的 $\epsilon$。

## Lean 的约定值

- `tsum` 对不可和级数取 $0$：`eRho` 里的 $\Lambda_\rho$ 只在 $\rho\in[0,1]$ 上使用，级数由 $\sum1/(2n^2)$ 控制。
- `NearEdge (2 * ε)` 在 $\epsilon$ 很大时对一切配置成立；第 575 行的陈述是「存在 $\epsilon>0$」，取小的 $\epsilon$ 时
  条件不是空的（见证 `nearEdge_threePi_witness`）。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Set

/-! ### 第 575 行：端角邻域的 $\epsilon$

原文：「八个角与 $\rho\in[0,1]$ 在约束 $S=3\pi$ 下构成紧参数空间，因 $\Lambda_\rho$ 的级数一致受控于 $1/(2n^2)$，
$E_\rho$ 在其上连续。第 6 节已证精确的 $0$-端角配置满足 $\sup E_\rho<C_*$，精确的 $\pi$-端角配置满足
$E_\rho<41/10<C_*$。由紧性与连续性，存在与 $r$ 无关的 $\epsilon>0$，使得任一角距 $0$ 或 $\pi$ 不超过 $2\epsilon$ 的全部
$S=3\pi$ 配置均满足 $E_\rho<C_*$。在第 3 节先固定此 $\epsilon$ 再令 $r\to\infty$，不改变 $O_a(h\log r)$ 的误差阶。」

「$E_\rho$ 在其上连续」是 `continuousOn_eRho`（`Section6Lemma.lean`），「精确的 $0$-端角配置满足 $\sup E_\rho<C_*$」是
`lemma_6_1`。「先固定此 $\epsilon$ 再令 $r\to\infty$」体现在 `sixjAbs_le_of_three_bounds` 的量词次序：$\epsilon$ 在
$C_a$、$b_a$ 之前给定，$r$ 在其后。 -/

private abbrev ssum_PSet : Set (ℝ × (Fin 4 → ℝ) × (Fin 4 → ℝ)) :=
  {p | p.1 ∈ Icc 0 1 ∧ AnglesIcc p.2.1 p.2.2 ∧ totalAngle p.2.1 p.2.2 = 3 * π}

/-- 第 575 行「八个角与 $\rho\in[0,1]$ 在约束 $S=3\pi$ 下构成紧参数空间」。角取闭区间 $[0,\pi]$（`AnglesIcc`），
与第 6 节的端角配置同一范围。 -/
theorem isCompact_threePi_params :
    IsCompact {p : ℝ × (Fin 4 → ℝ) × (Fin 4 → ℝ) |
      p.1 ∈ Icc 0 1 ∧ AnglesIcc p.2.1 p.2.2 ∧ totalAngle p.2.1 p.2.2 = 3 * π} := by
  have hK0 : IsCompact (Icc (0 : ℝ) 1 ×ˢ ((Set.pi univ fun _ : Fin 4 => Icc (0 : ℝ) π) ×ˢ
      (Set.pi univ fun _ : Fin 4 => Icc (0 : ℝ) π))) :=
    isCompact_Icc.prod ((isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_Icc))
  have c1 : IsClosed {p : ℝ × (Fin 4 → ℝ) × (Fin 4 → ℝ) | p.1 ∈ Icc 0 1} :=
    isClosed_Icc.preimage continuous_fst
  have c2 : IsClosed {p : ℝ × (Fin 4 → ℝ) × (Fin 4 → ℝ) | AnglesIcc p.2.1 p.2.2} := by
    unfold AnglesIcc
    simp only [ofPred_and, ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_Icc.preimage (by fun_prop)).inter
      (isClosed_iInter fun j => isClosed_Icc.preimage (by fun_prop))
  have c3 : IsClosed {p : ℝ × (Fin 4 → ℝ) × (Fin 4 → ℝ) | totalAngle p.2.1 p.2.2 = 3 * π} :=
    isClosed_eq (by unfold totalAngle; fun_prop) continuous_const
  refine hK0.of_isClosed_subset (c1.inter (c2.inter c3)) ?_
  rintro p ⟨h1, h2, -⟩
  exact ⟨h1, fun i _ => h2.1 i, fun j _ => h2.2 j⟩

/-- 第 575 行「$41/10<C_*$」。 -/
theorem forty_one_tenths_lt_cStar : (41 / 10 : ℝ) < cStar := by
  linarith [cStar_gt]

/-- 第 575 行「精确的 $\pi$-端角配置满足 $E_\rho<41/10<C_*$」。 -/
theorem eRho_lt_cStar_of_pi_end {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) {x y : Fin 4 → ℝ} (hxy : AnglesIcc x y)
    (hpi : (∃ i, x i = π) ∨ (∃ j, y j = π)) (hS : totalAngle x y = 3 * π) : eRho ρ x y < cStar := by
  linarith [eRho_lt_of_pi_end hρ.1 hρ.2 hxy hpi hS, cStar_gt]

private noncomputable def ssum_dE (t : ℝ) : ℝ := min t (π - t)

private noncomputable def ssum_gE (p : ℝ × (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ :=
  min (min (min (ssum_dE (p.2.1 0)) (ssum_dE (p.2.1 1))) (min (ssum_dE (p.2.1 2)) (ssum_dE (p.2.1 3))))
    (min (min (ssum_dE (p.2.2 0)) (ssum_dE (p.2.2 1))) (min (ssum_dE (p.2.2 2)) (ssum_dE (p.2.2 3))))

private theorem ssum_continuous_gE : Continuous ssum_gE := by
  unfold ssum_gE ssum_dE
  fun_prop

private theorem ssum_gE_le_x (p : ℝ × (Fin 4 → ℝ) × (Fin 4 → ℝ)) (i : Fin 4) :
    ssum_gE p ≤ ssum_dE (p.2.1 i) := by
  unfold ssum_gE
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    simp only [min_le_iff, le_refl, true_or, or_true]

private theorem ssum_gE_le_y (p : ℝ × (Fin 4 → ℝ) × (Fin 4 → ℝ)) (j : Fin 4) :
    ssum_gE p ≤ ssum_dE (p.2.2 j) := by
  unfold ssum_gE
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    simp only [min_le_iff, le_refl, true_or, or_true]

private theorem ssum_exists_edge_of_gE_le_zero {p : ℝ × (Fin 4 → ℝ) × (Fin 4 → ℝ)} (h : ssum_gE p ≤ 0) :
    (∃ i, ssum_dE (p.2.1 i) ≤ 0) ∨ (∃ j, ssum_dE (p.2.2 j) ≤ 0) := by
  unfold ssum_gE at h
  simp only [min_le_iff] at h
  rcases h with ((h | h) | (h | h)) | ((h | h) | (h | h))
  · exact Or.inl ⟨0, h⟩
  · exact Or.inl ⟨1, h⟩
  · exact Or.inl ⟨2, h⟩
  · exact Or.inl ⟨3, h⟩
  · exact Or.inr ⟨0, h⟩
  · exact Or.inr ⟨1, h⟩
  · exact Or.inr ⟨2, h⟩
  · exact Or.inr ⟨3, h⟩

private theorem ssum_edge_of_dE {t : ℝ} (ht : t ∈ Icc 0 π) (h : ssum_dE t ≤ 0) : t = 0 ∨ t = π := by
  unfold ssum_dE at h
  rcases min_le_iff.1 h with h | h
  · left; linarith [ht.1]
  · right; linarith [ht.2]

/-- 第 575 行「由紧性与连续性，存在与 $r$ 无关的 $\epsilon>0$，使得任一角距 $0$ 或 $\pi$ 不超过 $2\epsilon$ 的全部
$S=3\pi$ 配置均满足 $E_\rho<C_*$」。陈述里没有 $r$，$\epsilon$ 自然与 $r$ 无关。 -/
theorem exists_eps_nearEdge_lt_cStar :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ x y : Fin 4 → ℝ, AnglesIcc x y → totalAngle x y = 3 * π →
      NearEdge (2 * ε) x y → eRho ρ x y < cStar := by
  obtain ⟨c, hcC, hc0⟩ := lemma_6_1
  set A := ssum_PSet ∩ {p | cStar ≤ eRho p.1 p.2.1 p.2.2} with hA
  have hcont : ContinuousOn (fun p : ℝ × (Fin 4 → ℝ) × (Fin 4 → ℝ) => eRho p.1 p.2.1 p.2.2) ssum_PSet :=
    continuousOn_eRho.mono fun q hq => ⟨hq.1, mem_univ _⟩
  have hAc : IsCompact A := by
    have hcl : IsClosed A := hcont.preimage_isClosed_of_isClosed
      isCompact_threePi_params.isClosed isClosed_Ici
    exact isCompact_threePi_params.of_isClosed_subset hcl inter_subset_left
  rcases A.eq_empty_or_nonempty with hE | hne
  · refine ⟨1, one_pos, fun ρ hρ x y hxy hS _ => ?_⟩
    by_contra hc
    push Not at hc
    have : ((ρ, x, y) : ℝ × (Fin 4 → ℝ) × (Fin 4 → ℝ)) ∈ A := ⟨⟨hρ, hxy, hS⟩, hc⟩
    rw [hE] at this
    exact this
  obtain ⟨p₀, hp₀, hmin⟩ := hAc.exists_isMinOn hne ssum_continuous_gE.continuousOn
  have hpos : 0 < ssum_gE p₀ := by
    by_contra hle
    push Not at hle
    obtain ⟨⟨hρ, hxy, hS⟩, hge⟩ := hp₀
    have hlt : eRho p₀.1 p₀.2.1 p₀.2.2 < cStar := by
      rcases ssum_exists_edge_of_gE_le_zero hle with ⟨i, hi⟩ | ⟨j, hj⟩
      · rcases ssum_edge_of_dE (hxy.1 i) hi with h0 | hπ
        · exact (hc0 p₀.1 hρ p₀.2.1 p₀.2.2 hxy hS (Or.inl ⟨i, h0⟩)).trans_lt hcC
        · exact eRho_lt_cStar_of_pi_end hρ hxy (Or.inl ⟨i, hπ⟩) hS
      · rcases ssum_edge_of_dE (hxy.2 j) hj with h0 | hπ
        · exact (hc0 p₀.1 hρ p₀.2.1 p₀.2.2 hxy hS (Or.inr ⟨j, h0⟩)).trans_lt hcC
        · exact eRho_lt_cStar_of_pi_end hρ hxy (Or.inr ⟨j, hπ⟩) hS
    exact absurd hge (not_le.2 hlt)
  refine ⟨ssum_gE p₀ / 4, by positivity, fun ρ hρ x y hxy hS hne' => ?_⟩
  by_contra hc
  push Not at hc
  have hmemA : ((ρ, x, y) : ℝ × (Fin 4 → ℝ) × (Fin 4 → ℝ)) ∈ A := ⟨⟨hρ, hxy, hS⟩, hc⟩
  have h1 := isMinOn_iff.1 hmin _ hmemA
  have h2 : ssum_gE ((ρ, x, y) : ℝ × (Fin 4 → ℝ) × (Fin 4 → ℝ)) ≤ 2 * (ssum_gE p₀ / 4) := by
    rcases hne' with ⟨i, hi | hi⟩ | ⟨j, hj | hj⟩
    · exact (ssum_gE_le_x _ i).trans ((min_le_left _ _).trans hi)
    · refine (ssum_gE_le_x _ i).trans ((min_le_right _ _).trans ?_)
      simp only; linarith
    · exact (ssum_gE_le_y _ j).trans ((min_le_left _ _).trans hj)
    · refine (ssum_gE_le_y _ j).trans ((min_le_right _ _).trans ?_)
      simp only; linarith
  linarith

/-- 见证：对任意 $\epsilon\ge0$，$x\equiv3\pi/4$、$y\equiv0$ 是 $S=3\pi$、某角距 $0$ 不超过 $2\epsilon$ 的约化配置，
`exists_eps_nearEdge_lt_cStar` 与 `eRho_lt_cStar_of_nearEdge` 的前提可满足。 -/
theorem nearEdge_threePi_witness (ε : ℝ) (hε : 0 ≤ ε) :
    Reduced (fun _ => 3 * π / 4) (fun _ => 0) ∧ AnglesIcc (fun _ => 3 * π / 4) (fun _ => 0) ∧
      totalAngle (fun _ => 3 * π / 4) (fun _ => 0) = 3 * π ∧
      NearEdge (2 * ε) (fun _ => 3 * π / 4) (fun _ => 0) := by
  have hπ := Real.pi_pos
  refine ⟨⟨fun _ => ⟨by positivity, by linarith⟩, fun _ => ⟨le_rfl, hπ⟩⟩,
    ⟨fun _ => ⟨by positivity, by linarith⟩, fun _ => ⟨le_rfl, hπ.le⟩⟩, ?_, Or.inr ⟨0, Or.inl (by linarith)⟩⟩
  simp [totalAngle]; ring

/-! ### 第 577 行：$C_*$ 与三类估计的汇总

原文：「记 $Z_*$ 为四次方程 $(1+e^{-2u})Z^4-2Z^3-Z^2-2Z+1=0$（$u=97/500$）的较大正根，
$s_*=\arccos((Z_*^2+1-Z_*)/(2Z_*))$，$t_*=\arccos((Z_*+1-Z_*^2)/(2\sqrt{Z_*}))$，则第 5 节已证 $C_*=G(s_*,t_*)$ 且
$4.13<C_*<4.130682$。逐一汇总第 3 节的三类估计：命题 4.1 给出 $<4.10$；$S=4\pi$ 含大角分支中，中央区间由
$G\le C_*$ 控制，外侧三界均小于 $4.13$；$S=3\pi$ 的端角邻域与高、低径向分支均严格低于 $C_*$。」 -/

/-- 第 577 行「记 $Z_*$ 为……较大正根，$s_*=\ldots$，$t_*=\ldots$，则第 5 节已证 $C_*=G(s_*,t_*)$ 且
$4.13<C_*<4.130682$」。$Z_*$、$s_*$、$t_*$ 的定义见 `zStar`、`sStar`、`tStar`（`Section5Boundary.lean`）；
四次式里的 $1+e^{-2u}$ 在 `quarticZ` 中写作 $1+a^{-2}$，$a=e^u$。 -/
theorem cStar_recap :
    quarticZ zStar = 0 ∧ 0 < zStar ∧
      sStar = Real.arccos ((zStar ^ 2 + 1 - zStar) / (2 * zStar)) ∧
      tStar = Real.arccos ((zStar + 1 - zStar ^ 2) / (2 * Real.sqrt zStar)) ∧
      cStar = GFn sStar tStar ∧ 413 / 100 < cStar ∧ cStar < 4130682 / 1000000 := by
  obtain ⟨hm, hq⟩ := zStar_mem
  exact ⟨hq, lt_trans (by norm_num) hm.1, rfl, rfl, cStar_eq.2.2.1, cStar_gt, cStar_lt⟩

/-- $C_*\ge0$（由 $C_*>4.13$），`sixjAbs_le_of_three_bounds` 的前提 `0 ≤ cc`。 -/
theorem cStar_nonneg : 0 ≤ cStar := by
  linarith [cStar_gt]

/-- 第 577 行「命题 4.1 给出 $<4.10$」，第一类的前半：命题 4.1 的条件下 $\Phi<C_*$。 -/
theorem octaPhi_lt_cStar_of_prop41 {x y : Fin 4 → ℝ} (hxy : Reduced x y) {n : ℕ}
    (hS : totalAngle x y = n * π)
    (hcase : n ∈ ({0, 1, 2, 5, 6, 7, 8} : Finset ℕ) ∨
      (n = 4 ∧ (∀ i, x i ≤ 5 * π / 6) ∧ (∀ j, y j ≤ 5 * π / 6))) :
    octaPhi x y < cStar := by
  linarith [octaPhi_lt_prop41 hxy hS hcase, cStar_gt]

/-- 第 577 行「命题 4.1 给出 $<4.10$」，第二类：水平边上 $E_{e^{-6}}<C_*$（对任意实角）。 -/
theorem eRho_exp_neg_six_lt_cStar (x y : Fin 4 → ℝ) : eRho (Real.exp (-6)) x y < cStar := by
  obtain ⟨h1, h2⟩ := eRho_exp_neg_six_lt x y
  linarith [cStar_gt]

/-- 第 577 行「外侧三界均小于 $4.13$」：命题 5.1(3) 证明里的三个数值界（第 432、437 行）
$4(1.64)-4\pi u$、$3(1.72)+1.19-4\pi u$、$3(1.91)+0.62-4\pi u$ 都小于 $4.13$。 -/
theorem outer_three_lt_413 :
    4 * (164 / 100 : ℝ) - 4 * π * uConst < 413 / 100 ∧
      3 * (172 / 100 : ℝ) + 119 / 100 - 4 * π * uConst < 413 / 100 ∧
      3 * (191 / 100 : ℝ) + 62 / 100 - 4 * π * uConst < 413 / 100 := by
  have hπ : (314 / 100 : ℝ) < π := lt_of_eq_of_lt (by norm_num) Real.pi_gt_d2
  have hu : uConst = 97 / 500 := rfl
  rw [hu]
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- 第 577 行「$S=4\pi$ 含大角分支中，中央区间由 $G\le C_*$ 控制，外侧三界均小于 $4.13$」：命题 5.1(3) 的左端不超过
$C_*$。中央区间 $\pi/3\le t\le5\pi/6$ 用第 435 行的 $3b(s,t)+b(\pi,t)-4\pi u=G(s,t)\le C_*$；其余情形用
`outer_three_lt_413` 与 $4.13<C_*$。 -/
theorem prop51_three_le_cStar {s t z : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π) (hz : z ∈ Icc zConst π) :
    3 * bFn s t + bFn z t - 4 * π * uConst ≤ cStar := by
  have hπ := Real.pi_pos
  have hz0 : zConst = 5 * π / 6 := rfl
  have hzI : z ∈ Icc 0 π := ⟨by rw [hz0] at hz; linarith [hz.1], hz.2⟩
  have hC := cStar_gt
  obtain ⟨o1, o2, o3⟩ := outer_three_lt_413
  have hG : 3 * bFn s t + bFn π t - 4 * π * uConst ≤ cStar := by
    rw [three_bFn_add_bFn_pi]
    exact s5b_GFn_le_cStar s hs t ht
  rcases le_total t (π / 8) with h1 | h1
  · have := b_band_one hs ⟨ht.1, h1⟩
    have := b_band_one hzI ⟨ht.1, h1⟩
    linarith
  rcases le_total t (π / 3) with h2 | h2
  · have hmax := case_low_le_max ⟨h1, h2⟩ hz
    rcases le_total (bFn π t) (bFn zConst t) with hm | hm
    · rw [max_eq_right hm] at hmax
      rcases le_total t (π / 6) with h3 | h3
      · have hb := b_band_two hs ⟨h1, h3⟩
        have hz8 := bFn_z0_antitoneOn ⟨le_rfl, by linarith⟩ ⟨h1, h2⟩ h1
        have := bFn_z0_values.1
        simp only at hz8
        linarith
      · have hb := b_band_three hs ⟨h3, h2⟩
        have hz6 := bFn_z0_antitoneOn ⟨by linarith, by linarith⟩ ⟨h1, h2⟩ h3
        have := bFn_z0_values.2
        simp only at hz6
        linarith
    · rw [max_eq_left hm] at hmax
      linarith
  rcases le_total t (5 * π / 6) with h4 | h4
  · have := case_middle_le ⟨h2, h4⟩ hz
    linarith
  · have := b_band_four hs ⟨h4, ht.2⟩
    have := b_band_four hzI ⟨h4, ht.2⟩
    linarith

private theorem ssum_le_sum_of_three {f : Fin 4 → ℝ} {k : Fin 4} {c : ℝ} (h : ∀ i, 3 * f i + f k ≤ c) :
    ∑ i, f i ≤ c := by
  simp only [Fin.sum_univ_four]
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  fin_cases k <;> simp at h0 h1 h2 h3 ⊢ <;> linarith

/-- 第 577 行接第 439 行：归约配置总角为 $4\pi$、有一角不小于 $z_0$ 时 $\Phi\le C_*$（逐列应用
`prop51_three_le_cStar` 并对四列取平均）。前提可满足见 `octaPhi_lt_gStar_of_large_witness`。 -/
theorem octaPhi_le_cStar_of_large {x y : Fin 4 → ℝ} (hxy : Reduced x y) (hS : totalAngle x y = 4 * π)
    (hlarge : (∃ i, zConst ≤ x i) ∨ (∃ j, zConst ≤ y j)) :
    octaPhi x y ≤ cStar := by
  have hxI : ∀ i, x i ∈ Icc 0 π := fun i => ⟨(hxy.1 i).1, (hxy.1 i).2.le⟩
  have hyI : ∀ j, y j ∈ Icc 0 π := fun j => ⟨(hxy.2 j).1, (hxy.2 j).2.le⟩
  rw [octaPhi_eq_sum_bFn hS]
  have hfin : ∀ F : Fin 4 → Fin 4 → ℝ, (∀ i, ∑ j, F i j ≤ cStar + 4 * π * uConst) →
      1 / 4 * ∑ i, ∑ j, F i j - 4 * π * uConst ≤ cStar := by
    intro F hF
    have := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hF i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    norm_num at this
    linarith
  rcases hlarge with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hkI : x k ∈ Icc zConst π := ⟨hk, (hxI k).2⟩
    have col : ∀ j, ∑ i, bFn (x i) (y j) ≤ cStar + 4 * π * uConst := fun j =>
      ssum_le_sum_of_three (f := fun i => bFn (x i) (y j)) (k := k) fun i => by
        have := prop51_three_le_cStar (hxI i) (hyI j) hkI
        linarith
    rw [Finset.sum_comm]
    exact hfin (fun j i => bFn (x i) (y j)) col
  · have hkI : y k ∈ Icc zConst π := ⟨hk, (hyI k).2⟩
    have row : ∀ i, ∑ j, bFn (x i) (y j) ≤ cStar + 4 * π * uConst := fun i =>
      ssum_le_sum_of_three (f := fun j => bFn (x i) (y j)) (k := k) fun j => by
        have := prop51_three_le_cStar (hyI j) (hxI i) hkI
        rw [s5b_bFn_comm (y j) (x i), s5b_bFn_comm (y k) (x i)] at this
        linarith
    exact hfin (fun i j => bFn (x i) (y j)) row

/-- 第 577 行汇总的第一类（第 260 行「$S\ne3\pi$ 时的 $\Phi=E_1$」）：归约配置总角为 $N\pi$、$N\ne3$ 时 $\Phi\le C_*$。
前提可满足见 `prop41_witness_zero`（$N=0$）。 -/
theorem octaPhi_le_cStar_of_ne_three {x y : Fin 4 → ℝ} (hxy : Reduced x y) {N : ℕ}
    (hS : totalAngle x y = N * π) (hN : N ≠ 3) :
    octaPhi x y ≤ cStar := by
  have hπ := Real.pi_pos
  have hlt : (N : ℝ) * π < 8 * π := by
    rw [← hS]; unfold totalAngle
    simp only [Fin.sum_univ_four]
    linarith [(hxy.1 0).2, (hxy.1 1).2, (hxy.1 2).2, (hxy.1 3).2,
      (hxy.2 0).2, (hxy.2 1).2, (hxy.2 2).2, (hxy.2 3).2]
  have hN8 : N < 8 := by
    have : (N : ℝ) < 8 := lt_of_mul_lt_mul_right hlt hπ.le
    exact_mod_cast this
  by_cases h4 : N = 4
  · subst h4
    by_cases hall : (∀ i, x i ≤ 5 * π / 6) ∧ (∀ j, y j ≤ 5 * π / 6)
    · exact (octaPhi_lt_cStar_of_prop41 hxy hS (Or.inr ⟨rfl, hall⟩)).le
    · refine octaPhi_le_cStar_of_large hxy (by rw [hS]; norm_num) ?_
      rw [not_and_or] at hall
      push Not at hall
      rcases hall with ⟨i, hi⟩ | ⟨j, hj⟩
      · exact Or.inl ⟨i, by unfold zConst; linarith⟩
      · exact Or.inr ⟨j, by unfold zConst; linarith⟩
  · refine (octaPhi_lt_cStar_of_prop41 hxy hS (Or.inl ?_)).le
    interval_cases N <;> simp_all

/-- 第 577 行汇总的第三类（第 262 行）：「$S=3\pi$ 的端角邻域……严格低于 $C_*$」。取第 575 行的 $\epsilon$，约化配置
$S=3\pi$、某角距 $0$ 或 $\pi$ 不超过 $2\epsilon$ 时，$0\le\rho\le1$ 上 $E_\rho<C_*$。 -/
theorem eRho_lt_cStar_of_nearEdge :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y : Fin 4 → ℝ, Reduced x y → totalAngle x y = 3 * π → NearEdge (2 * ε) x y →
      ∀ ρ ∈ Icc (0 : ℝ) 1, eRho ρ x y < cStar := by
  obtain ⟨ε, hε, h⟩ := exists_eps_nearEdge_lt_cStar
  refine ⟨ε, hε, fun x y hxy hS hne ρ hρ => h ρ hρ x y ?_ hS hne⟩
  exact ⟨fun i => ⟨(hxy.1 i).1, (hxy.1 i).2.le⟩, fun j => ⟨(hxy.2 j).1, (hxy.2 j).2.le⟩⟩

/-- 第 577 行「逐一汇总第 3 节的三类估计」：存在 $\epsilon>0$，使三类实函数上界（第 259 至 262 行）都以 $C_*$ 为上界。 -/
theorem threeRealBounds_cStar : ∃ ε : ℝ, 0 < ε ∧ ThreeRealBounds ε cStar := by
  obtain ⟨ε, hε, h3⟩ := eRho_lt_cStar_of_nearEdge
  refine ⟨ε, hε, ?_, ?_, ?_⟩
  · intro x y hxy N hS hN
    exact octaPhi_le_cStar_of_ne_three hxy hS hN
  · intro x y _ _
    exact (eRho_exp_neg_six_lt_cStar x y).le
  · intro x y hxy hS hne ρ hρ
    exact (h3 x y hxy hS hne ρ hρ).le

/-! ### 第 579 至 581 行：加强后的命题 3.1

原文：「因此命题 3.1 可加强为 $|\{6j\}_q|\le C_ar^{b_a}e^{C_*/h}$。」 -/

/-- 第 579 至 581 行：加强后的命题 3.1。对每个 $a\ge1$，存在 $C_a$、$b_a$，对一切与 $a$ 互素的奇数 $r\ge3$ 与容许着色，
$|\{6j\}|\le C_ar^{b_a}e^{C_*/h}$，$h=2\pi a/r$。形状与 `sixjAbs_le`（第 4' 节，常数 $c_{\mathrm{abs}}$）相同。 -/
theorem sixjAbs_le_cStar (a : ℕ) (ha : 1 ≤ a) :
    ∃ Ca ba : ℝ, ∀ r : ℕ, Odd r → 3 ≤ r → Nat.Coprime a r → ∀ c : Fin 6 → ℕ, Admissible r c →
      sixjAbs a r c ≤ Ca * (r : ℝ) ^ ba * Real.exp (cStar / stepH a r) := by
  obtain ⟨ε, hε, hb⟩ := threeRealBounds_cStar
  exact sixjAbs_le_of_three_bounds a ha hε cStar_nonneg hb

/-- 原稿第 157 至 161 行的命题 3.1 原式：存在仅依赖于 $a$ 的常数 $C_a,b_a$，使得每个可容许着色的对称量子 $6j$-符号均满足
$|\{6j\}_q|\le C_a r^{b_a}\exp(4.130682/h)$，$h=2\pi a/r$。

原文：「存在仅依赖于 $a$ 的常数 $C_a,b_a$，使得每个可容许着色的对称量子 $6j$-符号均满足
$|\{6j\}_q|\le C_a r^{b_a}\exp(4.130682/h)$。」

本陈述的对象是式 (3.1) 的 $\lvert\sum_k t_k\rvert$，即 `sixjAbs`（`RacahSum.lean`）。$\lvert\{6j\}_q\rvert$ 与它的联系是原稿第 169 行的 Racah 公式：
文献 [5] 第 3.1 节对 $a=1$ 的陈述是 `Sec3Literature.racah`，原稿第 169 行对 $a=2^k$ 用到的那一步是作者断言 `AuthorAssertions.racah_pow_two`，两者都是前提字段，不在本陈述之内。
$r$ 为奇数、$r\ge3$、与 $a$ 互素，以及 $a\ge1$ 的量词与 `sixjAbs_le_cStar` 相同，来自第 3 节的设定，原稿第 157 行那句本身没有写出。

证明：`sixjAbs_le_cStar` 只给出常数 $C_a$ 的存在，其符号未定，故取 $\max(C_a,0)$，使 $\exp$ 的指数换算不改变不等号方向。
照原稿第 259 行的归结与第 577 行的汇总，第 3 节的三类实函数上界都以 $C_*$ 为界（`threeRealBounds_cStar`），而 $C_*<4.130682$（`cStar_lt`），
$\exp$ 单调且 $h>0$（`s3a_stepH_pos`），由此得到右端的 $4.130682/h$。 -/
theorem proposition_3_1 (a : ℕ) (ha : 1 ≤ a) :
    ∃ Ca ba : ℝ, ∀ r : ℕ, Odd r → 3 ≤ r → Nat.Coprime a r → ∀ c : Fin 6 → ℕ, Admissible r c →
      sixjAbs a r c ≤ Ca * (r : ℝ) ^ ba * Real.exp ((4130682 / 1000000) / stepH a r) := by
  obtain ⟨Ca, ba, hC⟩ := sixjAbs_le_cStar a ha
  refine ⟨max Ca 0, ba, fun r hodd h3 hcop c hadm => ?_⟩
  have hrnn : (0 : ℝ) ≤ (r : ℝ) ^ ba := Real.rpow_nonneg (Nat.cast_nonneg r) ba
  have hh : 0 < stepH a r := s3a_stepH_pos ha h3
  have hexp : Real.exp (cStar / stepH a r) ≤ Real.exp ((4130682 / 1000000) / stepH a r) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right cStar_lt.le hh.le)
  calc sixjAbs a r c ≤ Ca * (r : ℝ) ^ ba * Real.exp (cStar / stepH a r) := hC r hodd h3 hcop c hadm
    _ ≤ max Ca 0 * (r : ℝ) ^ ba * Real.exp (cStar / stepH a r) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left Ca 0) hrnn)
          (Real.exp_nonneg _)
    _ ≤ max Ca 0 * (r : ℝ) ^ ba * Real.exp ((4130682 / 1000000) / stepH a r) :=
        mul_le_mul_of_nonneg_left hexp (mul_nonneg (le_max_right Ca 0) hrnn)

end LinearVolumeBound
