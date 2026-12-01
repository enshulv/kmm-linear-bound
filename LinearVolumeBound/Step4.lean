module

public import LinearVolumeBound.CuspBridge

/-!
# 第三批：第 9 节第四步的邻点、例外链与短元素

原稿第 720 至 742 行的作者论证转写成定理。陈述照 `KnotPremises.lean` 里的给定与定义；证明体已填完。
每条定理的注释写原稿行号与它用到的给定。
-/

@[expose] public section

namespace LinearVolumeBound

open Real

namespace KnotData

variable (D : KnotData)

private theorem tanh_mono_s4 {x y : ℝ} (h : x ≤ y) : Real.tanh x ≤ Real.tanh y := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    div_le_div_iff₀ (Real.cosh_pos x) (Real.cosh_pos y)]
  have h1 : 0 ≤ Real.sinh (y - x) := Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr h)
  rw [Real.sinh_sub] at h1
  nlinarith [h1]

private theorem sepS_pos_s4 : 0 < sepS := by
  unfold sepS
  exact Real.log_pos (by norm_num)

private theorem lenL_nonneg_s4 : 0 ≤ lenL := by
  rw [lenL_eq_half_sepS]
  linarith [sepS_pos_s4]

private theorem latA_nonneg_s4 : 0 ≤ latA := by
  unfold latA
  have h := Real.sinh_nonneg_iff.mpr (show 0 ≤ sepS / 2 by linarith [sepS_pos_s4])
  linarith

private theorem cosh_sepS_eq_s4 : Real.cosh sepS = 1 + latA ^ 2 / 2 := by
  have key : Real.cosh (2 * (sepS / 2)) = 1 + (2 * Real.sinh (sepS / 2)) ^ 2 / 2 := by
    rw [Real.cosh_two_mul, Real.cosh_sq]
    ring
  rw [show 2 * (sepS / 2) = sepS by ring] at key
  rw [latA]
  exact key

private theorem netLift_smul_s4 (γ : D.ΓP) {x : D.HPt} (hx : x ∈ D.NetLift) : γ • x ∈ D.NetLift := by
  rw [D.netLift_eq] at hx ⊢
  obtain ⟨v, δ, rfl⟩ := hx
  exact ⟨v, γ * δ, (mul_smul γ δ _).symm⟩

private theorem interior_cuspRegion_nonempty_s4 (std : GeomStandard D) (con : ConstructionFacts D)
    (hP : D.hypM D.drillCount) (c : D.Cusp) : (interior (D.cuspRegion c)).Nonempty := by
  have hzm : zMinus = 25 / 28 := by norm_num [zMinus]
  have hz : 0 < zMinus * Real.exp (-1) := mul_pos (by rw [hzm]; norm_num) (Real.exp_pos _)
  have hopen : IsOpen {x : D.HPt | zMinus * Real.exp (-1) < D.horoHeight c x} := by
    rw [Metric.isOpen_iff]
    intro x hx
    have hxpos := con.horo_pos c x
    have htpos : 0 < Real.log (D.horoHeight c x) - Real.log (zMinus * Real.exp (-1)) := by
      have := Real.log_lt_log hz hx
      linarith
    refine ⟨min 1 (Real.log (D.horoHeight c x) - Real.log (zMinus * Real.exp (-1))),
      lt_min one_pos htpos, fun y hy => ?_⟩
    have hdy : dist y x < min 1 (Real.log (D.horoHeight c x) - Real.log (zMinus * Real.exp (-1))) := hy
    have hdy1 : dist y x < 1 := lt_of_lt_of_le hdy (min_le_left _ _)
    have hdyt : dist y x < Real.log (D.horoHeight c x) - Real.log (zMinus * Real.exp (-1)) :=
      lt_of_lt_of_le hdy (min_le_right _ _)
    have hL := std.horo_lip hP c y x hdy1
    rw [Real.log_div (con.horo_pos c y).ne' hxpos.ne'] at hL
    have hab := abs_le.mp hL
    show zMinus * Real.exp (-1) < D.horoHeight c y
    rw [← Real.log_lt_log_iff hz (con.horo_pos c y)]
    linarith [hab.1, hab.2]
  have hsub : {x : D.HPt | zMinus * Real.exp (-1) < D.horoHeight c x} ⊆ D.cuspRegion c :=
    fun z hz => con.region_mem c z hz
  have hE : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h0 : (0 : ℝ × ℝ) ∈ D.topLattice c := ⟨0, 0, by ext <;> simp⟩
  obtain ⟨y, -, hyTop, -⟩ := (con.top_lattice_lift c 0).mp h0
  have hyH : D.horoHeight c y = 1 := hyTop
  have hyS : y ∈ {x : D.HPt | zMinus * Real.exp (-1) < D.horoHeight c x} := by
    show zMinus * Real.exp (-1) < D.horoHeight c y
    rw [hyH, hzm]
    linarith [Real.exp_pos (-1), hE]
  exact ⟨y, interior_maximal hsub hopen hyS⟩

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
  obtain ⟨c, ρ, hρ, hc1, hc2, -⟩ := hsb v h
  have hpos := con.nbr_pos v h
  have hcd : dist (D.netBase v) c = ρ := by rw [dist_comm]; exact hc1
  have htri := dist_triangle (D.netBase v) c (D.nbrPt h)
  have hd2 : dist (D.netBase v) (D.nbrPt h) / 2 ≤ sepS := by linarith
  rw [con.nbr_pos_coord v h, std.ball_norm hP v h]
  refine ⟨?_, tanh_mono_s4 hd2⟩
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr (half_pos hpos)) (Real.cosh_pos _)

/-- 原稿第 728 行「支撑 $v$ 与 $cf$ 的空球在该模型中为过原点的欧氏球，其直径向量 $w$ 满足 $|w|\le p_0$、$w\cdot f=c$
及 $w\cdot e\le b$（因 $be$ 不在球内）」。用到的给定：`GeomStandard.ball_sphere`（球面方向给 $w\cdot f=c$，球内方向给
$w\cdot e\le b$）、`nbr_pos_coord`、`nbr_mem`（$be$ 是网点提升，不在空球内），以及 `SupportBalls`、`nbr_norm`。 -/
theorem support_diameter (std : GeomStandard D) (con : ConstructionFacts D) (hP : D.hypM D.drillCount)
    (hsb : D.SupportBalls) (v : D.NetPt) (h₁ h₂ : D.Nbr v) (hne : h₁ ≠ h₂) (hle : ‖D.nbrPos h₁‖ ≤ ‖D.nbrPos h₂‖) :
    ∃ w : EuclideanSpace ℝ (Fin 3), ‖w‖ ≤ Real.tanh sepS ∧
      inner ℝ w (‖D.nbrPos h₂‖⁻¹ • D.nbrPos h₂) = ‖D.nbrPos h₂‖ ∧
      inner ℝ w (‖D.nbrPos h₁‖⁻¹ • D.nbrPos h₁) ≤ ‖D.nbrPos h₁‖ := by
  obtain ⟨c, ρ, hρ, hc1, hc2, hmin⟩ := hsb v h₂
  dsimp only at hc1 hc2 hmin
  obtain ⟨w, hw, hiff⟩ := std.ball_sphere hP v c
  have hcs : dist c (D.netBase v) ≤ sepS := by
    rw [hc1]
    exact hρ
  have hX2 := D.nbr_norm std con hP hsb v h₂
  have hX1 := D.nbr_norm std con hP hsb v h₁
  have hmem2 := con.nbr_mem v h₂
  have hmem1 := con.nbr_mem v h₁
  have hd2 : dist c (D.nbrPt h₂) = dist c (D.netBase v) := by rw [hc1, hc2]
  have e2 : ‖D.ballCoord (D.netBase v) (D.nbrPt h₂)‖ ^ 2 =
      inner ℝ (D.ballCoord (D.netBase v) (D.nbrPt h₂)) w := ((hiff _ hmem2).2).mp hd2
  rw [← con.nbr_pos_coord v h₂] at e2
  have hge1 : dist c (D.netBase v) ≤ dist c (D.nbrPt h₁) := by
    rw [hc1]
    exact hmin _ hmem1
  have hle1 : inner ℝ (D.ballCoord (D.netBase v) (D.nbrPt h₁)) w ≤
      ‖D.ballCoord (D.netBase v) (D.nbrPt h₁)‖ ^ 2 := by
    by_contra hcon
    exact not_lt.mpr hge1 ((hiff _ hmem1).1.mpr (not_le.mp hcon))
  rw [← con.nbr_pos_coord v h₁] at hle1
  refine ⟨w, ?_, ?_, ?_⟩
  · rw [hw]
    exact tanh_mono_s4 hcs
  · rw [real_inner_smul_right, real_inner_comm, ← e2, sq]
    have hn := hX2.1
    field_simp
  · rw [real_inner_smul_right, real_inner_comm]
    have hn := hX1.1
    have hmul := mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr (norm_nonneg (D.nbrPos h₁)))
    have hsq : ‖D.nbrPos h₁‖⁻¹ * ‖D.nbrPos h₁‖ ^ 2 = ‖D.nbrPos h₁‖ := by
      field_simp
    linarith

/-- 原稿第 720、734、736 行：不同商流形网点间距至少为 $s$；距离小于 $s$ 的邻点对形如 $w,gw$，距离至少为 $\ell(g)\ge L$。
所以任意两个不同邻点的距离至少为 $L$。用到的给定：`nbr_mem`、`nbr_inj`、`NetSeparated`、`Systole`、`ShortCyclic`，
以及 `GeomStandard.trans_disp`。 -/
theorem nbr_dist_ge (std : GeomStandard D) (con : ConstructionFacts D) (hP : D.hypM D.drillCount)
    (hsep : D.NetSeparated) (hsys : D.Systole) (hcyc : D.ShortCyclic)
    (v : D.NetPt) (h₁ h₂ : D.Nbr v) (hne : h₁ ≠ h₂) : lenL ≤ D.nbrDist h₁ h₂ := by
  have m₁ := con.nbr_mem v h₁
  have m₂ := con.nbr_mem v h₂
  rw [D.netLift_eq] at m₁ m₂
  obtain ⟨w₁, γ₁, e₁⟩ := m₁
  obtain ⟨w₂, γ₂, e₂⟩ := m₂
  by_cases hw : w₁ = w₂
  · subst hw
    have hγ : D.nbrPt h₂ = (γ₂ * γ₁⁻¹) • D.nbrPt h₁ := by
      rw [e₁, e₂, smul_smul, inv_mul_cancel_right]
    have hne' : γ₂ * γ₁⁻¹ ≠ 1 := by
      intro h1
      apply hne
      apply con.nbr_inj v
      show D.nbrPt h₁ = D.nbrPt h₂
      rw [hγ, h1, one_smul]
    have hnd : D.nbrDist h₁ h₂ = dist (D.nbrPt h₁) ((γ₂ * γ₁⁻¹) • D.nbrPt h₁) := by
      unfold KnotData.nbrDist
      rw [hγ]
    rw [hnd]
    by_cases hs : sepS ≤ dist (D.nbrPt h₁) ((γ₂ * γ₁⁻¹) • D.nbrPt h₁)
    · exact le_trans (by linarith [lenL_eq_half_sepS, sepS_pos_s4]) hs
    · have hs' := not_le.mp hs
      obtain ⟨g, hgnz, hgs⟩ := hcyc (D.nbrPt h₁) (con.nbr_mem v h₁)
      have hγs : dist ((γ₂ * γ₁⁻¹) • D.nbrPt h₁) (D.nbrPt h₁) < sepS := by
        rw [dist_comm]
        exact hs'
      rcases hgs (γ₂ * γ₁⁻¹) hne' hγs with hγg | hγg
      · have hg1 : g ≠ 1 := fun h1 => hne' (hγg.trans h1)
        have hgpar := hgnz hg1
        have hT := std.trans_disp hP g hg1 hgpar (D.nbrPt h₁) 1
        have hL := hsys g hg1 hgpar
        rw [hγg]
        simp only [zpow_one, Int.cast_one, abs_one, one_mul] at hT
        linarith
      · have hg1 : g ≠ 1 := by
          intro h1
          apply hne'
          rw [hγg, h1, inv_one]
        have hgpar := hgnz hg1
        have hT := std.trans_disp hP g hg1 hgpar (D.nbrPt h₁) (-1)
        have hL := hsys g hg1 hgpar
        rw [hγg]
        simp only [zpow_neg, zpow_one, Int.cast_neg, Int.cast_one, abs_neg, abs_one, one_mul] at hT
        linarith
  · have key : dist (D.netBase w₁) ((γ₁⁻¹ * γ₂) • D.netBase w₂) =
        dist (γ₁ • D.netBase w₁) (γ₂ • D.netBase w₂) := by
      rw [← dist_smul γ₁ (D.netBase w₁) ((γ₁⁻¹ * γ₂) • D.netBase w₂), smul_smul,
        mul_inv_cancel_left]
    have hd' : D.nbrDist h₁ h₂ = dist (γ₁ • D.netBase w₁) (γ₂ • D.netBase w₂) := by
      unfold KnotData.nbrDist
      rw [e₁, e₂]
    have hsd := hsep w₁ w₂ hw (γ₁⁻¹ * γ₂)
    rw [hd', ← key]
    exact le_trans (by linarith [lenL_eq_half_sepS, sepS_pos_s4]) hsd

private theorem lenL_pos_s4 : 0 < lenL := by
  rw [lenL_eq_half_sepS]
  linarith [sepS_pos_s4]

private theorem zpow_inv_mul_zpow_s4 (g : D.ΓP) (a b : ℤ) : (g ^ a)⁻¹ * g ^ b = g ^ (b - a) := by
  rw [← zpow_neg, ← zpow_add]
  congr 1
  ring

private theorem dist_zpow_s4 (g : D.ΓP) (a b : ℤ) (x : D.HPt) :
    dist ((g ^ a) • x) ((g ^ b) • x) = dist x ((g ^ (b - a)) • x) := by
  rw [← dist_smul (g ^ a)⁻¹ ((g ^ a) • x) ((g ^ b) • x), inv_smul_smul, smul_smul,
    D.zpow_inv_mul_zpow_s4]

private theorem short_shift_s4 (g : D.ΓP) (e : ℤ) (x : D.HPt) :
    dist (g • (g ^ e) • x) ((g ^ e) • x) = dist (g • x) x := by
  have hc : g • (g ^ e) • x = (g ^ e) • g • x := by
    rw [smul_smul, smul_smul, (Commute.self_zpow g e).eq]
  rw [hc, dist_smul]

private theorem two_short_s4 {x : D.HPt} {gx g γ : D.ΓP}
    (hgx : ∀ h : D.ΓP, h ≠ 1 → dist (h • x) x < sepS → h = gx ∨ h = gx⁻¹)
    (hg1 : g ≠ 1) (hg : dist (g • x) x < sepS) (hγ1 : γ ≠ 1) (hγ : dist (γ • x) x < sepS) :
    γ = g ∨ γ = g⁻¹ := by
  rcases hgx g hg1 hg with h1 | h1 <;> rcases hgx γ hγ1 hγ with h2 | h2
  · exact Or.inl (h2.trans h1.symm)
  · exact Or.inr (by rw [h2, h1])
  · exact Or.inr (by rw [h2, h1, inv_inv])
  · exact Or.inl (by rw [h2, h1])

private theorem exc_same_orbit_s4 (con : ConstructionFacts D) (hsep : D.NetSeparated) (v : D.NetPt)
    (u w : D.Nbr v) (hd : dist (D.nbrPt u) (D.nbrPt w) < sepS) :
    ∃ γ : D.ΓP, D.nbrPt w = γ • D.nbrPt u := by
  have m₁ := con.nbr_mem v u
  have m₂ := con.nbr_mem v w
  rw [D.netLift_eq] at m₁ m₂
  obtain ⟨w₁, γ₁, e₁⟩ := m₁
  obtain ⟨w₂, γ₂, e₂⟩ := m₂
  by_cases hw : w₁ = w₂
  · subst hw
    exact ⟨γ₂ * γ₁⁻¹, by rw [e₁, e₂, smul_smul, inv_mul_cancel_right]⟩
  · exfalso
    have key : dist (D.nbrPt u) (D.nbrPt w) = dist (D.netBase w₁) ((γ₁⁻¹ * γ₂) • D.netBase w₂) := by
      rw [e₁, e₂, ← dist_smul γ₁ (D.netBase w₁) ((γ₁⁻¹ * γ₂) • D.netBase w₂), smul_smul,
        mul_inv_cancel_left]
    have hs : sepS ≤ dist (D.netBase w₁) ((γ₁⁻¹ * γ₂) • D.netBase w₂) := hsep w₁ w₂ hw (γ₁⁻¹ * γ₂)
    rw [← key] at hs
    linarith

private theorem exc_adj_gamma_s4 (con : ConstructionFacts D) (hsep : D.NetSeparated) (v : D.NetPt)
    (u w : D.Nbr v) (hadj : (D.excGraph v).Adj u w) :
    ∃ γ : D.ΓP, γ ≠ 1 ∧ D.nbrPt w = γ • D.nbrPt u ∧ dist (γ • D.nbrPt u) (D.nbrPt u) < sepS := by
  rw [D.excGraph_adj_iff] at hadj
  obtain ⟨hne, hd⟩ := hadj
  have hd' : dist (D.nbrPt u) (D.nbrPt w) < sepS := by
    rcases hd with h | h
    · exact h
    · rw [dist_comm]
      exact h
  obtain ⟨γ, hγ⟩ := D.exc_same_orbit_s4 con hsep v u w hd'
  have hγ1 : γ ≠ 1 := by
    rintro rfl
    apply hne
    apply con.nbr_inj v
    show D.nbrPt u = D.nbrPt w
    rw [hγ, one_smul]
  refine ⟨γ, hγ1, hγ, ?_⟩
  rw [← hγ, dist_comm]
  exact hd'

private theorem exc_step_s4 (con : ConstructionFacts D) (hsep : D.NetSeparated) (hcyc : D.ShortCyclic)
    (v : D.NetPt) (r : D.Nbr v) (g : D.ΓP) (hg1 : g ≠ 1)
    (hgs : dist (g • D.nbrPt r) (D.nbrPt r) < sepS) (u w : D.Nbr v) (e : ℤ)
    (hu : D.nbrPt u = (g ^ e) • D.nbrPt r) (hadj : (D.excGraph v).Adj u w) :
    ∃ e' : ℤ, D.nbrPt w = (g ^ e') • D.nbrPt r ∧ |e' - e| = 1 := by
  have hcyc' : ∀ x ∈ D.NetLift, ∃ k : D.ΓP, (k ≠ 1 → ¬ D.IsParabolic k) ∧
      ∀ h : D.ΓP, h ≠ 1 → dist (h • x) x < sepS → h = k ∨ h = k⁻¹ := hcyc
  obtain ⟨γ, hγ1, hγe, hγd⟩ := D.exc_adj_gamma_s4 con hsep v u w hadj
  have hgu : dist (g • D.nbrPt u) (D.nbrPt u) < sepS := by
    rw [hu, D.short_shift_s4]
    exact hgs
  obtain ⟨k, -, hk⟩ := hcyc' (D.nbrPt u) (con.nbr_mem v u)
  have hγk := D.two_short_s4 hk hg1 hgu hγ1 hγd
  rw [hu] at hγe
  rcases hγk with h | h
  · rw [h] at hγe
    refine ⟨e + 1, ?_, by simp⟩
    rw [hγe, smul_smul, (Commute.self_zpow g e).eq, zpow_add_one]
  · rw [h] at hγe
    refine ⟨e - 1, ?_, by simp⟩
    rw [hγe, smul_smul, (Commute.self_zpow g e).inv_left.eq, zpow_sub_one]

private theorem zpow_orbit_inj_s4 (std : GeomStandard D) (hP : D.hypM D.drillCount) (hsys : D.Systole)
    (g : D.ΓP) (hg1 : g ≠ 1) (hgpar : ¬ D.IsParabolic g) (x : D.HPt) (e f : ℤ)
    (h : (g ^ e) • x = (g ^ f) • x) : e = f := by
  have h' : (g ^ (e - f)) • x = x := by
    calc (g ^ (e - f)) • x = ((g ^ f)⁻¹ * g ^ e) • x := by rw [D.zpow_inv_mul_zpow_s4]
      _ = (g ^ f)⁻¹ • (g ^ e) • x := (smul_smul _ _ _).symm
      _ = (g ^ f)⁻¹ • (g ^ f) • x := by rw [h]
      _ = x := inv_smul_smul _ _
  have h0 := std.trans_disp hP g hg1 hgpar x (e - f)
  rw [h', dist_self] at h0
  have hT := lt_of_lt_of_le lenL_pos_s4 (hsys g hg1 hgpar)
  have habs : |((e - f : ℤ) : ℝ)| = 0 := by
    nlinarith [abs_nonneg ((e - f : ℤ) : ℝ)]
  have hz : ((e - f : ℤ) : ℝ) = 0 := abs_eq_zero.mp habs
  have hz' : e - f = 0 := by exact_mod_cast hz
  omega

private theorem rep_orbit_s4 (std : GeomStandard D) (con : ConstructionFacts D) (hP : D.hypM D.drillCount)
    (hsep : D.NetSeparated) (hsys : D.Systole) (hcyc : D.ShortCyclic) (v : D.NetPt) (r : D.Nbr v) :
    ∃ (g : D.ΓP) (f : D.Nbr v → ℤ), (g ≠ 1 → ¬ D.IsParabolic g) ∧
      (∀ u, (D.excGraph v).Reachable r u → D.nbrPt u = (g ^ f u) • D.nbrPt r) ∧
      (∀ u w, (D.excGraph v).Reachable r u → (D.excGraph v).Adj u w → |f w - f u| = 1) := by
  have hcyc' : ∀ x ∈ D.NetLift, ∃ k : D.ΓP, (k ≠ 1 → ¬ D.IsParabolic k) ∧
      ∀ h : D.ΓP, h ≠ 1 → dist (h • x) x < sepS → h = k ∨ h = k⁻¹ := hcyc
  by_cases hnb : ∃ h, (D.excGraph v).Adj r h
  · obtain ⟨h₀, hadj₀⟩ := hnb
    obtain ⟨γ₀, hγ₀1, -, hγ₀d⟩ := D.exc_adj_gamma_s4 con hsep v r h₀ hadj₀
    obtain ⟨g, hgpar, hgk⟩ := hcyc' (D.nbrPt r) (con.nbr_mem v r)
    have hγ₀g := hgk γ₀ hγ₀1 hγ₀d
    have hg1 : g ≠ 1 := by
      rintro rfl
      rcases hγ₀g with h | h
      · exact hγ₀1 h
      · exact hγ₀1 (by rw [h, inv_one])
    have hgd : dist (g • D.nbrPt r) (D.nbrPt r) < sepS := by
      rcases hγ₀g with h | h
      · rw [← h]
        exact hγ₀d
      · have key2 : dist (g • D.nbrPt r) (D.nbrPt r) = dist (g⁻¹ • D.nbrPt r) (D.nbrPt r) := by
          rw [← dist_smul g⁻¹ (g • D.nbrPt r) (D.nbrPt r), inv_smul_smul, dist_comm]
        rw [key2, ← h]
        exact hγ₀d
    have horb : ∀ u, (D.excGraph v).Reachable r u → ∃ e : ℤ, D.nbrPt u = (g ^ e) • D.nbrPt r := by
      rintro u ⟨p⟩
      have key : ∀ (x y : D.Nbr v) (q : (D.excGraph v).Walk x y),
          (∃ e : ℤ, D.nbrPt x = (g ^ e) • D.nbrPt r) → ∃ e : ℤ, D.nbrPt y = (g ^ e) • D.nbrPt r := by
        intro x y q
        induction q with
        | nil => exact id
        | cons hadj q ih =>
          rintro ⟨e, he⟩
          obtain ⟨e', he', -⟩ := D.exc_step_s4 con hsep hcyc v r g hg1 hgd _ _ e he hadj
          exact ih ⟨e', he'⟩
      exact key r u p ⟨0, by simp⟩
    choose! f hf using horb
    refine ⟨g, f, hgpar, hf, ?_⟩
    intro u w hu hadj
    have hwr : (D.excGraph v).Reachable r w := hu.trans hadj.reachable
    obtain ⟨e', he', he'a⟩ := D.exc_step_s4 con hsep hcyc v r g hg1 hgd u w (f u) (hf u hu) hadj
    have heq : f w = e' :=
      D.zpow_orbit_inj_s4 std hP hsys g hg1 (hgpar hg1) (D.nbrPt r) (f w) e'
        ((hf w hwr).symm.trans he')
    rw [heq]
    exact he'a
  · refine ⟨1, fun _ => 0, fun h => absurd rfl h, ?_, ?_⟩
    · intro u hu
      have hr : u = r := by
        obtain ⟨p⟩ := hu
        cases p with
        | nil => rfl
        | cons hadj _ => exact absurd ⟨_, hadj⟩ hnb
      rw [hr]
      simp
    · intro u w hu hadj
      have hr : u = r := by
        obtain ⟨p⟩ := hu
        cases p with
        | nil => rfl
        | cons hadj' _ => exact absurd ⟨_, hadj'⟩ hnb
      exact absurd ⟨w, hr ▸ hadj⟩ hnb

private theorem diam_s4 (std : GeomStandard D) (con : ConstructionFacts D) (hP : D.hypM D.drillCount)
    (hsys : D.Systole) (v : D.NetPt) (r : D.Nbr v) (g : D.ΓP) (f : D.Nbr v → ℤ)
    (hgpar : g ≠ 1 → ¬ D.IsParabolic g)
    (hf : ∀ u, (D.excGraph v).Reachable r u → D.nbrPt u = (g ^ f u) • D.nbrPt r)
    (u w : D.Nbr v) (hu : (D.excGraph v).Reachable r u) (hw : (D.excGraph v).Reachable r w) :
    |((f w - f u : ℤ) : ℝ)| * lenL ≤ dist (D.nbrPt u) (D.nbrPt w) := by
  by_cases hg1 : g = 1
  · subst hg1
    have heq : D.nbrPt u = D.nbrPt w := by
      rw [hf u hu, hf w hw, one_zpow, one_smul, one_zpow, one_smul]
    have huw : u = w := con.nbr_inj v heq
    subst huw
    simp
  · rw [hf u hu, hf w hw, D.dist_zpow_s4]
    have h0 := std.trans_disp hP g hg1 (hgpar hg1) (D.nbrPt r) (f w - f u)
    have hL := hsys g hg1 (hgpar hg1)
    have hk : 0 ≤ |((f w - f u : ℤ) : ℝ)| := abs_nonneg _
    nlinarith

private theorem interval_core_s4 (F : Finset ℤ) (hdiam : ∀ a ∈ F, ∀ b ∈ F, b - a ≤ 8)
    (h9 : 9 ≤ F.card) : ∃ a : ℤ, a ∈ F ∧ a + 4 ∈ F ∧ a + 8 ∈ F := by
  have hne : F.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, haF, hamin⟩ : ∃ a ∈ F, ∀ x ∈ F, a ≤ x :=
    ⟨F.min' hne, F.min'_mem hne, fun x hx => F.min'_le x hx⟩
  obtain ⟨b, hbF, hbmax⟩ : ∃ b ∈ F, ∀ x ∈ F, x ≤ b :=
    ⟨F.max' hne, F.max'_mem hne, fun x hx => F.le_max' x hx⟩
  have hab : b - a ≤ 8 := hdiam a haF b hbF
  have hsub : F ⊆ Finset.Icc a b := fun x hx => Finset.mem_Icc.mpr ⟨hamin x hx, hbmax x hx⟩
  have hcardI : (Finset.Icc a b).card = (b + 1 - a).toNat := Int.card_Icc a b
  have hle : F.card ≤ (Finset.Icc a b).card := Finset.card_le_card hsub
  have hb9 : 9 ≤ b + 1 - a := by omega
  have hba : b = a + 8 := by omega
  have heq : F = Finset.Icc a b := Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨a, haF, ?_, ?_⟩
  · rw [heq, Finset.mem_Icc]
    omega
  · rw [heq, Finset.mem_Icc]
    omega

private theorem midpoint_s4 (std : GeomStandard D) (hP : D.hypM D.drillCount) (hsys : D.Systole)
    (g : D.ΓP) (hg1 : g ≠ 1) (hgpar : ¬ D.IsParabolic g) (x₀ y : D.HPt)
    (hd1 : dist x₀ y ≤ 2 * sepS) (hd2 : dist y ((g ^ (8:ℤ)) • x₀) ≤ 2 * sepS) :
    y = (g ^ (4:ℤ)) • x₀ := by
  have hT : lenL ≤ D.transLen g := hsys g hg1 hgpar
  have hL := lenL_eq_half_sepS
  have habs8 : |((8:ℤ):ℝ)| = 8 := by norm_num
  have habs4 : |((4:ℤ):ℝ)| = 4 := by norm_num
  have htri := dist_triangle x₀ y ((g ^ (8:ℤ)) • x₀)
  have h8 := std.trans_disp hP g hg1 hgpar x₀ 8
  rw [habs8] at h8
  have heq8 : dist x₀ ((g ^ (8:ℤ)) • x₀) = 8 * D.transLen g := by
    linarith
  have hax : D.OnAxis g x₀ :=
    std.trans_disp_eq hP g hg1 hgpar x₀ 8 (by norm_num) (by rw [habs8]; exact heq8)
  have h1 : dist x₀ y = |((4:ℤ):ℝ)| * D.transLen g := by
    rw [habs4]
    linarith
  have h2 : dist y ((g ^ (2 * (4:ℤ))) • x₀) = |((4:ℤ):ℝ)| * D.transLen g := by
    have e8 : (2 * (4:ℤ)) = 8 := by norm_num
    rw [e8, habs4]
    linarith
  exact std.axis_midpoint hP g hg1 hgpar x₀ hax 4 y h1 h2

private theorem hasse_of_abs_s4 {x y : ℤ} (h : |y - x| = 1) : (SimpleGraph.hasse ℤ).Adj x y := by
  rw [SimpleGraph.hasse_adj]
  rcases (abs_eq (zero_le_one : (0 : ℤ) ≤ 1)).mp h with h1 | h1
  · left
    have hy : y = x + 1 := by omega
    rw [hy]
    exact Order.covBy_add_one x
  · right
    have hx : x = y + 1 := by omega
    rw [hx]
    exact Order.covBy_add_one y

private theorem dist_netBase_nbr_s4 (hsb : D.SupportBalls) (v : D.NetPt) (h : D.Nbr v) :
    dist (D.netBase v) (D.nbrPt h) ≤ 2 * sepS := by
  obtain ⟨c, ρ, hρ, hc1, hc2, -⟩ := hsb v h
  have htri := dist_triangle (D.netBase v) c (D.nbrPt h)
  have hcd : dist (D.netBase v) c = ρ := by
    rw [dist_comm]
    exact hc1
  linarith

private theorem comp_tree_s4 (std : GeomStandard D) (con : ConstructionFacts D) (hP : D.hypM D.drillCount)
    (hsep : D.NetSeparated) (hsys : D.Systole) (hcyc : D.ShortCyclic) (v : D.NetPt)
    (c : (D.excGraph v).ConnectedComponent) : c.toSimpleGraph.IsTree := by
  obtain ⟨r, rfl⟩ := c.exists_rep
  obtain ⟨g, f, hgpar, hf, hadj⟩ := D.rep_orbit_s4 std con hP hsep hsys hcyc v r
  have hreach : ∀ u : D.Nbr v, u ∈ ((D.excGraph v).connectedComponentMk r).supp →
      (D.excGraph v).Reachable r u := by
    intro u hu
    exact (SimpleGraph.ConnectedComponent.eq.mp
      ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hu).symm)
  let φ : ((D.excGraph v).connectedComponentMk r).toSimpleGraph →g SimpleGraph.hasse ℤ :=
    { toFun := fun u => f u.1
      map_rel' := by
        intro a b hab
        have hab' : (D.excGraph v).Adj a.1 b.1 := hab
        exact hasse_of_abs_s4 (hadj a.1 b.1 (hreach a.1 a.2) hab') }
  have hinj : Function.Injective φ := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have hab' : f a = f b := hab
    apply Subtype.ext
    apply con.nbr_inj v
    show D.nbrPt a = D.nbrPt b
    rw [hf a (hreach a ha), hf b (hreach b hb), hab']
  have hacyc : ((D.excGraph v).connectedComponentMk r).toSimpleGraph.IsAcyclic :=
    SimpleGraph.IsAcyclic.comap φ hinj (SimpleGraph.isAcyclic_hasse_of_linearOrder ℤ)
  exact ⟨SimpleGraph.ConnectedComponent.connected_toSimpleGraph _, hacyc⟩

private theorem exc_edges_add_comp_s4 (std : GeomStandard D) (con : ConstructionFacts D)
    (hP : D.hypM D.drillCount) (hsep : D.NetSeparated) (hsys : D.Systole) (hcyc : D.ShortCyclic)
    (v : D.NetPt) :
    (D.excGraph v).edgeSet.ncard + Nat.card (D.excGraph v).ConnectedComponent = Nat.card (D.Nbr v) := by
  classical
  have := Fintype.ofFinite (D.excGraph v).ConnectedComponent
  have h1 := SimpleGraph.sum_connectedComponent_ncard_edgeSet (D.excGraph v)
  have h2 := SimpleGraph.sum_connectedComponent_ncard_supp (D.excGraph v)
  have h3 : ∀ c : (D.excGraph v).ConnectedComponent,
      c.toSimpleGraph.edgeSet.ncard + 1 = c.supp.ncard := by
    intro c
    have ht := (D.comp_tree_s4 std con hP hsep hsys hcyc v c).ncard_edgeSet_add_one
    exact ht.trans (Nat.card_coe_set_eq c.supp)
  have h4 : ∑ c : (D.excGraph v).ConnectedComponent, (c.toSimpleGraph.edgeSet.ncard + 1) =
      ∑ c : (D.excGraph v).ConnectedComponent, c.supp.ncard :=
    Finset.sum_congr rfl (fun c _ => h3 c)
  rw [Finset.sum_add_distrib, h1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, h2] at h4
  rw [Nat.card_eq_fintype_card (α := (D.excGraph v).ConnectedComponent)]
  exact h4

private theorem exc_edgeCount_eq_s4 (v : D.NetPt) : D.excEdgeCount v = (D.excGraph v).edgeSet.ncard := by
  classical
  have := Fintype.ofFinite (D.excGraph v).edgeSet
  have hfilt : (Finset.univ.filter fun e : D.Nbr v × D.Nbr v => e.1 ≠ e.2 ∧ D.nbrDist e.1 e.2 < sepS).card
      = ∑ a, (D.excGraph v).degree a := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
      Finset.card_filter]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    by_cases hab : a = b
    · subst hab
      simp
    · simp [hab, KnotData.nbrDist, D.excGraph_adj_iff, dist_comm]
  have hdeg := (D.excGraph v).sum_degrees_eq_twice_card_edges
  unfold KnotData.excEdgeCount excEdgeCountOf
  rw [hfilt, hdeg, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]

private theorem comp_card_le_eight_s4 (std : GeomStandard D) (con : ConstructionFacts D)
    (hP : D.hypM D.drillCount) (hsb : D.SupportBalls) (hsep : D.NetSeparated) (hsys : D.Systole)
    (hcyc : D.ShortCyclic) (v : D.NetPt) (r : D.Nbr v) :
    Nat.card {u : D.Nbr v // (D.excGraph v).Reachable r u} ≤ 8 := by
  classical
  obtain ⟨g, f, hgpar, hf, hadj⟩ := D.rep_orbit_s4 std con hP hsep hsys hcyc v r
  set S : Finset (D.Nbr v) := Finset.univ.filter fun u => (D.excGraph v).Reachable r u with hS
  have hcardS : Nat.card {u : D.Nbr v // (D.excGraph v).Reachable r u} = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcardS]
  have hmemS : ∀ u, u ∈ S ↔ (D.excGraph v).Reachable r u := fun u => by
    rw [hS, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ u, h⟩⟩
  have hinj : Set.InjOn f (S : Set (D.Nbr v)) := by
    intro u hu w hw hfuw
    have hu' := (hmemS u).mp hu
    have hw' := (hmemS w).mp hw
    apply con.nbr_inj v
    show D.nbrPt u = D.nbrPt w
    rw [hf u hu', hf w hw', hfuw]
  have hFcard : (S.image f).card = S.card := Finset.card_image_of_injOn hinj
  by_contra hcon
  have h9 : 9 ≤ (S.image f).card := by omega
  have hdiam : ∀ a ∈ S.image f, ∀ b ∈ S.image f, b - a ≤ 8 := by
    intro a ha b hb
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hb
    have hd := D.diam_s4 std con hP hsys v r g f hgpar hf u w ((hmemS u).mp hu) ((hmemS w).mp hw)
    have h4 : dist (D.nbrPt u) (D.nbrPt w) ≤ 4 * sepS := by
      have t1 := dist_triangle (D.nbrPt u) (D.netBase v) (D.nbrPt w)
      have t2 := D.dist_netBase_nbr_s4 hsb v u
      have t3 := D.dist_netBase_nbr_s4 hsb v w
      rw [dist_comm (D.nbrPt u) (D.netBase v)] at t1
      linarith
    have hΔ : |((f w - f u : ℤ) : ℝ)| ≤ 8 := by
      have hL := lenL_eq_half_sepS
      have hs := sepS_pos_s4
      nlinarith
    have hΔ' := (abs_le.mp hΔ).2
    exact_mod_cast hΔ'
  obtain ⟨a, ha, ha4, ha8⟩ := interval_core_s4 (S.image f) hdiam h9
  obtain ⟨u₀, hu₀S, hu₀⟩ := Finset.mem_image.mp ha
  obtain ⟨u₄, hu₄S, hu₄⟩ := Finset.mem_image.mp ha4
  obtain ⟨u₈, hu₈S, hu₈⟩ := Finset.mem_image.mp ha8
  have hR0 := (hmemS u₀).mp hu₀S
  have hR4 := (hmemS u₄).mp hu₄S
  have hR8 := (hmemS u₈).mp hu₈S
  have hx8 : D.nbrPt u₈ = (g ^ (8:ℤ)) • D.nbrPt u₀ := by
    rw [hf u₈ hR8, hu₈, hf u₀ hR0, hu₀, smul_smul, ← zpow_add, add_comm]
  have hx4 : D.nbrPt u₄ = (g ^ (4:ℤ)) • D.nbrPt u₀ := by
    rw [hf u₄ hR4, hu₄, hf u₀ hR0, hu₀, smul_smul, ← zpow_add, add_comm]
  have hg1 : g ≠ 1 := by
    rintro rfl
    have hr : D.nbrPt u₄ = D.nbrPt u₀ := by
      rw [hx4, one_zpow, one_smul]
    have h4eq : u₄ = u₀ := con.nbr_inj v hr
    rw [h4eq] at hu₄
    omega
  have hd1 : dist (D.nbrPt u₀) (D.netBase v) ≤ 2 * sepS := by
    rw [dist_comm]
    exact D.dist_netBase_nbr_s4 hsb v u₀
  have hd2 : dist (D.netBase v) ((g ^ (8:ℤ)) • D.nbrPt u₀) ≤ 2 * sepS := by
    rw [← hx8]
    exact D.dist_netBase_nbr_s4 hsb v u₈
  have hy := D.midpoint_s4 std hP hsys g hg1 (hgpar hg1) (D.nbrPt u₀) (D.netBase v) hd1 hd2
  have hnet : D.netBase v = D.nbrPt u₄ := by
    rw [hy, hx4]
  have hpos := con.nbr_pos v u₄
  rw [← hnet, dist_self] at hpos
  exact lt_irrefl 0 hpos

/-- 原稿第 736 行「这样的点对必同属一轨道……每个非平凡连通分量必为连续轨道链 $w,gw,\ldots,g^qw$」：
例外图是森林，边数等于各分量点数减一之和，每个分量至少一点。用到的给定同 `nbr_dist_ge`（无环：$g^kw=w$ 与
`trans_disp`、`Systole` 矛盾）。 -/
theorem chain_structure (std : GeomStandard D) (con : ConstructionFacts D) (hP : D.hypM D.drillCount)
    (hsep : D.NetSeparated) (hsys : D.Systole) (hcyc : D.ShortCyclic)
    (v : D.NetPt) : D.excEdgeCount v = ∑ i, (D.chainSize v i - 1) ∧ ∑ i, D.chainSize v i = D.kv v ∧
      ∀ i, 1 ≤ D.chainSize v i := by
  classical
  have := Fintype.ofFinite (D.excGraph v).ConnectedComponent
  have hE := D.exc_edges_add_comp_s4 std con hP hsep hsys hcyc v
  have hcount := D.exc_edgeCount_eq_s4 v
  have hsz : ∀ i, D.chainSize v i =
      Nat.card ((Finite.equivFin (D.excGraph v).ConnectedComponent).symm i).supp := fun i => rfl
  have hpos : ∀ i, 1 ≤ D.chainSize v i := by
    intro i
    rw [hsz i]
    have := ((Finite.equivFin (D.excGraph v).ConnectedComponent).symm i).nonempty_supp.to_subtype
    exact Nat.card_pos
  have hsum : ∑ i, D.chainSize v i = ∑ c : (D.excGraph v).ConnectedComponent, Nat.card c.supp := by
    rw [← Equiv.sum_comp (Finite.equivFin (D.excGraph v).ConnectedComponent).symm
      (fun c => Nat.card c.supp)]
    exact Finset.sum_congr rfl (fun i _ => hsz i)
  have h2 := SimpleGraph.sum_connectedComponent_ncard_supp (D.excGraph v)
  have hkv : ∑ i, D.chainSize v i = D.kv v := by
    rw [hsum]
    simp only [Nat.card_coe_set_eq]
    rw [h2, KnotData.kv, Nat.card_eq_fintype_card]
  have hcardFin : Fintype.card (Fin (D.chainCount v)) = Nat.card (D.excGraph v).ConnectedComponent := by
    rw [Fintype.card_fin]
    rfl
  have hdec : ∑ i, (D.chainSize v i - 1) + Fintype.card (Fin (D.chainCount v)) = ∑ i, D.chainSize v i := by
    calc ∑ i, (D.chainSize v i - 1) + Fintype.card (Fin (D.chainCount v))
        = ∑ i, (D.chainSize v i - 1) + ∑ i : Fin (D.chainCount v), 1 := by simp
      _ = ∑ i, ((D.chainSize v i - 1) + 1) := by rw [Finset.sum_add_distrib]
      _ = ∑ i, D.chainSize v i := Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hpos i))
  have hkvV : D.kv v = Nat.card (D.Nbr v) := by
    rw [KnotData.kv, Nat.card_eq_fintype_card]
  refine ⟨?_, hkv, hpos⟩
  rw [hcount]
  omega

/-- 原稿第 736 至 742 行「因全部邻点均在 $B(v,2s)$ 内，若存在 $9$ 点链 $w,\ldots,g^8w$，则 $8L\le8\ell(g)\le d(w,g^8w)\le
d(w,v)+d(v,g^8w)\le4s=8L$，等号迫使 $w$ 落于 $g$ 轴上且 $v$ 为 $w,g^8w$ 的中点 $g^4w$，与 $g^4w$ 为 $v$ 的邻点矛盾」：
$q+1$ 点链满足 $qL<4s$。用到的给定：`SupportBalls`（邻点在 $B(v,2s)$ 内）、`trans_disp`、`trans_disp_eq`（等号时在轴上）、
`axis_midpoint`（中点唯一）、`nbr_pos`（$v$ 不是邻点），以及 `nbr_dist_ge` 的给定。 -/
theorem chain_length (std : GeomStandard D) (con : ConstructionFacts D) (hP : D.hypM D.drillCount)
    (hsb : D.SupportBalls) (hsep : D.NetSeparated) (hsys : D.Systole) (hcyc : D.ShortCyclic)
    (v : D.NetPt) (i : Fin (D.chainCount v)) : ((D.chainSize v i : ℝ) - 1) * lenL < 4 * sepS := by
  classical
  obtain ⟨r, hr⟩ := ((Finite.equivFin (D.excGraph v).ConnectedComponent).symm i).exists_rep
  have hsz : D.chainSize v i = Nat.card {u : D.Nbr v // (D.excGraph v).Reachable r u} := by
    show Nat.card ↥(((Finite.equivFin (D.excGraph v).ConnectedComponent).symm i).supp) = _
    rw [← hr]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro u
    exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).trans
      ⟨fun h => (SimpleGraph.ConnectedComponent.eq.mp h).symm,
        fun h => SimpleGraph.ConnectedComponent.eq.mpr h.symm⟩
  have hle8 := D.comp_card_le_eight_s4 std con hP hsb hsep hsys hcyc v r
  rw [hsz]
  have hm : ((Nat.card {u : D.Nbr v // (D.excGraph v).Reachable r u} : ℕ) : ℝ) ≤ 8 := by
    exact_mod_cast hle8
  have hL := lenL_eq_half_sepS
  nlinarith [sepS_pos_s4, lenL_pos_s4]

/-- 原稿第 720 行「任一抛物元在高度不超过 $1$ 的网点处位移亦至少为 $s$（因 $W\ge a$）」。用到的给定：`para_conj`（抛物元共轭到
尖点稳定子，在图卡里是平移 $b$，$|b|\ge W$）、`GeomStandard.para_disp`（$\cosh d=1+|b|^2/(2z^2)$）、`horo_pos`、
`net_height_le_one`（网点高度不超过 $1$）；$1+a^2/2=\cosh s$ 由 $a=2\sinh(s/2)$。 -/
theorem parabolic_disp_ge (std : GeomStandard D) (con : ConstructionFacts D) (hP : D.hypM D.drillCount)
    (hembed : D.cuspEmbeds (D.waist * Real.exp (sepS / 2))) (hw : latA ≤ D.waist) :
    ∀ g : D.ΓP, D.IsParabolic g → g ≠ 1 → ∀ x ∈ D.NetLift, sepS ≤ dist x (g • x) := by
  intro g hg hg1 x hx
  obtain ⟨c, γ, b, hb, -, hconj⟩ := con.para_conj g hg hg1
  have hint := interior_cuspRegion_nonempty_s4 D std con hP c
  have hy : γ⁻¹ • x ∈ D.NetLift := D.netLift_smul_s4 γ⁻¹ hx
  have hdisp := std.para_disp hP c (γ⁻¹ * g * γ) b hint hconj (γ⁻¹ • x) hy
  have hpy : (γ⁻¹ * g * γ) • (γ⁻¹ • x) = γ⁻¹ • (g • x) := by
    rw [smul_smul, smul_smul]
    congr 1
    group
  have hdist : dist (γ⁻¹ • x) ((γ⁻¹ * g * γ) • (γ⁻¹ • x)) = dist x (g • x) := by
    rw [hpy, dist_smul]
  rw [hdist] at hdisp
  have hh1 := D.net_height_le_one std con hP hembed c (γ⁻¹ • x) hy
  have hh0 := con.horo_pos c (γ⁻¹ • x)
  have hB : latA ^ 2 ≤ b.1 ^ 2 + b.2 ^ 2 :=
    le_trans (pow_le_pow_left₀ latA_nonneg_s4 hw 2) hb
  have hh2 : D.horoHeight c (γ⁻¹ • x) ^ 2 ≤ 1 := by nlinarith
  have hratio : latA ^ 2 / 2 ≤ (b.1 ^ 2 + b.2 ^ 2) / (2 * D.horoHeight c (γ⁻¹ • x) ^ 2) := by
    rw [le_div_iff₀ (mul_pos two_pos (pow_pos hh0 2))]
    nlinarith [mul_le_of_le_one_right (sq_nonneg latA) hh2]
  have hcosh : Real.cosh sepS ≤ Real.cosh (dist x (g • x)) := by
    rw [hdisp, cosh_sepS_eq_s4]
    linarith
  have habs := Real.cosh_le_cosh.mp hcosh
  rw [abs_of_pos sepS_pos_s4, abs_of_nonneg dist_nonneg] at habs
  exact habs

/-- 原稿第 720 行「因 $s<0.292$，由 [8, 定理 1.5(4)]，在 $v$ 处位移小于 $s$ 的覆盖变换彼此交换，若非平凡则必属同一双曲轴的
循环稳定子；又所有闭测地线长不小于 $L=s/2$，故此类非平凡元至多为本原元 $g$ 与 $g^{-1}$」。
用到的给定：`ShortCommuteP`（由 `margulis_0292` 推出）、`parabolic_disp_ge`（短元不是抛物元）、`centralizer_cyclic`
（短元都是同一个 $k$ 的幂）、`trans_disp` 与 `Systole`（$|n|\ge2$ 时位移至少 $2L=s$）。 -/
theorem short_elements (std : GeomStandard D) (con : ConstructionFacts D) (hP : D.hypM D.drillCount)
    (hembed : D.cuspEmbeds (D.waist * Real.exp (sepS / 2))) (hcomm : ShortCommuteP D sepS) (hsys : D.Systole)
    (hw : latA ≤ D.waist) : D.ShortCyclic := by
  unfold ShortCyclic ShortCyclicOf
  intro x hx
  by_cases hex : ∃ h₀ : D.ΓP, h₀ ≠ 1 ∧ dist (h₀ • x) x < sepS
  · obtain ⟨h₀, hh₀, hd₀⟩ := hex
    have hnpar : ¬ D.IsParabolic h₀ := by
      intro hpar
      have hfar := D.parabolic_disp_ge std con hP hembed hw h₀ hpar hh₀ x hx
      rw [dist_comm] at hd₀
      linarith
    obtain ⟨k, hkpar, hkc⟩ := std.centralizer_cyclic hP h₀ hh₀ hnpar
    obtain ⟨n₀, hn₀⟩ := hkc h₀ (Commute.refl h₀)
    have hk1 : k ≠ 1 := by
      rintro rfl
      exact hh₀ (by rw [hn₀, one_zpow])
    refine ⟨k, fun _ => hkpar, fun h hh hd => ?_⟩
    obtain ⟨n, rfl⟩ := hkc h (hcomm h₀ h x hd₀ hd)
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hh (by rw [zpow_zero])
    have hT0 := hsys k hk1 hkpar
    have hL := lenL_eq_half_sepS
    have hcase : n = 1 ∨ n = -1 := by
      by_contra hne
      have h2le : (2:ℝ) ≤ |(n:ℝ)| := by
        rcases (show 2 ≤ n ∨ n ≤ -2 by omega) with h2 | h2
        · exact le_abs.mpr (Or.inl (by exact_mod_cast h2))
        · exact le_abs.mpr (Or.inr (by
            have h3 : (2:ℤ) ≤ -n := by omega
            exact_mod_cast h3))
      have hprod := mul_le_mul_of_nonneg_right h2le (le_trans lenL_nonneg_s4 hT0)
      have htrans := std.trans_disp hP k hk1 hkpar x n
      have hd' : dist ((k ^ n) • x) x < sepS := hd
      rw [dist_comm] at hd'
      linarith
    rcases hcase with rfl | rfl
    · left
      rw [zpow_one]
    · right
      rw [zpow_neg_one]
  · exact ⟨1, fun h => absurd rfl h, fun h hh hd => absurd ⟨h, hh, hd⟩ hex⟩

end KnotData

end LinearVolumeBound
