module

public import LinearVolumeBound.Step4

/-!
# 第三批：第 9 节第四步的核心体积与体积可加性

原稿第 720 至 726 行（核心体积的下界与顶层网点的完整核心）、第 784 行（核心体积与深部体积之和不超过 $\mathrm{vol}\,P$）
转写成定理。陈述照 `KnotPremises.lean` 里的给定与定义；证明只用其中列出的给定与已证的定理。
-/

@[expose] public section

namespace LinearVolumeBound

open Real

theorem core_lenL_pos : 0 < lenL := by
  rw [lenL_eq_half_sepS]
  unfold sepS
  have := Real.log_pos (show (1 : ℝ) < 4 / 3 by norm_num)
  linarith

theorem core_tanh_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

theorem core_tanh_mono {a b : ℝ} (h : a ≤ b) : Real.tanh a ≤ Real.tanh b := by
  have ha : Real.cosh a ≠ 0 := (Real.cosh_pos a).ne'
  have hb : Real.cosh b ≠ 0 := (Real.cosh_pos b).ne'
  have hc : 0 < Real.cosh a * Real.cosh b := mul_pos (Real.cosh_pos a) (Real.cosh_pos b)
  have key : Real.tanh b - Real.tanh a = Real.sinh (b - a) / (Real.cosh a * Real.cosh b) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_sub]
    field_simp
  have : 0 ≤ Real.sinh (b - a) / (Real.cosh a * Real.cosh b) :=
    div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith)) hc.le
  linarith

theorem core_tanh_continuous : Continuous Real.tanh := by
  have h : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [h]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'

namespace KnotData

variable (D : KnotData)

theorem core_netBase_mem (v : D.NetPt) : D.netBase v ∈ D.NetLift := by
  rw [D.netLift_eq]
  exact ⟨v, 1, (one_smul _ _).symm⟩

theorem core_near_orbit (hsep : D.NetSeparated) (v : D.NetPt) {y : D.HPt} (hy : y ∈ D.NetLift)
    (hyb : y ≠ D.netBase v) (hs : dist (D.netBase v) y < sepS) :
    ∃ γ : D.ΓP, γ ≠ 1 ∧ y = γ • D.netBase v := by
  rw [D.netLift_eq] at hy
  obtain ⟨w, γ, rfl⟩ := hy
  by_cases hwv : w = v
  · subst hwv
    refine ⟨γ, ?_, rfl⟩
    intro h
    exact hyb (by rw [h, one_smul])
  · have := (D.netSeparated_iff.mp hsep) v w (Ne.symm hwv) γ
    linarith

/-- 原稿第 720 行「因此 $D_v\cap B(v,L)$ 至多被两个距 $v$ 至少 $L/2$ 的垂直平分面各切去一个球缺。在距心 $x\ge L/2$ 的球面上，
单球缺所占立体角至多为 $2\pi(1-\tanh(L/2)/\tanh x)$」：核心体积不小于整球减两个这样的球缺。
用到的给定：`core_polar`、`solid_angle_bound`（取 $T=\{gv,g^{-1}v\}$，$v$ 本身除外）、`solid_angle_integrable`，
`ShortCyclic`、`NetSeparated`（近邻只有 $g^{\pm1}v$）、`trans_disp` 与 `Systole`（$d(v,g^{\pm1}v)\ge L$）。 -/
theorem core_ge_integral (std : GeomStandard D) (hP : D.hypM D.drillCount) (hsep : D.NetSeparated)
    (hsys : D.Systole) (hcyc : D.ShortCyclic) (v : D.NetPt) :
    (∫ x in (0 : ℝ)..lenL, 4 * π * Real.sinh x ^ 2) -
        2 * ∫ x in lenL / 2..lenL, 2 * π * (1 - Real.tanh (lenL / 2) / Real.tanh x) * Real.sinh x ^ 2 ≤
      D.coreVol v := by
  classical
  have hL : 0 < lenL := core_lenL_pos
  have hs2 : 2 * lenL = sepS := by
    rw [lenL_eq_half_sepS]
    ring
  obtain ⟨g, hgpar, hg⟩ := D.shortCyclic_iff.mp hcyc (D.netBase v) (core_netBase_mem D v)
  obtain ⟨T, hTcard, hTmem, hTfar⟩ : ∃ T : Finset D.HPt, T.card ≤ 2 ∧
      (∀ y ∈ D.NetLift, y ≠ D.netBase v → dist (D.netBase v) y < sepS → y ∈ T) ∧
      (∀ t ∈ T, lenL ≤ dist (D.netBase v) t) := by
    refine ⟨({g • D.netBase v, g⁻¹ • D.netBase v} : Finset D.HPt).filter (fun t => t ≠ D.netBase v),
      (Finset.card_filter_le _ _).trans Finset.card_le_two, ?_, ?_⟩
    · intro y hy hyb hd
      obtain ⟨γ, hγ1, rfl⟩ := D.core_near_orbit hsep v hy hyb hd
      rcases hg γ hγ1 (by rw [dist_comm]; exact hd) with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hyb⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hyb⟩
    · intro t ht
      obtain ⟨hmem, htb⟩ := Finset.mem_filter.mp ht
      have hgne : g ≠ 1 := by
        rintro rfl
        simp only [one_smul, inv_one, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl <;> exact htb rfl
      have hpar : ¬ D.IsParabolic g := hgpar hgne
      have hsy : lenL ≤ D.transLen g := D.systole_iff.mp hsys g hgne hpar
      rcases Finset.mem_insert.mp hmem with rfl | hmem'
      · have h1 := std.trans_disp hP g hgne hpar (D.netBase v) 1
        simp only [zpow_one, Int.cast_one, abs_one, one_mul] at h1
        linarith
      · rw [Finset.mem_singleton] at hmem'
        subst hmem'
        have h1 := std.trans_disp hP g hgne hpar (D.netBase v) (-1)
        simp only [zpow_neg_one, Int.cast_neg, Int.cast_one, abs_neg, abs_one, one_mul] at h1
        linarith
  have hΩ : ∀ x : ℝ, 0 < x → x ≤ lenL →
      4 * π - 2 * (2 * π * max 0 (1 - Real.tanh (lenL / 2) / Real.tanh x)) ≤ D.solidAngle v x := by
    intro x hx0 hxL
    have h2x : 2 * x ≤ sepS := by linarith
    have hlb := std.solid_angle_bound hP v x hx0 hxL T
      (fun y hy hyb hd => hTmem y hy hyb (lt_of_lt_of_le hd h2x))
    have htx : 0 < Real.tanh x := core_tanh_pos hx0
    have hterm : ∀ t ∈ T, 2 * π * max 0 (1 - Real.tanh (dist (D.netBase v) t / 2) / Real.tanh x)
        ≤ 2 * π * max 0 (1 - Real.tanh (lenL / 2) / Real.tanh x) := by
      intro t ht
      have h1 : Real.tanh (lenL / 2) ≤ Real.tanh (dist (D.netBase v) t / 2) :=
        core_tanh_mono (by linarith [hTfar t ht])
      have h2 : Real.tanh (lenL / 2) / Real.tanh x ≤ Real.tanh (dist (D.netBase v) t / 2) / Real.tanh x :=
        div_le_div_of_nonneg_right h1 htx.le
      have h3 : max 0 (1 - Real.tanh (dist (D.netBase v) t / 2) / Real.tanh x) ≤
          max 0 (1 - Real.tanh (lenL / 2) / Real.tanh x) :=
        max_le_max le_rfl (by linarith)
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have hc0 : 0 ≤ 2 * π * max 0 (1 - Real.tanh (lenL / 2) / Real.tanh x) :=
      mul_nonneg (by positivity) (le_max_left _ _)
    have hsum : ∑ t ∈ T, 2 * π * max 0 (1 - Real.tanh (dist (D.netBase v) t / 2) / Real.tanh x)
        ≤ 2 * (2 * π * max 0 (1 - Real.tanh (lenL / 2) / Real.tanh x)) :=
      calc ∑ t ∈ T, 2 * π * max 0 (1 - Real.tanh (dist (D.netBase v) t / 2) / Real.tanh x)
          ≤ T.card • (2 * π * max 0 (1 - Real.tanh (lenL / 2) / Real.tanh x)) :=
            Finset.sum_le_card_nsmul T _ _ hterm
        _ = (T.card : ℝ) * (2 * π * max 0 (1 - Real.tanh (lenL / 2) / Real.tanh x)) :=
            nsmul_eq_mul _ _
        _ ≤ 2 * (2 * π * max 0 (1 - Real.tanh (lenL / 2) / Real.tanh x)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hTcard) hc0
    linarith
  have hI : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ lenL →
      IntervalIntegrable (fun x => D.solidAngle v x * Real.sinh x ^ 2) MeasureTheory.volume a b := by
    intro a b ha hab hb
    exact (std.solid_angle_integrable hP v).mono_set
      (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le (by linarith) (by linarith))
        (Set.mem_uIcc_of_le (by linarith) (by linarith)))
  have hI1 := hI 0 (lenL / 2) le_rfl (by linarith) (by linarith)
  have hI2 := hI (lenL / 2) lenL (by linarith) (by linarith) le_rfl
  have hf0 : IntervalIntegrable (fun x => 4 * π * Real.sinh x ^ 2) MeasureTheory.volume 0 (lenL / 2) :=
    Continuous.intervalIntegrable (continuous_const.mul (Real.continuous_sinh.pow 2)) _ _
  have hf1 : IntervalIntegrable (fun x => 4 * π * Real.sinh x ^ 2) MeasureTheory.volume (lenL / 2) lenL :=
    Continuous.intervalIntegrable (continuous_const.mul (Real.continuous_sinh.pow 2)) _ _
  have htne : ∀ x ∈ Set.uIcc (lenL / 2) lenL, Real.tanh x ≠ 0 := by
    intro x hx
    rw [Set.uIcc_of_le (show lenL / 2 ≤ lenL by linarith)] at hx
    exact (core_tanh_pos (by linarith [hx.1])).ne'
  have hGc : ContinuousOn (fun x => 4 * π * (Real.tanh (lenL / 2) / Real.tanh x) * Real.sinh x ^ 2)
      (Set.uIcc (lenL / 2) lenL) :=
    ((continuousOn_const.mul
        (ContinuousOn.div continuousOn_const core_tanh_continuous.continuousOn htne)).mul
      (Real.continuous_sinh.pow 2).continuousOn)
  have hG : IntervalIntegrable (fun x => 4 * π * (Real.tanh (lenL / 2) / Real.tanh x) * Real.sinh x ^ 2)
      MeasureTheory.volume (lenL / 2) lenL :=
    hGc.intervalIntegrable
  have hA : ∫ x in (0 : ℝ)..(lenL / 2), 4 * π * Real.sinh x ^ 2 ≤
      ∫ x in (0 : ℝ)..(lenL / 2), D.solidAngle v x * Real.sinh x ^ 2 := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) hf0 hI1
    intro x hx
    have htx : 0 < Real.tanh x := core_tanh_pos hx.1
    have hle : Real.tanh x ≤ Real.tanh (lenL / 2) := core_tanh_mono hx.2.le
    have hr : 1 ≤ Real.tanh (lenL / 2) / Real.tanh x := (one_le_div htx).mpr hle
    have hmax : max 0 (1 - Real.tanh (lenL / 2) / Real.tanh x) = 0 := max_eq_left (by linarith)
    have h4 := hΩ x hx.1 (by linarith [hx.2])
    simp only [hmax, mul_zero, sub_zero] at h4
    exact mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
  have hB : ∫ x in (lenL / 2)..lenL, 4 * π * (Real.tanh (lenL / 2) / Real.tanh x) * Real.sinh x ^ 2 ≤
      ∫ x in (lenL / 2)..lenL, D.solidAngle v x * Real.sinh x ^ 2 := by
    apply intervalIntegral.integral_mono_on (by linarith) hG hI2
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have htx : 0 < Real.tanh x := core_tanh_pos hx0
    have hle : Real.tanh (lenL / 2) ≤ Real.tanh x := core_tanh_mono hx.1
    have hr1 : Real.tanh (lenL / 2) / Real.tanh x ≤ 1 := (div_le_one htx).mpr hle
    have hmax : max 0 (1 - Real.tanh (lenL / 2) / Real.tanh x) = 1 - Real.tanh (lenL / 2) / Real.tanh x :=
      max_eq_right (by linarith)
    have h4 := hΩ x hx0 hx.2
    rw [hmax] at h4
    have e : 4 * π - 2 * (2 * π * (1 - Real.tanh (lenL / 2) / Real.tanh x)) =
        4 * π * (Real.tanh (lenL / 2) / Real.tanh x) := by ring
    rw [e] at h4
    exact mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
  have hsplitf : ∫ x in (0 : ℝ)..lenL, 4 * π * Real.sinh x ^ 2 =
      (∫ x in (0 : ℝ)..(lenL / 2), 4 * π * Real.sinh x ^ 2) +
        ∫ x in (lenL / 2)..lenL, 4 * π * Real.sinh x ^ 2 :=
    (intervalIntegral.integral_add_adjacent_intervals hf0 hf1).symm
  have hHsplit : 2 * ∫ x in lenL / 2..lenL, 2 * π * (1 - Real.tanh (lenL / 2) / Real.tanh x) * Real.sinh x ^ 2 =
      (∫ x in (lenL / 2)..lenL, 4 * π * Real.sinh x ^ 2) -
        ∫ x in (lenL / 2)..lenL, 4 * π * (Real.tanh (lenL / 2) / Real.tanh x) * Real.sinh x ^ 2 := by
    rw [← intervalIntegral.integral_sub hf1 hG, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    ring
  have hcore : D.coreVol v = (∫ x in (0 : ℝ)..(lenL / 2), D.solidAngle v x * Real.sinh x ^ 2) +
      ∫ x in (lenL / 2)..lenL, D.solidAngle v x * Real.sinh x ^ 2 := by
    rw [std.core_polar hP v, intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
  rw [hcore]
  linarith

/-- 原稿第 726 行「对顶层网点，改变该极限球的覆盖变换位移亦至少为 $s$，故其半径 $L$ 的整球 $B(v,L)$ 完整落于 $D_v$ 内」。
用到的给定：`top_on_sphere`、`NetSeparated`（别的网点）、`TopSep`（改变极限球的元素）、`stab_parabolic` 与 `parabolic_disp_ge`
（保持极限球的元素，原文没写的另一半）、`solid_angle_bound`（$T=\varnothing$）、`solid_angle_le`、`core_polar`。 -/
theorem top_core_full (std : GeomStandard D) (con : ConstructionFacts D) (hP : D.hypM D.drillCount)
    (hembed : D.cuspEmbeds (D.waist * Real.exp (sepS / 2))) (hw : latA ≤ D.waist) (hsep : D.NetSeparated)
    (htop : D.TopSep) (v : D.NetPt) (hv : (D.topCusp v).isSome) :
    D.coreVol v = ∫ x in (0 : ℝ)..lenL, 4 * π * Real.sinh x ^ 2 := by
  classical
  have hL : 0 < lenL := core_lenL_pos
  have hs2 : 2 * lenL = sepS := by
    rw [lenL_eq_half_sepS]
    ring
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hv
  have hbc : D.netBase v ∈ D.TopSphere c := con.top_on_sphere v c hc
  have hΩ : ∀ x : ℝ, 0 < x → x ≤ lenL → D.solidAngle v x = 4 * π := by
    intro x hx0 hxL
    have hfar : ∀ y ∈ D.NetLift, y ≠ D.netBase v → dist (D.netBase v) y < 2 * x →
        y ∈ (∅ : Finset D.HPt) := by
      intro y hy hyb hd
      exfalso
      have hs : dist (D.netBase v) y < sepS := by linarith
      obtain ⟨γ, hγ1, rfl⟩ := D.core_near_orbit hsep v hy hyb hs
      by_cases heq : (fun x => γ • x) '' D.TopSphere c = D.TopSphere c
      · have hp := std.stab_parabolic hP c γ hγ1 heq
        have hdisp := D.parabolic_disp_ge std con hP hembed hw γ hp hγ1 (D.netBase v) (core_netBase_mem D v)
        linarith
      · have hdisp := (D.topSep_iff.mp htop) c c γ heq (D.netBase v) hbc (γ • D.netBase v)
          ⟨D.netBase v, hbc, rfl⟩
        linarith
    have hlb := std.solid_angle_bound hP v x hx0 hxL ∅ hfar
    have hub := std.solid_angle_le hP v x hx0
    simp only [Finset.sum_empty, sub_zero] at hlb
    exact le_antisymm hub hlb
  rw [std.core_polar hP v]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => ?_)
  rw [Set.uIoc_of_le hL.le] at hx
  rw [hΩ x hx.1 hx.2]

/-- 原稿第 784 行「不同 Dirichlet 胞与各深尖点两两内部不交」：核心体积与深尖点体积之和不超过 $P$ 的体积。
用到的给定：`core_measure`、`deep_measure`、`vol_measure`、`core_meas`、`deep_meas`、`core_ae_disjoint`、`deep_ae_disjoint`，
以及 `DeepDisjoint`（`measure_biUnion_finset₀`）。$\mathrm{vol}\,P\ge0$ 由调用处给出（Adams）。 -/
theorem volume_disjoint (con : ConstructionFacts D) (hdd : D.DeepDisjoint) (hvol : 0 ≤ D.vol D.drillCount) :
    ∑ v, D.coreVol v + ∑ c, D.deepVol c ≤ D.vol D.drillCount := by
  classical
  let f : D.NetPt ⊕ D.Cusp → Set D.PSp := Sum.elim D.coreRegion D.deepRegion
  have hd : Set.Pairwise (↑(Finset.univ : Finset (D.NetPt ⊕ D.Cusp)) : Set (D.NetPt ⊕ D.Cusp))
      (Function.onFun (MeasureTheory.AEDisjoint D.volP) f) := by
    rintro (v | c) - (w | c') - hne
    · exact con.core_ae_disjoint v w (fun h => hne (by rw [h]))
    · exact (show MeasureTheory.AEDisjoint D.volP (D.coreRegion v) (D.deepRegion c') from D.deepDisjoint_iff.mp hdd v c')
    · exact MeasureTheory.AEDisjoint.symm (show MeasureTheory.AEDisjoint D.volP (D.coreRegion w) (D.deepRegion c) from
        D.deepDisjoint_iff.mp hdd w c)
    · exact con.deep_ae_disjoint c c' (fun h => hne (by rw [h]))
  have hm : ∀ p ∈ (Finset.univ : Finset (D.NetPt ⊕ D.Cusp)), MeasureTheory.NullMeasurableSet (f p) D.volP := by
    rintro (v | c) -
    · exact con.core_meas v
    · exact con.deep_meas c
  have hbi := MeasureTheory.measure_biUnion_finset₀ hd hm
  have hle : ∑ p, D.volP (f p) ≤ ENNReal.ofReal (D.vol D.drillCount) := by
    rw [← con.vol_measure]
    calc ∑ p, D.volP (f p) = D.volP (⋃ b ∈ (Finset.univ : Finset (D.NetPt ⊕ D.Cusp)), f b) := hbi.symm
      _ ≤ D.volP Set.univ := MeasureTheory.measure_mono (Set.subset_univ _)
  have hpt : ∀ p : D.NetPt ⊕ D.Cusp, ENNReal.ofReal (Sum.elim D.coreVol D.deepVol p) = D.volP (f p) := by
    rintro (v | c)
    · exact (con.core_measure v).symm
    · exact (con.deep_measure c).symm
  have hreal : ∑ p, Sum.elim D.coreVol D.deepVol p ≤ D.vol D.drillCount := by
    calc ∑ p, Sum.elim D.coreVol D.deepVol p
        ≤ ∑ p, (ENNReal.ofReal (Sum.elim D.coreVol D.deepVol p)).toReal :=
          Finset.sum_le_sum fun p _ => by
            rw [ENNReal.toReal_ofReal']
            exact le_max_left _ _
      _ = (∑ p, ENNReal.ofReal (Sum.elim D.coreVol D.deepVol p)).toReal :=
          (ENNReal.toReal_sum fun p _ => ENNReal.ofReal_ne_top).symm
      _ ≤ (ENNReal.ofReal (D.vol D.drillCount)).toReal := by
          refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_
          rw [Finset.sum_congr rfl fun p _ => hpt p]
          exact hle
      _ = D.vol D.drillCount := ENNReal.toReal_ofReal hvol
  simpa [Fintype.sum_sum_type] using hreal

end KnotData

end LinearVolumeBound
