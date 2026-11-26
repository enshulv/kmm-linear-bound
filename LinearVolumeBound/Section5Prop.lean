module

public import LinearVolumeBound.Section5Band
public import LinearVolumeBound.Section5Strip

/-!
# 第 5 节：命题 5.1 的三条结论（原稿第 364 至 437 行）

三条结论的证明分别用到 `Section5Boundary`（$C_*$ 与内部驻点）、`Section5Strip`（窄条）与 `Section5Band`（各带与三种情形），
所以放在导入这三者的本文件。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Set

/-! ### 命题 5.1 的陈述（第 364 至 367 行） -/

/-- 命题 5.1(1)：在 $[0,\pi]^2$ 上 $G(s,t)<g_*$。 -/
theorem prop51_one {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π) : GFn s t < gStar := by
  obtain ⟨s', hs', t', ht', hmax⟩ := exists_isMaxOn_GFn
  exact lt_of_le_of_lt (hmax s hs t ht) (s5b_isMax_GFn_lt_gStar hs' ht' hmax)

/-- 命题 5.1(2)：$\min(s,t)\le\tau$ 时 $G(s,t)<18/5$。 -/
theorem prop51_two {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π) (hmin : min s t ≤ tauConst) :
    GFn s t < 18 / 5 := by
  obtain ⟨s', hs', t', ht', hmin', hmax⟩ := exists_isMaxOn_GFn_strip
  refine lt_of_le_of_lt (hmax s hs t ht hmin) ?_
  have hτ0 := s5b_tau_pos
  have hτπ := s5b_tau_lt_pi
  obtain ⟨b1, b2, b3, b4⟩ := strip_boundary_lt
  have hτI : tauConst ∈ Icc 0 π := ⟨hτ0.le, hτπ.le⟩
  rcases isMaxOn_GFn_strip_cases hs' ht' hmin' hmax with h | h | h | h | h | h | h
  · rw [h]
    exact b1 t' ht'
  · -- $s=\pi$：另一角 $t\le\tau$
    rw [h] at hmin' ⊢
    have ht'τ : t' ≤ tauConst := by
      rcases min_le_iff.mp hmin' with h' | h'
      · linarith
      · exact h'
    exact b3 t' ⟨ht'.1, ht'τ⟩
  · rw [h]
    exact b2 s' hs'
  · rw [h] at hmin' ⊢
    have hs'τ : s' ≤ tauConst := by
      rcases min_le_iff.mp hmin' with h' | h'
      · exact h'
      · linarith
    exact b4 s' ⟨hs'.1, hs'τ⟩
  · -- 新边 $s=\tau$（第 396 至 411 行，表第二行）
    rw [h]
    rcases ht'.1.lt_or_eq with ht0 | ht0
    swap
    · rw [← ht0]
      exact b2 _ hτI
    rcases ht'.2.lt_or_eq with htπ | htπ
    swap
    · rw [htπ]
      exact b4 _ ⟨hτ0.le, le_rfl⟩
    have hloc : IsLocalMax (fun v' => GFn tauConst v') t' := by
      filter_upwards [isOpen_Ioo.mem_nhds (show t' ∈ Ioo 0 π from ⟨ht0, htπ⟩)] with x hx
      have := hmax tauConst hτI x ⟨hx.1.le, hx.2.le⟩ (min_le_left _ _)
      rwa [h] at this
    obtain ⟨hX, h0, -⟩ := edge_s_localMax ⟨ht0, htπ⟩ ⟨ht0, htπ⟩ hloc hloc
    have hvt : tauConst + t' ≠ π := fun e => not_isLocalMax_GFn_snd hτ0 ht0 e hloc
    have hz := hloc.hasDerivAt_eq_zero (hasDerivAt_GFn_edge_s ⟨ht0, htπ⟩ hvt)
    have hlog : Real.log (4 * aConst ^ 2 * edgeRatio 3 (Real.cot t')) = 0 :=
      (mul_eq_zero.mp hz).resolve_left two_ne_zero
    have hpos : 0 < 4 * aConst ^ 2 * edgeRatio 3 (Real.cot t') :=
      mul_pos (by positivity [s5b_aConst_pos]) (s5b_ratio_pos (s5b_edge_ne_zero (ne_of_gt hX)))
    have heq := Real.eq_one_of_pos_of_log_eq_zero hpos hlog
    exact edge_s_stationary_lt (edge_s_stationary_mem ⟨ht0, htπ⟩ hX h0 heq) heq
  · -- 新边 $t=\tau$（表第一行）
    rw [h]
    rcases hs'.1.lt_or_eq with hs0 | hs0
    swap
    · rw [← hs0]
      exact b1 _ hτI
    rcases hs'.2.lt_or_eq with hsπ | hsπ
    swap
    · rw [hsπ]
      exact b3 _ ⟨hτ0.le, le_rfl⟩
    have hloc : IsLocalMax (fun v' => GFn v' tauConst) s' := by
      filter_upwards [isOpen_Ioo.mem_nhds (show s' ∈ Ioo 0 π from ⟨hs0, hsπ⟩)] with x hx
      have := hmax x ⟨hx.1.le, hx.2.le⟩ tauConst hτI (min_le_right _ _)
      rwa [h] at this
    obtain ⟨hX, h0, -⟩ := edge_t_localMax ⟨hs0, hsπ⟩ ⟨hs0, hsπ⟩ hloc hloc
    have hvt : s' + tauConst ≠ π := fun e => not_isLocalMax_GFn_fst hs0 hτ0 e hloc
    have hz := hloc.hasDerivAt_eq_zero (hasDerivAt_GFn_edge_t ⟨hs0, hsπ⟩ hvt)
    have hlog : Real.log (2 * aConst * edgeRatio 2 (Real.cot s')) = 0 :=
      (mul_eq_zero.mp hz).resolve_left three_ne_zero
    have hpos : 0 < 2 * aConst * edgeRatio 2 (Real.cot s') :=
      mul_pos (by positivity [s5b_aConst_pos]) (s5b_ratio_pos (s5b_edge_ne_zero (ne_of_gt hX)))
    have heq := Real.eq_one_of_pos_of_log_eq_zero hpos hlog
    have := edge_t_stationary_le (edge_t_stationary_mem ⟨hs0, hsπ⟩ hX h0 heq) heq
    linarith
  · -- 内部驻点：只有表第一行的非补角点落入窄条，$G<-2.6$
    obtain ⟨Z, hZ, hq, h1, h2⟩ := stationary_in_strip h hmin'
    rw [h1, h2]
    have := ((quartic_table_row_one hZ).2.2 hq).2
    linarith

/-- 命题 5.1(3)：$z_0\le z\le\pi$ 时 $3b(s,t)+b(z,t)-4\pi u<g_*$。 -/
theorem prop51_three {s t z : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π) (hz : z ∈ Icc zConst π) :
    3 * bFn s t + bFn z t - 4 * π * uConst < gStar := by
  have hπ := Real.pi_pos
  have hz0 : zConst = 5 * π / 6 := rfl
  have hzI : z ∈ Icc 0 π := ⟨by rw [hz0] at hz; linarith [hz.1], hz.2⟩
  -- 第 435 行：$3b(s,t)+b(\pi,t)-4\pi u=G(s,t)\le C_*<g_*$
  have hG : 3 * bFn s t + bFn π t - 4 * π * uConst < gStar := by
    rw [three_bFn_add_bFn_pi]
    exact lt_of_le_of_lt (s5b_GFn_le_cStar s hs t ht) cStar_lt_gStar
  rcases le_total t (π / 8) with h1 | h1
  · have := b_band_one hs ⟨ht.1, h1⟩
    have := b_band_one hzI ⟨ht.1, h1⟩
    linarith [case_outer_bound]
  rcases le_total t (π / 3) with h2 | h2
  · have hmax := case_low_le_max ⟨h1, h2⟩ hz
    rcases le_total (bFn π t) (bFn zConst t) with hm | hm
    · rw [max_eq_right hm] at hmax
      rcases le_total t (π / 6) with h3 | h3
      · have hb := b_band_two hs ⟨h1, h3⟩
        have hz8 := bFn_z0_antitoneOn ⟨le_rfl, by linarith⟩ ⟨h1, h2⟩ h1
        have := bFn_z0_values.1
        simp only at hz8
        linarith [case_low_bounds.1]
      · have hb := b_band_three hs ⟨h3, h2⟩
        have hz6 := bFn_z0_antitoneOn ⟨by linarith, by linarith⟩ ⟨h1, h2⟩ h3
        have := bFn_z0_values.2
        simp only at hz6
        linarith [case_low_bounds.2]
    · rw [max_eq_left hm] at hmax
      linarith
  rcases le_total t (5 * π / 6) with h4 | h4
  · have := case_middle_le ⟨h2, h4⟩ hz
    linarith
  · have := b_band_four hs ⟨h4, ht.2⟩
    have := b_band_four hzI ⟨h4, ht.2⟩
    linarith [case_outer_bound]

/-- 第 439 行的结论：归约后的八角配置（第 191 行）总角为 $4\pi$、有一角不小于 $z_0$ 时 $\Phi<g_*$。 -/
theorem octaPhi_lt_gStar_of_large {x y : Fin 4 → ℝ} (hxy : Reduced x y) (hS : totalAngle x y = 4 * π)
    (hlarge : (∃ i, zConst ≤ x i) ∨ (∃ j, zConst ≤ y j)) :
    octaPhi x y < gStar := by
  have hxI : ∀ i, x i ∈ Icc 0 π := fun i => ⟨(hxy.1 i).1, (hxy.1 i).2.le⟩
  have hyI : ∀ j, y j ∈ Icc 0 π := fun j => ⟨(hxy.2 j).1, (hxy.2 j).2.le⟩
  rw [octaPhi_eq_sum_bFn hS]
  -- 每一列（或行）的和小于 $g_*+4\pi u$，再对四列取平均
  have hfin : ∀ F : Fin 4 → Fin 4 → ℝ, (∀ i, ∑ j, F i j < gStar + 4 * π * uConst) →
      1 / 4 * ∑ i, ∑ j, F i j - 4 * π * uConst < gStar := by
    intro F hF
    have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hF i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    norm_num at this
    linarith
  rcases hlarge with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- 大角在第 $k$ 行：逐列应用命题 5.1(3)，$z=x_k$
    have hkI : x k ∈ Icc zConst π := ⟨hk, (hxI k).2⟩
    have col : ∀ j, ∑ i, bFn (x i) (y j) < gStar + 4 * π * uConst := fun j =>
      s5b_sum_lt_of_three (f := fun i => bFn (x i) (y j)) (k := k) fun i => by
        have := prop51_three (hxI i) (hyI j) hkI
        linarith
    rw [Finset.sum_comm]
    exact hfin (fun j i => bFn (x i) (y j)) col
  · -- 大角在第 $k$ 列：$b$ 对称，逐行应用命题 5.1(3)，$z=y_k$
    have hkI : y k ∈ Icc zConst π := ⟨hk, (hyI k).2⟩
    have row : ∀ i, ∑ j, bFn (x i) (y j) < gStar + 4 * π * uConst := fun i =>
      s5b_sum_lt_of_three (f := fun j => bFn (x i) (y j)) (k := k) fun j => by
        have := prop51_three (hyI j) (hxI i) hkI
        rw [s5b_bFn_comm (y j) (x i), s5b_bFn_comm (y k) (x i)] at this
        linarith
    exact hfin (fun i j => bFn (x i) (y j)) row

/-- 见证：$S=4\pi$、含一角不小于 $z_0$ 的归约配置存在（$x=(11\pi/12,\pi/12,\pi/2,\pi/2)$、$y\equiv\pi/2$），
`octaPhi_lt_gStar_of_large` 的前提可满足。 -/
theorem octaPhi_lt_gStar_of_large_witness :
    Reduced ![11 * π / 12, π / 12, π / 2, π / 2] (fun _ => π / 2) ∧
      totalAngle ![11 * π / 12, π / 12, π / 2, π / 2] (fun _ => π / 2) = 4 * π ∧
      zConst ≤ (![11 * π / 12, π / 12, π / 2, π / 2] : Fin 4 → ℝ) 0 := by
  have hπ := Real.pi_pos
  refine ⟨⟨fun i => ?_, fun j => ⟨by positivity, by linarith⟩⟩, ?_, ?_⟩
  · fin_cases i <;> simp <;> constructor <;> linarith
  · unfold totalAngle
    simp [Fin.sum_univ_four]
    ring
  · unfold zConst
    simp
    linarith

end LinearVolumeBound
