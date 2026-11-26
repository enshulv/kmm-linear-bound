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
  exact s5b_prop51_three hs ht hz

end LinearVolumeBound
