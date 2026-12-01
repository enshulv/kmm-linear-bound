module

public import LinearVolumeBound.KnotPremises

/-!
# 第三批：第 9 节第五步的骨架坍缩计数

原稿第 766 至 772 行「在一维骨架中选取生成森林……双计数知至少 $m-b$ 个全有限四面体含选边，全部 $2b$ 个含理想点的四面体亦含
选中理想边……故真顶点数至多为 $M-2b-(m-b)$」转写成定理。森林的构造性质在 `ConstructionFacts`（`forest_fin_card`、
`forest_fin_finite_tets`、`ideal_tet_selected`、`forest_lift_acyclic`），二面角在 `GeomStandard.dihedral_sum` 与
`AuthorAssertions.dihedral_lt_pi`，「含选边的四面体不再是真顶点」是 `AuthorAssertions.collapse_kills`。证明体在本文件内给出。
-/

@[expose] public section

namespace LinearVolumeBound

open Real

theorem card_mul_le_card_of_fiber_ge {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β)
    (t : Finset β) (hmap : ∀ x ∈ s, f x ∈ t) (k : ℕ)
    (hk : ∀ b ∈ t, k ≤ (s.filter fun a => f a = b).card) :
    k * t.card ≤ s.card := by
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  calc k * t.card = ∑ _b ∈ t, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ b ∈ t, (s.filter fun a => f a = b).card := Finset.sum_le_sum hk

theorem card_le_mul_card_of_fiber_le {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β)
    (t : Finset β) (hmap : ∀ x ∈ s, f x ∈ t) (k : ℕ)
    (hk : ∀ b ∈ t, (s.filter fun a => f a = b).card ≤ k) :
    s.card ≤ k * t.card := by
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  calc ∑ b ∈ t, (s.filter fun a => f a = b).card ≤ ∑ _b ∈ t, k := Finset.sum_le_sum hk
    _ = k * t.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

namespace KnotData

variable (D : KnotData)

open Classical in
/-- 原稿第 766 行「围绕任一有限边的非退化提升四面体二面角严格小于 $\pi$ 而总和为 $2\pi$，故每条选边至少有 $3$ 次四面体入射」：
$k$ 个小于 $\pi$ 的角之和为 $2\pi$，所以 $k\ge3$。用到的给定：`dihedral_sum`、`dihedral_lt_pi`。 -/
theorem forest_incidence_ge_three (std : GeomStandard D) (asr : AuthorAssertions D) (hP : D.hypM D.drillCount) :
    ∀ e ∈ D.forestFin, 3 ≤ (Finset.univ.filter fun x : D.Tet × Fin 6 => D.tetEdgeM x.1 x.2 = e).card := by
  intro e he
  have hfin : D.IsFinEdge e := (Finset.mem_filter.mp he).2
  have hsum := std.dihedral_sum hP e hfin
  have hpos : (Finset.univ.filter fun x : D.Tet × Fin 6 => D.tetEdgeM x.1 x.2 = e).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    rw [hempty, Finset.sum_empty] at hsum
    linarith [Real.pi_pos]
  have hlt : ∑ x ∈ Finset.univ.filter (fun x : D.Tet × Fin 6 => D.tetEdgeM x.1 x.2 = e), D.dihedral x.1 x.2
      < ∑ _x ∈ Finset.univ.filter (fun x : D.Tet × Fin 6 => D.tetEdgeM x.1 x.2 = e), π :=
    Finset.sum_lt_sum_of_nonempty hpos fun x hx =>
      asr.dihedral_lt_pi hP x.1 x.2 (by rw [(Finset.mem_filter.mp hx).2]; exact hfin)
  rw [hsum, Finset.sum_const, nsmul_eq_mul] at hlt
  have h2 : (2 : ℝ) < ((Finset.univ.filter fun x : D.Tet × Fin 6 => D.tetEdgeM x.1 x.2 = e).card : ℝ) :=
    lt_of_mul_lt_mul_right hlt Real.pi_pos.le
  have h3 : 2 < (Finset.univ.filter fun x : D.Tet × Fin 6 => D.tetEdgeM x.1 x.2 = e).card := by
    exact_mod_cast h2
  omega

open Classical in
/-- 原稿第 766 行「单个提升四面体至多含 $3$ 条无环选边」：四个角上的无环图至多 $3$ 条边
（`SimpleGraph.IsAcyclic.ncard_edgeSet_add_card_connectedComponent`）。用到的给定：`forest_lift_acyclic`。 -/
theorem tet_selected_le_three (con : ConstructionFacts D) :
    ∀ t : D.Tet, (Finset.univ.filter fun i : Fin 6 => D.tetEdgeM t i ∈ D.forestFin).card ≤ 3 := by
  intro t
  have hcard := (con.forest_lift_acyclic t).ncard_edgeSet_add_one_le_card
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
  have hdistinct : ∀ i : Fin 6, (slotEnds i).1 ≠ (slotEnds i).2 := by decide
  have hsym : ∀ i j : Fin 6,
      Sym2.mk (slotEnds i).1 (slotEnds i).2 = Sym2.mk (slotEnds j).1 (slotEnds j).2 → i = j := by
    decide
  have hinj : Set.InjOn (fun i : Fin 6 => Sym2.mk (slotEnds i).1 (slotEnds i).2)
      ((Finset.univ.filter fun i : Fin 6 => D.tetEdgeM t i ∈ D.forestFin : Finset (Fin 6)) : Set (Fin 6)) :=
    fun i _ j _ h => hsym i j h
  have hsub : ((Finset.univ.filter fun i : Fin 6 => D.tetEdgeM t i ∈ D.forestFin).image
      (fun i => Sym2.mk (slotEnds i).1 (slotEnds i).2) : Set (Sym2 (Fin 4))) ⊆ (D.selGraph t).edgeSet := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    have hr : ∃ j, slotEnds j = ((slotEnds i).1, (slotEnds i).2) ∧ D.tetEdgeM t j ∈ D.forestFin :=
      ⟨i, rfl, (Finset.mem_filter.mp hi).2⟩
    have hadj : (D.selGraph t).Adj (slotEnds i).1 (slotEnds i).2 :=
      (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hdistinct i, Or.inl hr⟩
    simpa using hadj
  have hle := Set.ncard_le_ncard hsub
  rw [Set.ncard_coe_finset, Finset.card_image_of_injOn hinj] at hle
  omega

/-- 原稿第 766 行「双计数知至少 $m-b$ 个全有限四面体含选边，全部 $2b$ 个含理想点的四面体亦含选中理想边」：
入射对按边数至少 $3(m-b)$（`forest_incidence_ge_three`、`forest_fin_card`），按四面体数至多 $3$ 乘含选中有限边的四面体数
（`tet_selected_le_three`）；含理想顶点的四面体都含选边（`ideal_tet_selected`、`one_ideal_corner`），与前一类不交
（`forest_fin_finite_tets`）。 -/
theorem killed_ge (std : GeomStandard D) (asr : AuthorAssertions D) (con : ConstructionFacts D)
    (hP : D.hypM D.drillCount) :
    (Fintype.card D.NetPt - D.topNum) + D.idealTetCount ≤ D.killedTets.card := by
  classical
  have hsel := D.tet_selected_le_three con
  have hfib : ∀ e ∈ D.forestFin,
      3 ≤ ((Finset.univ.filter fun x : D.Tet × Fin 6 => D.tetEdgeM x.1 x.2 ∈ D.forestFin).filter
        fun x => D.tetEdgeM x.1 x.2 = e).card := by
    intro e he
    have heq : (Finset.univ.filter fun x : D.Tet × Fin 6 => D.tetEdgeM x.1 x.2 ∈ D.forestFin).filter
        (fun x => D.tetEdgeM x.1 x.2 = e) =
        Finset.univ.filter (fun x : D.Tet × Fin 6 => D.tetEdgeM x.1 x.2 = e) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact he, h⟩⟩
    rw [heq]
    exact D.forest_incidence_ge_three std asr hP e he
  have hA : 3 * D.forestFin.card ≤
      (Finset.univ.filter fun x : D.Tet × Fin 6 => D.tetEdgeM x.1 x.2 ∈ D.forestFin).card :=
    card_mul_le_card_of_fiber_ge _ (fun x : D.Tet × Fin 6 => D.tetEdgeM x.1 x.2) D.forestFin
      (fun x hx => (Finset.mem_filter.mp hx).2) 3 hfib
  have hB : (Finset.univ.filter fun x : D.Tet × Fin 6 => D.tetEdgeM x.1 x.2 ∈ D.forestFin).card ≤
      3 * (Finset.univ.filter fun t : D.Tet => ∃ i, D.tetEdgeM t i ∈ D.forestFin).card := by
    refine card_le_mul_card_of_fiber_le _ Prod.fst _ ?_ 3 ?_
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, (Finset.mem_filter.mp hx).2⟩
    · intro t _
      have hle : ((Finset.univ.filter fun x : D.Tet × Fin 6 => D.tetEdgeM x.1 x.2 ∈ D.forestFin).filter
          fun a => a.1 = t).card ≤
          (Finset.univ.filter fun i : Fin 6 => D.tetEdgeM t i ∈ D.forestFin).card := by
        apply Finset.card_le_card_of_injOn (fun a : D.Tet × Fin 6 => a.2)
        · intro a ha
          obtain ⟨hPa, hat⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
          have hF : D.tetEdgeM a.1 a.2 ∈ D.forestFin := (Finset.mem_filter.mp hPa).2
          rw [hat] at hF
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF⟩)
        · intro a ha b hb hab
          have ha1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
          have hb1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
          exact Prod.ext (ha1.trans hb1.symm) hab
      exact le_trans hle (hsel t)
  have hsub1 : (Finset.univ.filter fun t : D.Tet => ∃ i, D.tetEdgeM t i ∈ D.forestFin) ⊆
      D.killedTets := by
    intro t ht
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp ht).2
    simp only [KnotData.killedTets, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨i, (Finset.mem_filter.mp hi).1⟩
  have hsub2 : (Finset.univ.filter fun t : D.Tet => ∃ i, (D.cornerAt t i).isRight) ⊆ D.killedTets := by
    intro t ht
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp ht).2
    have hpos : 0 < D.idealCorners t :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    have hle := con.one_ideal_corner t
    obtain ⟨i, hi⟩ := con.ideal_tet_selected t (by omega)
    simp only [KnotData.killedTets, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨i, hi⟩
  have hdisj : Disjoint (Finset.univ.filter fun t : D.Tet => ∃ i, D.tetEdgeM t i ∈ D.forestFin)
      (Finset.univ.filter fun t : D.Tet => ∃ i, (D.cornerAt t i).isRight) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp h2).2
    have h0 : D.idealCorners t = 0 := con.forest_fin_finite_tets t i hi
    have hpos : 0 < D.idealCorners t :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    omega
  have hU := Finset.card_union_of_disjoint hdisj
  have hUle := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
  have hI : D.idealTetCount =
      (Finset.univ.filter fun t : D.Tet => ∃ i, (D.cornerAt t i).isRight).card := rfl
  rw [← con.forest_fin_card, hI]
  omega

/-- 原稿第 768 至 772 行「每个含选边的四面体对应的骨架顶点因链环缺棱而不再为真顶点，故真顶点数至多为 $M-2b-(m-b)$」。
用到的给定：`collapse_kills`（作者断言）、`killed_ge`，以及含理想顶点的四面体数 $2b$（调用处由 `ideal_tetra_count` 给出）。 -/
theorem collapse_true_vertices (std : GeomStandard D) (asr : AuthorAssertions D) (con : ConstructionFacts D)
    (hP : D.hypM D.drillCount) (hideal : D.idealTetCount = 2 * D.topNum) :
    (D.trueVerts : ℝ) ≤ D.mixedTetra - 2 * (D.topNum : ℝ) - ((Fintype.card D.NetPt : ℝ) - D.topNum) := by
  have hK := D.killed_ge std asr con hP
  have hC := asr.collapse_kills
  have hT : D.topNum ≤ Fintype.card D.NetPt := by
    unfold KnotData.topNum topNumOf
    exact (Finset.card_filter_le _ _).trans Finset.card_univ.le
  rw [hideal] at hK
  have hN : D.trueVerts + (Fintype.card D.NetPt - D.topNum) + 2 * D.topNum ≤ D.mixedTetra := by
    omega
  have hR : (D.trueVerts : ℝ) + ((Fintype.card D.NetPt - D.topNum : ℕ) : ℝ) + 2 * (D.topNum : ℝ)
      ≤ (D.mixedTetra : ℝ) := by
    exact_mod_cast hN
  rw [Nat.cast_sub hT] at hR
  linarith

end KnotData

end LinearVolumeBound
