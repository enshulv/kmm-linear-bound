module

public import LinearVolumeBound.KnotPremises

/-!
# 第三批：第 9 节第五步的骨架坍缩计数

原稿第 766 至 772 行「在一维骨架中选取生成森林……双计数知至少 $m-b$ 个全有限四面体含选边，全部 $2b$ 个含理想点的四面体亦含
选中理想边……故真顶点数至多为 $M-2b-(m-b)$」转写成定理。森林的构造性质在 `ConstructionFacts`（`forest_fin_card`、
`forest_fin_finite_tets`、`ideal_tet_selected`、`forest_lift_acyclic`），二面角在 `GeomStandard.dihedral_sum` 与
`AuthorAssertions.dihedral_lt_pi`，「含选边的四面体不再是真顶点」是 `AuthorAssertions.collapse_kills`。证明体留 `sorry`。
-/

@[expose] public section

namespace LinearVolumeBound

open Real

namespace KnotData

variable (D : KnotData)

open Classical in
/-- 原稿第 766 行「围绕任一有限边的非退化提升四面体二面角严格小于 $\pi$ 而总和为 $2\pi$，故每条选边至少有 $3$ 次四面体入射」：
$k$ 个小于 $\pi$ 的角之和为 $2\pi$，所以 $k\ge3$。用到的给定：`dihedral_sum`、`dihedral_lt_pi`。 -/
theorem forest_incidence_ge_three (std : GeomStandard D) (asr : AuthorAssertions D) (hP : D.hypM D.drillCount) :
    ∀ e ∈ D.forestFin, 3 ≤ (Finset.univ.filter fun x : D.Tet × Fin 6 => D.tetEdgeM x.1 x.2 = e).card := by
  sorry

open Classical in
/-- 原稿第 766 行「单个提升四面体至多含 $3$ 条无环选边」：四个角上的无环图至多 $3$ 条边
（`SimpleGraph.IsAcyclic.ncard_edgeSet_add_card_connectedComponent`）。用到的给定：`forest_lift_acyclic`。 -/
theorem tet_selected_le_three (con : ConstructionFacts D) :
    ∀ t : D.Tet, (Finset.univ.filter fun i : Fin 6 => D.tetEdgeM t i ∈ D.forestFin).card ≤ 3 := by
  sorry

/-- 原稿第 766 行「双计数知至少 $m-b$ 个全有限四面体含选边，全部 $2b$ 个含理想点的四面体亦含选中理想边」：
入射对按边数至少 $3(m-b)$（`forest_incidence_ge_three`、`forest_fin_card`），按四面体数至多 $3$ 乘含选中有限边的四面体数
（`tet_selected_le_three`）；含理想顶点的四面体都含选边（`ideal_tet_selected`、`one_ideal_corner`），与前一类不交
（`forest_fin_finite_tets`）。 -/
theorem killed_ge (std : GeomStandard D) (asr : AuthorAssertions D) (con : ConstructionFacts D)
    (hP : D.hypM D.drillCount) :
    (Fintype.card D.NetPt - D.topNum) + D.idealTetCount ≤ D.killedTets.card := by
  sorry

/-- 原稿第 768 至 772 行「每个含选边的四面体对应的骨架顶点因链环缺棱而不再为真顶点，故真顶点数至多为 $M-2b-(m-b)$」。
用到的给定：`collapse_kills`（作者断言）、`killed_ge`，以及含理想顶点的四面体数 $2b$（调用处由 `ideal_tetra_count` 给出）。 -/
theorem collapse_true_vertices (std : GeomStandard D) (asr : AuthorAssertions D) (con : ConstructionFacts D)
    (hP : D.hypM D.drillCount) (hideal : D.idealTetCount = 2 * D.topNum) :
    (D.trueVerts : ℝ) ≤ D.mixedTetra - 2 * (D.topNum : ℝ) - ((Fintype.card D.NetPt : ℝ) - D.topNum) := by
  sorry

end KnotData

end LinearVolumeBound
