module

public import LinearVolumeBound.KnotPremises

@[expose] public section

namespace LinearVolumeBound

variable (D : KnotData)

/-- 原稿第 595 行「紧核的 Euler 示性数为 $0$，边界环面给出 $b_1\ge k$」：由 `core_euler`、`core_b0`、`core_b3`、`boundary_span` 推出。 -/
theorem b1_ge_cusps (std : GeomStandard D) : ∀ i ≤ D.drillCount, D.cusps i ≤ D.b1 i := by
  sorry

/-- 原稿第 597 行的像相同：$A=XY^{-1}$ 与 $Y=\gamma X\gamma^{-1}$ 的同调像相同，故 $A$ 落在有理同调映射的核里。 -/
theorem kerA_mem (con : ConstructionFacts D) {i : ℕ} (hi : i < D.drillCount) (pr : D.LiftPair i) (n : ℕ) :
    D.kerA pr n ∈ D.kerH i := by
  sorry

/-- 原稿第 597 行的像相同：$B=Y^{-1}AY$ 落在有理同调映射的核里。 -/
theorem kerB_mem (con : ConstructionFacts D) {i : ℕ} (hi : i < D.drillCount) (pr : D.LiftPair i) (n : ℕ) :
    D.kerB pr n ∈ D.kerH i := by
  sorry

/-- 常规补全（原稿未写）：$b_1\ge1$ 时核的指数为无穷。出处：ℚ-模里 $n\mapsto nv$ 单射，`hur_span` 给出非零像。 -/
theorem kerH_index_eq_zero (std : GeomStandard D) {i : ℕ} (hi : i ≤ D.drillCount) (hb : 1 ≤ D.b1 i) :
    (D.kerH i).index = 0 := by
  sorry

/-- 原稿第 599 行「有理同调映射的核……对应无穷体积覆盖」（指数无穷来自 $b_1(M)\ge1$）。 -/
theorem kernel_infinite_volume (std : GeomStandard D) {i : ℕ} (hi : i ≤ D.drillCount) (hb : 1 ≤ D.b1 i) :
    D.InfVol i (D.kerH i) := by
  sorry

/-- 原稿第 597 行「若 $A$ 与 $Y^{-1}AY$ 交换……进而 $X,Y$ 交换，矛盾」：$A$ 与 $Y^{-1}AY$ 不交换。 -/
theorem lift_noncommuting (std : GeomStandard D) {i : ℕ} (hi : i < D.drillCount) (pr : D.LiftPair i)
    {n : ℕ} (hn : 1 ≤ n) : ¬ Commute (D.kerA pr n) (D.kerB pr n) := by
  sorry

/-- 原稿第 599 行「改写回 $X,Y$」：$A$ 在 $x$ 的位移是 $d(X^{-1}x,Y^{-1}x)$，$Y^{-1}AY$ 的是 $d(Xx,Yx)$。 -/
theorem displacement_rewrite {i : ℕ} (pr : D.LiftPair i) (n : ℕ) :
    dist (D.kerA pr n • D.midPt pr) (D.midPt pr) = D.dispBwd pr n ∧
      dist (D.kerB pr n • D.midPt pr) (D.midPt pr) = D.dispFwd pr n := by
  sorry

/-- 原稿第 599 行「由 Margulis 数……$\log3\le\max(d_{\rm bwd},d_{\rm fwd})$」：两个不交换的核元素在 $x$ 处的位移之大者不小于 $\log3$。 -/
theorem margulis_kernel_pair (lit : GeomLiterature D) (con : ConstructionFacts D) {i : ℕ}
    (hi : i < D.drillCount) (pr : D.LiftPair i) {n : ℕ} (hn : 1 ≤ n) :
    Real.log 3 ≤ max (D.dispBwd pr n) (D.dispFwd pr n) := by
  sorry

end LinearVolumeBound
