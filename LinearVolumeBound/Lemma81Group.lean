module

public import LinearVolumeBound.KnotPremises

@[expose] public section

namespace LinearVolumeBound

open scoped Pointwise
open KnotData

variable (D : KnotData)

/-- 原稿第 595 行「紧核的 Euler 示性数为 $0$，边界环面给出 $b_1\ge k$」：由 `core_euler`、`core_b0`、`core_b3`、`boundary_span` 推出。 -/
theorem b1_ge_cusps (std : GeomStandard D) : ∀ i ≤ D.drillCount, D.cusps i ≤ D.b1 i := by
  intro i hi
  have h1 := std.core_euler i hi
  have h2 := std.core_b0 i hi
  have h3 := std.core_b3 i hi
  have h4 := std.boundary_span i hi
  omega

/-- 原稿第 597 行的像相同：$A=XY^{-1}$ 与 $Y=\gamma X\gamma^{-1}$ 的同调像相同，故 $A$ 落在有理同调映射的核里。 -/
theorem kerA_mem (con : ConstructionFacts D) {i : ℕ} (hi : i < D.drillCount) (pr : D.LiftPair i) (n : ℕ) :
    D.kerA pr n ∈ D.kerH i := by
  obtain ⟨γ, hγ⟩ := con.pair_conj i hi pr
  have hY : D.pairY pr n = γ * D.pairX pr n * γ⁻¹ := by
    show D.pairG₂ pr ^ n = γ * D.pairG₁ pr ^ n * γ⁻¹
    rw [hγ, conj_pow]
  have hHY : D.hur i (D.pairY pr n) = D.hur i (D.pairX pr n) := by
    rw [hY, map_mul, map_mul, map_inv, mul_right_comm]
    simp
  rw [kerH, MonoidHom.mem_ker, kerA, map_mul, map_inv, hHY]
  simp

/-- 原稿第 597 行的像相同：$B=Y^{-1}AY$ 落在有理同调映射的核里。 -/
theorem kerB_mem (con : ConstructionFacts D) {i : ℕ} (hi : i < D.drillCount) (pr : D.LiftPair i) (n : ℕ) :
    D.kerB pr n ∈ D.kerH i := by
  have hA : D.hur i (D.kerA pr n) = 1 := MonoidHom.mem_ker.mp (kerA_mem D con hi pr n)
  rw [kerH, MonoidHom.mem_ker, kerB, map_mul, map_mul, map_inv, hA]
  simp

/-- 常规补全（原稿未写）：$b_1\ge1$ 时核的指数为无穷。出处：ℚ-模里 $n\mapsto nv$ 单射，`hur_span` 给出非零像。 -/
theorem kerH_index_eq_zero (std : GeomStandard D) {i : ℕ} (hi : i ≤ D.drillCount) (hb : 1 ≤ D.b1 i) :
    (D.kerH i).index = 0 := by
  have hpos : 0 < Module.finrank ℚ (D.H1 i) := hb
  have : Nontrivial (D.H1 i) := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨g, hg⟩ : ∃ g : D.Γ i, Multiplicative.toAdd (D.hur i g) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hbot : Submodule.span ℚ (Set.range fun g : D.Γ i => Multiplicative.toAdd (D.hur i g)) = ⊥ :=
      Submodule.span_eq_bot.mpr (by rintro _ ⟨g, rfl⟩; exact hcon g)
    obtain ⟨x, hx⟩ := exists_ne (0 : D.H1 i)
    have htop : (⊤ : Submodule ℚ (D.H1 i)) = ⊥ := (std.hur_span i hi).symm.trans hbot
    have hxtop : x ∈ (⊤ : Submodule ℚ (D.H1 i)) := Submodule.mem_top
    rw [htop, Submodule.mem_bot] at hxtop
    exact hx hxtop
  have hinj : Function.Injective fun n : ℕ => D.hur i (g ^ n) := by
    intro m n hmn
    simp only [map_pow] at hmn
    have h2 := congrArg Multiplicative.toAdd hmn
    rw [toAdd_pow, toAdd_pow, ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at h2
    exact_mod_cast (smul_left_inj hg).mp h2
  have : Infinite (D.hur i).range :=
    Infinite.of_injective
      (fun n : ℕ => (⟨D.hur i (g ^ n), MonoidHom.mem_range.mpr ⟨g ^ n, rfl⟩⟩ : (D.hur i).range))
      (fun m n hmn => hinj (congrArg Subtype.val hmn))
  unfold kerH
  rw [Subgroup.index_ker, Nat.card_eq_zero_of_infinite]

/-- 原稿第 599 行「有理同调映射的核……对应无穷体积覆盖」（指数无穷来自 $b_1(M)\ge1$）。以 $M_i$ 双曲为条件（`infVol_of_index` 的前提）。 -/
theorem kernel_infinite_volume (std : GeomStandard D) {i : ℕ} (hM : D.hypM i) (hi : i ≤ D.drillCount)
    (hb : 1 ≤ D.b1 i) : D.InfVol i (D.kerH i) :=
  std.infVol_of_index i hi hM (D.kerH i) (kerH_index_eq_zero D std hi hb)

/-- 原稿第 597 行「若 $A$ 与 $Y^{-1}AY$ 交换……进而 $X,Y$ 交换，矛盾」：$A$ 与 $Y^{-1}AY$ 不交换。
以 $M_i$ 双曲为条件（`commute_fix`、`fix_stab_commute` 的前提）。 -/
theorem lift_noncommuting (std : GeomStandard D) {i : ℕ} (hM : D.hypM i) (hi : i < D.drillCount)
    (pr : D.LiftPair i) {n : ℕ} (hn : 1 ≤ n) : ¬ Commute (D.kerA pr n) (D.kerB pr n) := by
  intro hAB
  have hb := std.commute_fix i hi hM pr n hn hAB
  have hfix : (D.pairY pr n)⁻¹ • D.fixSet (D.kerA pr n) = D.fixSet (D.kerA pr n) := by
    unfold fixSet at hb ⊢
    rw [MulAction.smul_fixedBy, inv_inv]
    exact hb
  have h1 : Commute (D.pairY pr n) (D.kerA pr n) := by
    simpa using (std.fix_stab_commute i hi hM pr n hn hfix).inv_left
  have hX : D.pairX pr n = D.kerA pr n * D.pairY pr n := by
    simp [kerA]
  exact std.pair_noncomm i hi hM pr n hn (by rw [hX]; exact (h1.symm).mul_left (Commute.refl _))

/-- 原稿第 599 行「改写回 $X,Y$」：$A$ 在 $x$ 的位移是 $d(X^{-1}x,Y^{-1}x)$，$Y^{-1}AY$ 的是 $d(Xx,Yx)$。 -/
theorem displacement_rewrite {i : ℕ} (pr : D.LiftPair i) (n : ℕ) :
    dist (D.kerA pr n • D.midPt pr) (D.midPt pr) = D.dispBwd pr n ∧
      dist (D.kerB pr n • D.midPt pr) (D.midPt pr) = D.dispFwd pr n := by
  constructor
  · rw [kerA, dispBwd, mul_smul, ← dist_smul (D.pairX pr n)⁻¹, inv_smul_smul, dist_comm]
  · rw [kerB, kerA, dispFwd]
    have : (D.pairY pr n)⁻¹ * (D.pairX pr n * (D.pairY pr n)⁻¹) * D.pairY pr n
        = (D.pairY pr n)⁻¹ * D.pairX pr n := by group
    rw [this, mul_smul, ← dist_smul (D.pairY pr n), smul_inv_smul]

end LinearVolumeBound
