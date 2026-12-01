module

public import LinearVolumeBound.KnotPremises
public import LinearVolumeBound.CuspGeometry
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# 第三批：第 9 节第二、三步的顶层、深部、网覆盖与 Delaunay 桥接

原稿第 704 行（顶层极限球间距）、第 706 行（顶层网点个数的指数）、第 714 行（网的覆盖）、第 716、718 行（Delaunay 胞与支撑球）、
第 782 行（深部不交）转写成定理。提升与图卡之间的桥接给定在 `ConstructionFacts`（`chart_isometry`、`chart_height`、`region_mem` 等），
高度函数的几何在 `GeomStandard`（`horo_lip`、`other_top_height`）。陈述照 `KnotPremises.lean` 里的给定与定义；证明照草图，只用其中列出的给定。`delaunay_small` 非紧胞空性里「高度大于 $z_-$」
一步直接由 `horo_lip` 推出，不经 `noncompact_ball` 的结论 (3)。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Module

theorem exp_sepS : Real.exp sepS = 4 / 3 := by
  unfold sepS
  exact Real.exp_log (by norm_num)

theorem exp_neg_sepS : Real.exp (-sepS) = 3 / 4 := by
  rw [Real.exp_neg, exp_sepS]
  norm_num

theorem sepS_pos : 0 < sepS := by
  unfold sepS
  exact Real.log_pos (by norm_num)

theorem sepS_lt_one : sepS < 1 := by
  unfold sepS
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  linarith [Real.add_one_le_exp 1]

theorem lenL_lt_one : lenL < 1 := by
  have hL : lenL = sepS / 2 := by
    unfold lenL sepS
    ring
  linarith [sepS_pos, sepS_lt_one]

theorem zMinus_pos : 0 < zMinus := by norm_num [zMinus]

theorem zPlus_pos : 0 < zPlus := by norm_num [zPlus]

theorem zMinus_le_one : zMinus ≤ 1 := by norm_num [zMinus]

theorem zMinus_exp_neg_one_lt : zMinus * Real.exp (-1) < zMinus :=
  mul_lt_of_lt_one_right zMinus_pos (lt_trans Real.exp_neg_one_lt_half (by norm_num))

theorem zMinus_exp_neg_one_lt_one : zMinus * Real.exp (-1) < 1 :=
  lt_of_lt_of_le zMinus_exp_neg_one_lt zMinus_le_one

theorem zMinus_eq_zPlus_mul_exp_neg : zMinus = zPlus * Real.exp (-sepS) := by
  have he : Real.exp sepS * Real.exp (-sepS) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [zPlus_eq]
  linear_combination (-zMinus) * he

theorem uhsDist_eq_of_flat (wc w₀ q : ℝ × ℝ) (z : ℝ)
    (h : (q.1 - wc.1) ^ 2 + (q.2 - wc.2) ^ 2 = (w₀.1 - wc.1) ^ 2 + (w₀.2 - wc.2) ^ 2) :
    uhsDist (wc, z) (q, 1) = uhsDist (wc, z) (w₀, 1) := by
  have h' : (wc.1 - q.1) ^ 2 + (wc.2 - q.2) ^ 2 = (wc.1 - w₀.1) ^ 2 + (wc.2 - w₀.2) ^ 2 := by
    linear_combination h
  unfold uhsDist uhsCosh
  dsimp only
  rw [h']

theorem closure_pair_basis (a b : ℝ × ℝ) (hli : ∀ s t : ℤ, s • a + t • b = 0 → s = 0 ∧ t = 0) :
    ∃ B : Basis (Fin 2) ℤ (AddSubgroup.closure ({a, b} : Set (ℝ × ℝ))).toIntSubmodule,
      (B 0 : ℝ × ℝ) = a ∧ (B 1 : ℝ × ℝ) = b := by
  have ha : a ∈ AddSubgroup.closure ({a, b} : Set (ℝ × ℝ)) := AddSubgroup.subset_closure (by simp)
  have hb : b ∈ AddSubgroup.closure ({a, b} : Set (ℝ × ℝ)) := AddSubgroup.subset_closure (by simp)
  let v : Fin 2 → (AddSubgroup.closure ({a, b} : Set (ℝ × ℝ))).toIntSubmodule := ![⟨a, ha⟩, ⟨b, hb⟩]
  have hli' : LinearIndependent ℤ v := by
    refine LinearIndependent.of_comp
      (AddSubgroup.closure ({a, b} : Set (ℝ × ℝ))).toIntSubmodule.subtype ?_
    have hv : ((AddSubgroup.closure ({a, b} : Set (ℝ × ℝ))).toIntSubmodule.subtype ∘ v) = ![a, b] := by
      funext i
      fin_cases i <;> rfl
    rw [hv, LinearIndependent.pair_iff]
    exact hli
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    intro x _
    obtain ⟨s, t, hst⟩ := AddSubgroup.mem_closure_pair.1
      (x.2 : x.1 ∈ AddSubgroup.closure ({a, b} : Set (ℝ × ℝ)))
    have hx : x = s • v 0 + t • v 1 := by
      apply Subtype.ext
      rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul]
      exact hst.symm
    rw [hx]
    exact Submodule.add_mem _ (Submodule.smul_mem _ s (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ t (Submodule.subset_span ⟨1, rfl⟩))
  exact ⟨Basis.mk hli' hsp, by simp [Basis.mk_apply, v], by simp [Basis.mk_apply, v]⟩

theorem relIndex_pair_eq (a b a' b' : ℝ × ℝ) (p₁ q₁ p₂ q₂ : ℤ)
    (hli : ∀ s t : ℤ, s • a + t • b = 0 → s = 0 ∧ t = 0)
    (hli' : ∀ s t : ℤ, s • a' + t • b' = 0 → s = 0 ∧ t = 0)
    (ha : a = p₁ • a' + q₁ • b') (hb : b = p₂ • a' + q₂ • b') :
    (AddSubgroup.closure ({a, b} : Set (ℝ × ℝ))).relIndex
        (AddSubgroup.closure ({a', b'} : Set (ℝ × ℝ))) = (p₁ * q₂ - p₂ * q₁).natAbs := by
  have hA : a ∈ AddSubgroup.closure ({a', b'} : Set (ℝ × ℝ)) := by
    rw [ha]
    exact add_mem (zsmul_mem (AddSubgroup.subset_closure (by simp)) p₁)
      (zsmul_mem (AddSubgroup.subset_closure (by simp)) q₁)
  have hB : b ∈ AddSubgroup.closure ({a', b'} : Set (ℝ × ℝ)) := by
    rw [hb]
    exact add_mem (zsmul_mem (AddSubgroup.subset_closure (by simp)) p₂)
      (zsmul_mem (AddSubgroup.subset_closure (by simp)) q₂)
  have H : AddSubgroup.closure ({a, b} : Set (ℝ × ℝ)) ≤
      AddSubgroup.closure ({a', b'} : Set (ℝ × ℝ)) :=
    (AddSubgroup.closure_le _).2 (Set.insert_subset_iff.2 ⟨hA, Set.singleton_subset_iff.2 hB⟩)
  obtain ⟨B₁, hB₁a, hB₁b⟩ := closure_pair_basis a b hli
  obtain ⟨B₂, hB₂a, hB₂b⟩ := closure_pair_basis a' b' hli'
  have hcoord : ∀ (x : (AddSubgroup.closure ({a', b'} : Set (ℝ × ℝ))).toIntSubmodule) (r s : ℤ),
      (x : ℝ × ℝ) = r • a' + s • b' → B₂.repr x 0 = r ∧ B₂.repr x 1 = s := by
    intro x r s hx
    have hx' : x = r • B₂ 0 + s • B₂ 1 := Subtype.ext (by simp [hB₂a, hB₂b, hx])
    rw [hx']
    simp [Basis.repr_self]
  rw [AddSubgroup.relIndex_eq_natAbs_det _ _ H B₁ B₂, Basis.det_apply, Matrix.det_fin_two]
  simp only [Basis.toMatrix_apply]
  have e0 := hcoord ⟨B₁ 0, H (SetLike.coe_mem _)⟩ p₁ q₁ (by simp [hB₁a, ha])
  have e1 := hcoord ⟨B₁ 1, H (SetLike.coe_mem _)⟩ p₂ q₂ (by simp [hB₁b, hb])
  simp only [e0.1, e0.2, e1.1, e1.2]

theorem relIndex_cusp_superLat (W τ H : ℝ) (n k : ℕ) (hW : 0 < W) (hH : 0 < H) (hn : 0 < n) :
    (AddSubgroup.closure ({(W, 0), (τ, H)} : Set (ℝ × ℝ))).relIndex
      (AddSubgroup.closure ({(W / 3, 0), (τ / n + k * (W / 3 / n), H / n)} : Set (ℝ × ℝ))) =
      3 * n := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hHn : H / n ≠ 0 := div_ne_zero hH.ne' hnR
  have hW3 : W / 3 ≠ 0 := div_ne_zero hW.ne' (by norm_num)
  have hli : ∀ s t : ℤ, s • ((W, 0) : ℝ × ℝ) + t • ((τ, H) : ℝ × ℝ) = 0 → s = 0 ∧ t = 0 := by
    intro s t h
    have h1 : (s : ℝ) * W + (t : ℝ) * τ = 0 := by simpa using congrArg Prod.fst h
    have h2 : (t : ℝ) * H = 0 := by simpa using congrArg Prod.snd h
    have ht : (t : ℝ) = 0 := (mul_eq_zero.1 h2).resolve_right hH.ne'
    have hs : (s : ℝ) = 0 := by
      rw [ht, zero_mul, add_zero] at h1
      exact (mul_eq_zero.1 h1).resolve_right hW.ne'
    exact ⟨by exact_mod_cast hs, by exact_mod_cast ht⟩
  have hli' : ∀ s t : ℤ,
      s • ((W / 3, 0) : ℝ × ℝ) + t • ((τ / n + k * (W / 3 / n), H / n) : ℝ × ℝ) = 0 →
        s = 0 ∧ t = 0 := by
    intro s t h
    have h1 : (s : ℝ) * (W / 3) + (t : ℝ) * (τ / n + k * (W / 3 / n)) = 0 := by
      simpa [mul_add] using congrArg Prod.fst h
    have h2 : (t : ℝ) * (H / n) = 0 := by simpa using congrArg Prod.snd h
    have ht : (t : ℝ) = 0 := (mul_eq_zero.1 h2).resolve_right hHn
    have hs : (s : ℝ) = 0 := by
      rw [ht, zero_mul, add_zero] at h1
      exact (mul_eq_zero.1 h1).resolve_right hW3
    exact ⟨by exact_mod_cast hs, by exact_mod_cast ht⟩
  have ha : ((W, 0) : ℝ × ℝ) = (3 : ℤ) • ((W / 3, 0) : ℝ × ℝ) +
      (0 : ℤ) • ((τ / n + k * (W / 3 / n), H / n) : ℝ × ℝ) := by
    ext
    · simp
      ring
    · simp
  have hb : ((τ, H) : ℝ × ℝ) = (-(k : ℤ)) • ((W / 3, 0) : ℝ × ℝ) +
      (n : ℤ) • ((τ / n + k * (W / 3 / n), H / n) : ℝ × ℝ) := by
    ext
    · simp
      field_simp
      ring
    · simp
      field_simp
  rw [relIndex_pair_eq (W, 0) (τ, H) (W / 3, 0) (τ / n + k * (W / 3 / n), H / n) 3 0
    (-(k : ℤ)) (n : ℤ) hli hli' ha hb]
  simp [Int.natAbs_mul]

namespace KnotData

variable (D : KnotData)

theorem mem_netLift_iff {x : D.HPt} :
    x ∈ D.NetLift ↔ ∃ (v : D.NetPt) (γ : D.ΓP), x = γ • D.netBase v := by
  rw [D.netLift_eq]
  exact Iff.rfl

theorem netLift_smul_mem {x : D.HPt} (hx : x ∈ D.NetLift) (g : D.ΓP) : g • x ∈ D.NetLift := by
  obtain ⟨v, δ, rfl⟩ := (D.mem_netLift_iff).1 hx
  exact (D.mem_netLift_iff).2 ⟨v, g * δ, (mul_smul g δ _).symm⟩

theorem dist_inv_smul_eq (g : D.ΓP) (a b : D.HPt) : dist (g⁻¹ • a) b = dist a (g • b) := by
  have h := dist_smul g (g⁻¹ • a) b
  rw [smul_smul, mul_inv_cancel, one_smul] at h
  exact h.symm

theorem dist_vertex_eq (con : ConstructionFacts D) (c : D.Cusp) (C p : D.HPt) (wc w₀ : ℝ × ℝ)
    (r : ℝ) (hC : C ∈ D.cuspRegion c) (hCchart : D.cuspChart c C = (wc, zPlus))
    (hr : r = uhsDist (wc, zPlus) (w₀, 1)) (hrs : r < sepS) (hpT : p ∈ D.TopSphere c)
    (hflat : ((D.cuspChart c p).1.1 - wc.1) ^ 2 + ((D.cuspChart c p).1.2 - wc.2) ^ 2 =
      (w₀.1 - wc.1) ^ 2 + (w₀.2 - wc.2) ^ 2) :
    dist C p = r := by
  have hp1 : D.horoHeight c p = 1 := hpT
  have hpreg : p ∈ D.cuspRegion c :=
    con.region_mem c p (by rw [hp1]; exact zMinus_exp_neg_one_lt_one)
  have hpc : D.cuspChart c p = ((D.cuspChart c p).1, 1) :=
    Prod.ext rfl (by rw [con.chart_height c p hpreg, hp1])
  have hlt : uhsDist (D.cuspChart c C) (D.cuspChart c p) < 1 := by
    rw [hCchart, hpc, uhsDist_eq_of_flat wc w₀ (D.cuspChart c p).1 zPlus hflat, ← hr]
    exact lt_trans hrs sepS_lt_one
  rw [con.chart_isometry c C p hC hpreg (Or.inr hlt), hCchart, hpc,
    uhsDist_eq_of_flat wc w₀ (D.cuspChart c p).1 zPlus hflat, ← hr]

theorem cell_vertex_dist (con : ConstructionFacts D) (hdel : D.DelaunayExists)
    (hsmall : D.DelaunaySmall) (t : D.Cell) {p : D.HPt} (hp : p ∈ D.cellVert t) :
    dist (D.cellCenter t) p = D.cellRad t := by
  by_cases ht : D.cellCompact t
  · exact ((D.delaunayExists_iff.1 hdel t ht).2 p hp).2
  · obtain ⟨c, wc, w₀, -, -, hcenter, hchart, hrad, hvert⟩ := con.noncompact_cell t ht
    obtain ⟨-, hpT, hflat⟩ := hvert p hp
    exact dist_vertex_eq D con c (D.cellCenter t) p wc w₀ (D.cellRad t) hcenter hchart hrad
      ((D.delaunaySmall_iff.1 hsmall t).2 ht).1 hpT hflat

theorem cell_empty (hdel : D.DelaunayExists) (hsmall : D.DelaunaySmall) (t : D.Cell) :
    ∀ y ∈ D.NetLift, D.cellRad t ≤ dist (D.cellCenter t) y := by
  by_cases ht : D.cellCompact t
  · exact fun y hy => (D.delaunayExists_iff.1 hdel t ht).1 y hy
  · exact ((D.delaunaySmall_iff.1 hsmall t).2 ht).2.2

theorem noncompact_ball_empty (std : GeomStandard D) (con : ConstructionFacts D)
    (hP : D.hypM D.drillCount) (hembed : D.cuspEmbeds (D.waist * Real.exp (sepS / 2)))
    (c : D.Cusp) (wc w₀ : ℝ × ℝ) (C : D.HPt) (r : ℝ)
    (hC : C ∈ D.cuspRegion c) (hCchart : D.cuspChart c C = (wc, zPlus))
    (hrad : r = uhsDist (wc, zPlus) (w₀, 1)) (hrs : r < sepS)
    (hnb : ∀ w ∈ D.topLattice c, uhsDist (wc, zPlus) (w₀, 1) ≤ uhsDist (wc, zPlus) (w, 1))
    (y : D.HPt) (hy : y ∈ D.NetLift) (hdlt : dist C y < r) : False := by
  have hCz : D.horoHeight c C = zPlus := by
    rw [← con.chart_height c C hC, hCchart]
  have hlt1 : dist C y < 1 := lt_trans hdlt (lt_trans hrs sepS_lt_one)
  have hup : Real.log (zPlus / D.horoHeight c y) ≤ dist C y := by
    have hlip := std.horo_lip hP c C y hlt1
    rw [hCz] at hlip
    exact le_trans (le_abs_self _) hlip
  have hypos := con.horo_pos c y
  have hgt : zMinus < D.horoHeight c y := by
    by_contra hle
    have hle' : D.horoHeight c y ≤ zMinus := not_lt.mp hle
    have h1 : Real.exp sepS ≤ zPlus / D.horoHeight c y := by
      rw [le_div_iff₀ hypos, zPlus_eq]
      exact mul_le_mul_of_nonneg_left hle' (Real.exp_pos _).le
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    linarith
  obtain ⟨v, γ, rfl⟩ := (D.mem_netLift_iff).1 hy
  rcases hv : D.topCusp v with _ | c'
  · have h3 := con.nontop_height v (by simp [hv]) γ c
    linarith
  · have hsph : γ • D.netBase v ∈ (fun z => γ • z) '' D.TopSphere c' :=
      ⟨D.netBase v, con.top_on_sphere v c' hv, rfl⟩
    by_cases heq : (fun z => γ • z) '' D.TopSphere c' = D.TopSphere c
    · rw [heq] at hsph
      have h1 : D.horoHeight c (γ • D.netBase v) = 1 := hsph
      have hyreg : γ • D.netBase v ∈ D.cuspRegion c :=
        con.region_mem c _ (by rw [h1]; exact zMinus_exp_neg_one_lt_one)
      have hychart : (D.cuspChart c (γ • D.netBase v)).2 = 1 := by
        rw [con.chart_height c _ hyreg, h1]
      have hyc : D.cuspChart c (γ • D.netBase v) = ((D.cuspChart c (γ • D.netBase v)).1, 1) :=
        Prod.ext rfl hychart
      have hmem : (D.cuspChart c (γ • D.netBase v)).1 ∈ D.topLattice c :=
        (con.top_lattice_lift c _).2 ⟨γ • D.netBase v, hy, hsph, rfl⟩
      have hiso := con.chart_isometry c C (γ • D.netBase v) hC hyreg (Or.inl hlt1)
      rw [hCchart, hyc] at hiso
      have hnb' := hnb _ hmem
      linarith
    · have h4 := std.other_top_height hP hembed c c' γ heq _ hsph
      have h5 : Real.exp (-sepS) = 3 / 4 := exp_neg_sepS
      have h6 : zMinus = 25 / 28 := by norm_num [zMinus]
      linarith

/-- 原稿第 704 行「普适覆盖中不同顶层极限球间距至少为 $s$」：不同顶层极限球的提升之间距离至少为 $s$。
用到的给定：`GeomStandard.other_top_height`（以腰长 $We^{s/2}$ 的嵌入为前件）、`GeomStandard.horo_lip`、`ConstructionFacts.horo_pos`。 -/
theorem top_separated (std : GeomStandard D) (con : ConstructionFacts D) (hP : D.hypM D.drillCount)
    (hembed : D.cuspEmbeds (D.waist * Real.exp (sepS / 2))) : D.TopSep := by
  rw [D.topSep_iff]
  intro c c' γ hne x hx y hy
  rcases lt_or_ge (dist x y) sepS with hlt | hge
  · exfalso
    have hx1 : D.horoHeight c x = 1 := hx
    have hyle : D.horoHeight c y ≤ Real.exp (-sepS) :=
      std.other_top_height hP hembed c c' γ hne y hy
    have hypos : 0 < D.horoHeight c y := con.horo_pos c y
    have hlip := std.horo_lip hP c x y (lt_trans hlt sepS_lt_one)
    have hlog : Real.log (D.horoHeight c y) ≤ -sepS := by
      have h := Real.log_le_log hypos hyle
      rwa [Real.log_exp] at h
    have hratio : -Real.log (D.horoHeight c y) = Real.log (D.horoHeight c x / D.horoHeight c y) := by
      rw [hx1, one_div, Real.log_inv]
    have habs : -Real.log (D.horoHeight c y) ≤
        |Real.log (D.horoHeight c x / D.horoHeight c y)| := by
      rw [hratio]
      exact le_abs_self _
    linarith
  · exact hge

/-- 原稿第 714 行「对深度超过 $z_+$ 的尖点区域……」之前的一句「网点高度不超过 $1$」（第 720 行「在高度不超过 $1$ 的网点处」所用）：
每个网点提升在每个尖点的高度都不超过 $1$。用到的给定：`nontop_height`、`top_on_sphere`、`GeomStandard.other_top_height`。 -/
theorem net_height_le_one (std : GeomStandard D) (con : ConstructionFacts D)
    (hP : D.hypM D.drillCount) (hembed : D.cuspEmbeds (D.waist * Real.exp (sepS / 2))) :
    ∀ (c : D.Cusp), ∀ x ∈ D.NetLift, D.horoHeight c x ≤ 1 := by
  intro c x hx
  obtain ⟨v, γ, rfl⟩ := (D.mem_netLift_iff).1 hx
  rcases hv : D.topCusp v with _ | c'
  · exact le_trans (con.nontop_height v (by simp [hv]) γ c) zMinus_le_one
  · have hsph : γ • D.netBase v ∈ (fun z => γ • z) '' D.TopSphere c' :=
      ⟨D.netBase v, con.top_on_sphere v c' hv, rfl⟩
    by_cases heq : (fun z => γ • z) '' D.TopSphere c' = D.TopSphere c
    · rw [heq] at hsph
      exact (show D.horoHeight c (γ • D.netBase v) = 1 from hsph).le
    · exact le_trans (std.other_top_height hP hembed c c' γ heq _ hsph)
        (Real.exp_le_one_iff.2 (by linarith [sepS_pos]))

/-- 原稿第 714 行「在 $z_-,z_+$ 处……整个高度带 $[z_-,z_+]$ 被顶层开 $s$-球覆盖，而紧部覆盖由网的极大性保证」：
网覆盖除深部以外的全部空间。用到的给定：`region_decomp`、`compact_maximal`、`region_mem`、`chart_height`、`top_lattice_lift`、
`chart_isometry`，以及 `BandCovered`（由 `band_covered` 证出）。 -/
theorem net_covers (con : ConstructionFacts D) (hband : D.BandCovered) : D.NetCovers := by
  rw [D.netCovers_iff]
  intro x hdeep
  rcases con.region_decomp x with hc | ⟨c, γ, hz⟩
  · exact con.compact_maximal x hc
  · have hzp : D.horoHeight c (γ • x) ≤ zPlus := by
      by_contra hcon
      exact hdeep c (by rw [D.deepLift_eq, Set.mem_ofPred_eq]; exact ⟨γ, not_le.mp hcon⟩)
    have hreg : γ • x ∈ D.cuspRegion c :=
      con.region_mem c (γ • x) (lt_of_lt_of_le zMinus_exp_neg_one_lt hz)
    have hchart : (D.cuspChart c (γ • x)).2 = D.horoHeight c (γ • x) :=
      con.chart_height c _ hreg
    obtain ⟨w₀, hw₀, hd⟩ := hband c (D.cuspChart c (γ • x)).1 (D.horoHeight c (γ • x)) hz hzp
    rw [← hchart] at hd
    obtain ⟨y, hyN, hyT, hyw⟩ := (con.top_lattice_lift c w₀).1 hw₀
    have hy1 : D.horoHeight c y = 1 := hyT
    have hyreg : y ∈ D.cuspRegion c :=
      con.region_mem c y (by rw [hy1]; exact zMinus_exp_neg_one_lt_one)
    have hychart : (D.cuspChart c y).2 = 1 := by
      rw [con.chart_height c y hyreg, hy1]
    have hyeq : D.cuspChart c y = (w₀, 1) := Prod.ext hyw hychart
    have hlt1 : uhsDist (D.cuspChart c (γ • x)) (D.cuspChart c y) < 1 := by
      rw [hyeq]
      exact lt_trans hd sepS_lt_one
    have hdist : dist (γ • x) y < sepS := by
      rw [con.chart_isometry c (γ • x) y hreg hyreg (Or.inr hlt1), hyeq]
      exact hd
    refine ⟨γ⁻¹ • y, D.netLift_smul_mem hyN γ⁻¹, ?_⟩
    rw [← dist_smul γ x (γ⁻¹ • y), smul_smul, mul_inv_cancel, one_smul]
    exact hdist

/-- 原稿第 716 行「每个紧三维胞均有半径不超过 $s$ 的空外接球……非紧胞……（取球心在平坦空圆心正上方高度 $z_+$ 处，结合前文覆盖估计
即得半径小于 $s$ 且底端在 $z_-$ 以上的空球）」。紧胞：`delaunay_center_not_deep`（作者断言）、`NetCovers`、`DelaunayExists`。
非紧胞：`noncompact_cell`（构造）给出球心与半径，`noncompact_ball` 给出半径小于 $s$、晶格内最近、底端高于 $z_-$；空性由
`horo_lip`、`region_mem`、`chart_isometry`、`nontop_height`、`top_on_sphere`、`top_lattice_lift` 与 `other_top_height` 推出。 -/
theorem delaunay_small (std : GeomStandard D) (con : ConstructionFacts D) (asr : AuthorAssertions D)
    (hP : D.hypM D.drillCount) (hembed : D.cuspEmbeds (D.waist * Real.exp (sepS / 2)))
    (hnet : D.NetCovers) (hdel : D.DelaunayExists)
    (hcov : ∀ c : D.Cusp, D.planarCovSq c < 2 * zPlus * Real.cosh sepS - zPlus ^ 2 - 1) :
    D.DelaunaySmall := by
  rw [D.delaunaySmall_iff]
  intro t
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · obtain ⟨y, hy, hdy⟩ := D.netCovers_iff.1 hnet (D.cellCenter t)
      (fun c => asr.delaunay_center_not_deep hP t ht c)
    exact le_trans ((D.delaunayExists_iff.1 hdel t ht).1 y hy) hdy.le
  · obtain ⟨c, wc, w₀, hw₀, hnear, hcenter, hchart, hrad, -⟩ := con.noncompact_cell t ht
    obtain ⟨hlt, hnb, -⟩ := noncompact_ball D std c (hcov c) wc w₀ hw₀ hnear
    have hrs : D.cellRad t < sepS := by
      rw [hrad]
      exact hlt
    refine ⟨hrs, ?_, fun y hy => ?_⟩
    · have hexp : Real.exp (-sepS) < Real.exp (-D.cellRad t) :=
        Real.exp_lt_exp.2 (by linarith)
      have h7 := mul_lt_mul_of_pos_left hexp zPlus_pos
      linarith [zMinus_eq_zPlus_mul_exp_neg]
    · by_contra hcon
      exact noncompact_ball_empty D std con hP hembed c wc w₀ (D.cellCenter t) (D.cellRad t)
        hcenter hchart hrad hrs hnb y hy (not_le.mp hcon)

/-- 原稿第 718 行「由此得到兼含有限顶点与理想顶点的混合剖分，其中每条有限边的两端点均共处于某颗半径至多为 $s$ 的空支撑球上」。
用到的给定：`nbr_in_cell`（取锥只在同一胞的顶点之间连边）、`DelaunayExists`、`DelaunaySmall`；非紧胞的顶点在球面上由
`noncompact_cell`、`region_mem`、`chart_height`、`chart_isometry` 推出。 -/
theorem support_balls (con : ConstructionFacts D) (hlo : D.leftOrd) (hdel : D.DelaunayExists)
    (hsmall : D.DelaunaySmall) : D.SupportBalls := by
  rw [D.supportBalls_iff]
  intro v h
  obtain ⟨t, γ, hv, hh⟩ := con.nbr_in_cell hlo v h
  have hradle : D.cellRad t ≤ sepS := by
    by_cases ht : D.cellCompact t
    · exact (D.delaunaySmall_iff.1 hsmall t).1 ht
    · exact ((D.delaunaySmall_iff.1 hsmall t).2 ht).1.le
  refine ⟨γ⁻¹ • D.cellCenter t, D.cellRad t, hradle, ?_, ?_, ?_⟩
  · rw [D.dist_inv_smul_eq]
    exact cell_vertex_dist D con hdel hsmall t hv
  · rw [D.dist_inv_smul_eq]
    exact cell_vertex_dist D con hdel hsmall t hh
  · intro y hy
    rw [D.dist_inv_smul_eq]
    exact cell_empty D hdel hsmall t (γ • y) (D.netLift_smul_mem hy γ)

/-- 原稿第 782 行「各尖点高度大于 $z_+$ 的深部与所有核心球均内部不交（顶层球顶至多 $e^L<z_+$，非顶层网点高度至多 $z_-$，
其 $L$-球亦不及 $z_+$）」。用到的给定：`core_in_ball`、`deep_proj`、`proj_eq_iff`、`horo_lip`、`nontop_height`、`top_on_sphere`、
`other_top_height`。 -/
theorem deep_disjoint (std : GeomStandard D) (con : ConstructionFacts D) (hP : D.hypM D.drillCount)
    (hembed : D.cuspEmbeds (D.waist * Real.exp (sepS / 2)))
    (hz1 : Real.exp lenL < zPlus) (hz2 : zMinus * Real.exp lenL < zPlus) : D.DeepDisjoint := by
  rw [D.deepDisjoint_iff]
  intro v c
  have hempty : D.coreRegion v ∩ D.deepRegion c = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro p ⟨hp1, hp2⟩
    obtain ⟨x, hx, hpx⟩ := con.core_in_ball v hp1
    rw [con.deep_proj c] at hp2
    obtain ⟨y, hy, hpy⟩ := hp2
    obtain ⟨δ, hδ⟩ := (std.proj_eq_iff hP x y).1 (hpx.trans hpy.symm)
    rw [D.deepLift_eq, Set.mem_ofPred_eq] at hy
    obtain ⟨γ', hγ'⟩ := hy
    rw [← hδ, smul_smul] at hγ'
    have hdist : dist ((γ' * δ) • x) ((γ' * δ) • D.netBase v) ≤ lenL := by
      rw [dist_smul]
      exact Metric.mem_closedBall.1 hx
    have hlt1 : dist ((γ' * δ) • x) ((γ' * δ) • D.netBase v) < 1 :=
      lt_of_le_of_lt hdist lenL_lt_one
    have hlip := std.horo_lip hP c ((γ' * δ) • x) ((γ' * δ) • D.netBase v) hlt1
    have hup : Real.log (D.horoHeight c ((γ' * δ) • x) /
        D.horoHeight c ((γ' * δ) • D.netBase v)) ≤ lenL :=
      le_trans (le_abs_self _) (le_trans hlip hdist)
    have hposA := con.horo_pos c ((γ' * δ) • x)
    have hposB := con.horo_pos c ((γ' * δ) • D.netBase v)
    have hle := (Real.log_le_iff_le_exp (div_pos hposA hposB)).1 hup
    have hA := (div_le_iff₀ hposB).1 hle
    rcases hv : D.topCusp v with _ | c'
    · have h3 := con.nontop_height v (by simp [hv]) (γ' * δ) c
      have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos lenL).le
      linarith
    · have hsph : D.netBase v ∈ D.TopSphere c' := con.top_on_sphere v c' hv
      have hmem : (γ' * δ) • D.netBase v ∈ (fun z => (γ' * δ) • z) '' D.TopSphere c' :=
        ⟨D.netBase v, hsph, rfl⟩
      by_cases heq : (fun z => (γ' * δ) • z) '' D.TopSphere c' = D.TopSphere c
      · rw [heq] at hmem
        have h1 : D.horoHeight c ((γ' * δ) • D.netBase v) = 1 := hmem
        rw [h1, mul_one] at hA
        linarith
      · have h2 := std.other_top_height hP hembed c c' (γ' * δ) heq _ hmem
        have h5 : Real.exp (-sepS) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [sepS_pos])
        have h6 := mul_le_mul_of_nonneg_left (le_trans h2 h5) (Real.exp_pos lenL).le
        linarith
  rw [hempty, MeasureTheory.measure_empty]

/-- 原稿第 706 行「每个尖点商截面含 $3n$ 个网点」的计数：超晶格对尖点平移格的指数是 $3n$。$(W,0)=3(p,0)$，
$(\tau,H)=n\cdot((\tau+ip)/n,H/n)-i(p,0)$，基变换矩阵的行列式为 $3n$（`AddSubgroup.relIndex_eq_natAbs_det`）。 -/
theorem top_index (c : D.Cusp) (hW : 0 < D.waist) (hH : 0 < D.latH c)
    (hn : 1 ≤ (⌊D.latH c / latA⌋).toNat) :
    (D.cuspLat c).relIndex (D.superLat c) = 3 * (⌊D.latH c / latA⌋).toNat := by
  unfold KnotData.cuspLat KnotData.superLat
  exact relIndex_cusp_superLat D.waist (D.latTau c) (D.latH c) _ (D.topShift c) hW hH
    (lt_of_lt_of_le Nat.zero_lt_one hn)

end KnotData

end LinearVolumeBound
