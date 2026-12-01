module

public import LinearVolumeBound.PoincareBall
public import LinearVolumeBound.PremisesToy

@[expose] public section

namespace LinearVolumeBound

open Real

abbrev T3Pt : Type := {p : UHS // zMinus ≤ p.pt.2}

theorem t3_zMinus_pos : 0 < zMinus := by unfold zMinus; norm_num

theorem t3_zMinus_le_one : zMinus ≤ 1 := by unfold zMinus; norm_num

theorem t3_zMinus_le_zPlus : zMinus ≤ zPlus := by unfold zMinus zPlus; norm_num

theorem t3_one_lt_zPlus : 1 < zPlus := by unfold zPlus; norm_num

theorem t3_zPlus_lt_two : zPlus < 2 := by unfold zPlus; norm_num

theorem t3_zMinus_lt_one : zMinus < 1 := by unfold zMinus; norm_num

noncomputable def t3Pt (p : (ℝ × ℝ) × ℝ) (hz : zMinus ≤ p.2) : T3Pt :=
  ⟨⟨p, lt_of_lt_of_le t3_zMinus_pos hz⟩, hz⟩

noncomputable def t3Top (w : ℝ × ℝ) : T3Pt := t3Pt (w, 1) t3_zMinus_le_one

theorem t3_dist (x y : T3Pt) : dist x y = uhsDist x.1.pt y.1.pt := rfl

theorem t3_pos (x : T3Pt) : 0 < x.1.pt.2 := x.1.pos

theorem t3_ext {x y : T3Pt} (h : x.1.pt = y.1.pt) : x = y := by
  obtain ⟨⟨p, hp⟩, hx⟩ := x
  obtain ⟨⟨q, hq⟩, hy⟩ := y
  simp only at h
  subst h
  rfl

abbrev T3Γ : Type := Multiplicative (ℤ × ℤ)

noncomputable def t3Vec (g : T3Γ) : ℝ × ℝ :=
  (((Multiplicative.toAdd g).1 : ℝ) * (3 * latA) + ((Multiplicative.toAdd g).2 : ℝ) * (7 / 5 * latA),
    ((Multiplicative.toAdd g).2 : ℝ) * (27 / 10 * latA))

noncomputable def t3Shift (b : ℝ × ℝ) (x : T3Pt) : T3Pt :=
  ⟨⟨((x.1.pt.1.1 + b.1, x.1.pt.1.2 + b.2), x.1.pt.2), x.1.pos⟩, x.2⟩

noncomputable instance t3Act : MulAction T3Γ T3Pt where
  smul g x := t3Shift (t3Vec g) x
  one_smul x := by
    apply t3_ext
    simp [t3Shift, t3Vec, HSMul.hSMul]
  mul_smul g h x := by
    apply t3_ext
    simp only [HSMul.hSMul, t3Shift, t3Vec, toAdd_mul, Prod.fst_add, Prod.snd_add, Int.cast_add]
    ext <;> simp <;> ring

theorem t3_smul_pt (g : T3Γ) (x : T3Pt) :
    (g • x).1.pt = ((x.1.pt.1.1 + (t3Vec g).1, x.1.pt.1.2 + (t3Vec g).2), x.1.pt.2) := rfl

theorem t3_uhsDist_shift (p q : (ℝ × ℝ) × ℝ) (b : ℝ × ℝ) :
    uhsDist ((p.1.1 + b.1, p.1.2 + b.2), p.2) ((q.1.1 + b.1, q.1.2 + b.2), q.2) = uhsDist p q := by
  unfold uhsDist uhsCosh
  congr 2
  ring

noncomputable instance t3Iso : IsIsometricSMul T3Γ T3Pt :=
  ⟨fun g => Isometry.of_dist_eq fun x y => by
    rw [t3_dist, t3_dist, t3_smul_pt, t3_smul_pt]
    exact t3_uhsDist_shift _ _ _⟩

theorem t3_horo_lip (x y : T3Pt) : |Real.log (x.1.pt.2 / y.1.pt.2)| ≤ dist x y :=
  log_ratio_le_uhsDist (t3_pos x) (t3_pos y)

theorem t3_chart_isometry (x y : T3Pt) : dist x y = uhsDist x.1.pt y.1.pt := rfl

theorem t3_para_disp (p : T3Γ) (b : ℝ × ℝ)
    (hp : ∀ x : T3Pt, (p • x).1.pt = ((x.1.pt.1.1 + b.1, x.1.pt.1.2 + b.2), x.1.pt.2)) (y : T3Pt) :
    Real.cosh (dist y (p • y)) = 1 + (b.1 ^ 2 + b.2 ^ 2) / (2 * y.1.pt.2 ^ 2) := by
  rw [t3_dist, hp y, cosh_uhsDist (t3_pos y) (by exact t3_pos y)]
  unfold uhsCosh
  congr 1
  ring_nf

noncomputable def t3Ball (o x : T3Pt) : EuclideanSpace ℝ (Fin 3) := ballC o.1.pt x.1.pt

theorem t3_ball_dist (o x y : T3Pt) :
    Real.sinh (dist x y / 2) =
      ‖t3Ball o x - t3Ball o y‖ / Real.sqrt ((1 - ‖t3Ball o x‖ ^ 2) * (1 - ‖t3Ball o y‖ ^ 2)) :=
  ball_dist_gen (t3_pos o) (t3_pos x) (t3_pos y)

theorem t3_ball_norm (o x : T3Pt) : ‖t3Ball o x‖ = Real.tanh (dist o x / 2) :=
  ball_norm_gen (t3_pos o) (t3_pos x)

theorem t3_ball_sphere (o c : T3Pt) : ∃ w : EuclideanSpace ℝ (Fin 3),
    ‖w‖ = Real.tanh (dist c o) ∧ ∀ x : T3Pt,
      (dist c x < dist c o ↔ ‖t3Ball o x‖ ^ 2 < inner ℝ (t3Ball o x) w) ∧
      (dist c x = dist c o ↔ ‖t3Ball o x‖ ^ 2 = inner ℝ (t3Ball o x) w) := by
  obtain ⟨w, hw, h⟩ := ball_sphere_gen (t3_pos o) (t3_pos c)
  exact ⟨w, hw, fun x => h x.1.pt (t3_pos x)⟩

noncomputable def t3Super : Set (ℝ × ℝ) := latticeOf (latA, 0) (7 / 10 * latA, 27 / 20 * latA)

theorem t3_mem_super (w : ℝ × ℝ) : w ∈ t3Super ↔
    ∃ k l : ℤ, w = ((k : ℝ) * latA + l * (7 / 10 * latA), (l : ℝ) * (27 / 20 * latA)) := by
  unfold t3Super latticeOf
  constructor
  · rintro ⟨k, l, rfl⟩
    exact ⟨k, l, by ext <;> simp⟩
  · rintro ⟨k, l, rfl⟩
    exact ⟨k, l, by ext <;> simp⟩

theorem t3_super_add {u v : ℝ × ℝ} (hu : u ∈ t3Super) (hv : v ∈ t3Super) : u + v ∈ t3Super := by
  rw [t3_mem_super] at hu hv ⊢
  obtain ⟨k₁, l₁, rfl⟩ := hu
  obtain ⟨k₂, l₂, rfl⟩ := hv
  exact ⟨k₁ + k₂, l₁ + l₂, by ext <;> simp <;> ring⟩

theorem t3_vec_mem (g : T3Γ) : t3Vec g ∈ t3Super := by
  rw [t3_mem_super]
  exact ⟨3 * (Multiplicative.toAdd g).1, 2 * (Multiplicative.toAdd g).2,
    by ext <;> simp [t3Vec] <;> ring⟩

abbrev T3Net : Type := Fin 3 × Fin 2

noncomputable def t3Plane (v : T3Net) : ℝ × ℝ :=
  (((v.1 : ℕ) : ℝ) * latA + ((v.2 : ℕ) : ℝ) * (7 / 10 * latA), ((v.2 : ℕ) : ℝ) * (27 / 20 * latA))

theorem t3_plane_mem (v : T3Net) : t3Plane v ∈ t3Super := by
  rw [t3_mem_super]
  exact ⟨((v.1 : ℕ) : ℤ), ((v.2 : ℕ) : ℤ), by simp [t3Plane]⟩

noncomputable def t3NbrOff : Fin 4 → ℝ × ℝ :=
  ![(latA, 0), (7 / 10 * latA, 27 / 20 * latA), (-latA, 0), (-(3 / 10) * latA, 27 / 20 * latA)]

theorem t3_off_mem (h : Fin 4) : t3NbrOff h ∈ t3Super := by
  rw [t3_mem_super]
  fin_cases h
  · exact ⟨1, 0, by ext <;> simp [t3NbrOff]⟩
  · exact ⟨0, 1, by ext <;> simp [t3NbrOff]⟩
  · exact ⟨-1, 0, by ext <;> simp [t3NbrOff]⟩
  · exact ⟨-1, 1, Prod.ext (by simp [t3NbrOff]; ring) (by simp [t3NbrOff])⟩

theorem t3_off_fst_ne (h : Fin 4) : (t3NbrOff h).1 ≠ 0 := by
  have ha := s4d_latA_pos
  fin_cases h
  · exact ha.ne'
  · exact mul_ne_zero (by norm_num) ha.ne'
  · exact neg_ne_zero.2 ha.ne'
  · exact mul_ne_zero (neg_ne_zero.2 (by norm_num)) ha.ne'

theorem t3_off_fst_inj {h₁ h₂ : Fin 4} (he : (t3NbrOff h₁).1 = (t3NbrOff h₂).1) : h₁ = h₂ := by
  have ha := s4d_latA_pos
  fin_cases h₁ <;> fin_cases h₂ <;> simp [t3NbrOff] at he ⊢ <;> linarith

theorem t3_super_norm (k l : ℤ) (h : k ≠ 0 ∨ l ≠ 0) :
    latA ^ 2 ≤ ((k : ℝ) * latA + l * (7 / 10 * latA)) ^ 2 + ((l : ℝ) * (27 / 20 * latA)) ^ 2 := by
  have ha := s4d_latA_pos
  rcases eq_or_ne l 0 with hl | hl
  · have hk : k ≠ 0 := by tauto
    subst hl
    have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ k ^ 2 := by nlinarith [Int.one_le_abs hk, sq_abs k]
      exact_mod_cast this
    simp only [Int.cast_zero, zero_mul, add_zero, mul_pow]
    nlinarith
  · have hl1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ l ^ 2 := by nlinarith [Int.one_le_abs hl, sq_abs l]
      exact_mod_cast this
    nlinarith [sq_nonneg ((k : ℝ) * latA + l * (7 / 10 * latA)), mul_pos ha ha]

theorem t3_top_sep (w : ℝ × ℝ) (k l : ℤ) (h : k ≠ 0 ∨ l ≠ 0) :
    sepS ≤ uhsDist (w, 1) ((w.1 + (k * latA + l * (7 / 10 * latA)), w.2 + l * (27 / 20 * latA)), 1) := by
  have hn := t3_super_norm k l h
  have hc : Real.cosh sepS = 1 + latA ^ 2 / 2 := by
    rw [s4d_latA_sq, Real.cosh_eq, Real.exp_neg, s4d_exp_sepS]
    norm_num
  have hd := uhsDist_nonneg (p := (w, (1 : ℝ))) (q := ((w.1 + (k * latA + l * (7 / 10 * latA)), w.2 + l * (27 / 20 * latA)), 1))
    one_pos one_pos
  have hle : Real.cosh sepS ≤ Real.cosh (uhsDist (w, 1)
      ((w.1 + (k * latA + l * (7 / 10 * latA)), w.2 + l * (27 / 20 * latA)), 1)) := by
    rw [cosh_uhsDist one_pos one_pos, hc]
    unfold uhsCosh
    simp only
    have : (w.1 - (w.1 + (k * latA + l * (7 / 10 * latA)))) ^ 2 + (w.2 - (w.2 + l * (27 / 20 * latA))) ^ 2 +
        ((1 : ℝ) - 1) ^ 2 = ((k : ℝ) * latA + l * (7 / 10 * latA)) ^ 2 + ((l : ℝ) * (27 / 20 * latA)) ^ 2 := by
      ring
    rw [this]
    linarith
  rw [Real.cosh_le_cosh, abs_of_nonneg s4d_sepS_pos.le, abs_of_nonneg hd] at hle
  exact hle

theorem t3_rel_super {b w : ℝ × ℝ} (hb : b ∈ t3Super) (hw : w ∈ t3Super) :
    ∃ K L : ℤ, w.1 = b.1 + (K * latA + L * (7 / 10 * latA)) ∧ w.2 = b.2 + L * (27 / 20 * latA) := by
  rw [t3_mem_super] at hb hw
  obtain ⟨k₁, l₁, hb'⟩ := hb
  obtain ⟨k₂, l₂, hw'⟩ := hw
  refine ⟨k₂ - k₁, l₂ - l₁, ?_, ?_⟩
  · rw [hb', hw']
    push_cast
    ring
  · rw [hb', hw']
    push_cast
    ring

theorem t3_top_sep_plane {u u' : ℝ × ℝ} (hu : u ∈ t3Super) (hu' : u' ∈ t3Super) (hne : u ≠ u') :
    sepS ≤ uhsDist (u, 1) (u', 1) := by
  obtain ⟨K, L, h1, h2⟩ := t3_rel_super hu hu'
  have hK : K ≠ 0 ∨ L ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hne
    exact Prod.ext (by rw [h1, hc.1, hc.2]; simp) (by rw [h2, hc.2]; simp)
  have hu'eq : u' = (u.1 + (K * latA + L * (7 / 10 * latA)), u.2 + L * (27 / 20 * latA)) :=
    Prod.ext h1 h2
  rw [hu'eq]
  exact t3_top_sep u K L hK

theorem t3_plane_ne {v w : T3Net} (hvw : v ≠ w) (γ : T3Γ) : t3Plane v ≠ t3Plane w + t3Vec γ := by
  intro he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  simp only [t3Plane, t3Vec, Prod.fst_add, Prod.snd_add] at hx hy
  have ha := s4d_latA_pos
  have hr : ((v.2 : ℕ) : ℝ) - ((w.2 : ℕ) : ℝ) - 2 * ((Multiplicative.toAdd γ).2 : ℝ) = 0 := by
    have h : (((v.2 : ℕ) : ℝ) - ((w.2 : ℕ) : ℝ) - 2 * ((Multiplicative.toAdd γ).2 : ℝ)) * (27 / 20 * latA) = 0 := by
      linear_combination hy
    rcases mul_eq_zero.1 h with h | h
    · exact h
    · exfalso
      linarith
  have hs : ((v.1 : ℕ) : ℝ) - ((w.1 : ℕ) : ℝ) - 3 * ((Multiplicative.toAdd γ).1 : ℝ) = 0 := by
    have h : (((v.1 : ℕ) : ℝ) - ((w.1 : ℕ) : ℝ) - 3 * ((Multiplicative.toAdd γ).1 : ℝ)) * latA = 0 := by
      linear_combination hx - (7 / 10 * latA) * hr
    rcases mul_eq_zero.1 h with h | h
    · exact h
    · exfalso
      linarith
  have hr' : ((v.2 : ℕ) : ℤ) - ((w.2 : ℕ) : ℤ) - 2 * (Multiplicative.toAdd γ).2 = 0 := by
    exact_mod_cast hr
  have hs' : ((v.1 : ℕ) : ℤ) - ((w.1 : ℕ) : ℤ) - 3 * (Multiplicative.toAdd γ).1 = 0 := by
    exact_mod_cast hs
  apply hvw
  have := v.1.isLt
  have := w.1.isLt
  have := v.2.isLt
  have := w.2.isLt
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

noncomputable def t3NetBase (v : T3Net) : T3Pt := t3Top (t3Plane v)

noncomputable def t3NetLift : Set T3Pt := {x | ∃ (v : T3Net) (γ : T3Γ), x = γ • t3NetBase v}

theorem t3_toNat_cast (x : ℤ) (hx : 0 ≤ x) : ((x.toNat : ℕ) : ℝ) = (x : ℝ) := by
  have h : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg hx
  exact_mod_cast h

theorem t3_netLift_iff (x : T3Pt) : x ∈ t3NetLift ↔ x.1.pt.2 = 1 ∧ x.1.pt.1 ∈ t3Super := by
  constructor
  · rintro ⟨v, γ, rfl⟩
    have hpt : (γ • t3NetBase v).1.pt = (t3Plane v + t3Vec γ, 1) := rfl
    rw [hpt]
    exact ⟨rfl, t3_super_add (t3_plane_mem v) (t3_vec_mem γ)⟩
  · rintro ⟨h2, hs⟩
    rw [t3_mem_super] at hs
    obtain ⟨k, l, hk⟩ := hs
    have hk0 : 0 ≤ k % 3 := Int.emod_nonneg _ (by norm_num)
    have hl0 : 0 ≤ l % 2 := Int.emod_nonneg _ (by norm_num)
    have hk1 : ((k % 3 : ℤ) : ℝ) + 3 * ((k / 3 : ℤ) : ℝ) = k := by
      exact_mod_cast (by omega : k % 3 + 3 * (k / 3) = k)
    have hl1 : ((l % 2 : ℤ) : ℝ) + 2 * ((l / 2 : ℤ) : ℝ) = l := by
      exact_mod_cast (by omega : l % 2 + 2 * (l / 2) = l)
    refine ⟨(((⟨(k % 3).toNat, by omega⟩ : Fin 3), (⟨(l % 2).toNat, by omega⟩ : Fin 2))),
      Multiplicative.ofAdd (k / 3, l / 2), ?_⟩
    apply t3_ext
    have hpt : (Multiplicative.ofAdd (k / 3, l / 2) • t3NetBase (⟨(k % 3).toNat, by omega⟩, ⟨(l % 2).toNat, by omega⟩)).1.pt
        = (t3Plane (⟨(k % 3).toNat, by omega⟩, ⟨(l % 2).toNat, by omega⟩) + t3Vec (Multiplicative.ofAdd (k / 3, l / 2)), 1) := rfl
    rw [hpt]
    refine Prod.ext ?_ h2
    rw [hk]
    simp only [t3Plane, t3Vec, toAdd_ofAdd]
    rw [t3_toNat_cast _ hk0, t3_toNat_cast _ hl0]
    refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add]
    · linear_combination (-latA) * hk1 + (-(7 / 10 * latA)) * hl1
    · linear_combination (-(27 / 20 * latA)) * hl1

noncomputable def t3NbrPt (v : T3Net) (h : Fin 4) : T3Pt := t3Top (t3Plane v + t3NbrOff h)

theorem t3_nbr_mem (v : T3Net) (h : Fin 4) : t3NbrPt v h ∈ t3NetLift := by
  rw [t3_netLift_iff]
  exact ⟨rfl, t3_super_add (t3_plane_mem v) (t3_off_mem h)⟩

theorem t3_net_sep (v w : T3Net) (hvw : v ≠ w) (γ : T3Γ) :
    sepS ≤ dist (t3NetBase v) (γ • t3NetBase w) := by
  rw [t3_dist]
  have hpt : (γ • t3NetBase w).1.pt = (t3Plane w + t3Vec γ, 1) := rfl
  rw [hpt]
  exact t3_top_sep_plane (t3_plane_mem v) (t3_super_add (t3_plane_mem w) (t3_vec_mem γ)) (t3_plane_ne hvw γ)

abbrev T3PSp : Type := MulAction.orbitRel.Quotient T3Γ T3Pt

noncomputable def t3Quot (x : T3Pt) : T3PSp := Quotient.mk _ x

theorem t3Quot_eq_iff (x y : T3Pt) : t3Quot x = t3Quot y ↔ ∃ γ : T3Γ, γ • x = y := by
  unfold t3Quot
  rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨γ, hγ⟩
    exact ⟨γ⁻¹, by rw [← hγ, inv_smul_smul]⟩
  · rintro ⟨γ, rfl⟩
    exact ⟨γ⁻¹, inv_smul_smul γ x⟩

theorem t3_net_proj_ne {v w : T3Net} (hvw : v ≠ w) :
    t3Quot (t3NetBase v) ≠ t3Quot (t3NetBase w) := by
  intro h
  rw [t3Quot_eq_iff] at h
  obtain ⟨γ, hγ⟩ := h
  have := t3_net_sep w v hvw.symm γ
  rw [hγ, dist_self] at this
  linarith [s4d_sepS_pos]

theorem t3_nbr_sep (v : T3Net) {h₁ h₂ : Fin 4} (hne : h₁ ≠ h₂) :
    sepS ≤ dist (t3NbrPt v h₁) (t3NbrPt v h₂) := by
  rw [t3_dist]
  refine t3_top_sep_plane (t3_super_add (t3_plane_mem v) (t3_off_mem h₁))
    (t3_super_add (t3_plane_mem v) (t3_off_mem h₂)) ?_
  intro he
  apply hne
  apply t3_off_fst_inj
  exact congrArg Prod.fst (add_left_cancel he)

theorem t3_nbr_pos (v : T3Net) (h : Fin 4) : 0 < dist (t3NetBase v) (t3NbrPt v h) := by
  rw [t3_dist]
  refine lt_of_lt_of_le s4d_sepS_pos (t3_top_sep_plane (t3_plane_mem v)
    (t3_super_add (t3_plane_mem v) (t3_off_mem h)) ?_)
  intro he
  exact t3_off_fst_ne h (by simpa using congrArg Prod.fst he.symm)

theorem t3_top_invariant (γ : T3Γ) :
    (fun y => γ • y) '' {x : T3Pt | x.1.pt.2 = 1} = {x : T3Pt | x.1.pt.2 = 1} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [t3_smul_pt] using hx
  · intro hy
    refine ⟨γ⁻¹ • y, ?_, smul_inv_smul γ y⟩
    show (γ⁻¹ • y).1.pt.2 = 1
    rw [t3_smul_pt]
    exact hy

noncomputable def t3CellWc (v : T3Net) : ℝ × ℝ := ((t3Plane v).1 + latA / 2, (t3Plane v).2 + 43 / 72 * latA)

noncomputable def t3CellCenter (v : T3Net) : T3Pt := t3Pt (t3CellWc v, zPlus) t3_zMinus_le_zPlus

noncomputable def t3CellRad (v : T3Net) : ℝ := uhsDist (t3CellWc v, zPlus) (t3Plane v, 1)

noncomputable def t3CellVert (v : T3Net) : Set T3Pt := {t3NetBase v, t3NbrPt v 0, t3NbrPt v 1}

theorem t3_circ_eq :
    (0 - latA / 2) ^ 2 + (0 - 43 / 72 * latA) ^ 2 = (latA - latA / 2) ^ 2 + (0 - 43 / 72 * latA) ^ 2 ∧
    (0 - latA / 2) ^ 2 + (0 - 43 / 72 * latA) ^ 2 =
      (7 / 10 * latA - latA / 2) ^ 2 + (27 / 20 * latA - 43 / 72 * latA) ^ 2 := by
  constructor <;> ring

theorem t3_empty_circle (k l : ℤ) :
    (0 - latA / 2) ^ 2 + (0 - 43 / 72 * latA) ^ 2 ≤
      ((k : ℝ) * latA + l * (7 / 10 * latA) - latA / 2) ^ 2 + ((l : ℝ) * (27 / 20 * latA) - 43 / 72 * latA) ^ 2 := by
  have ha := s4d_latA_pos
  have ha2 : 0 < latA ^ 2 := by positivity
  have key : 0 ≤ ((k : ℝ) + 7 / 10 * l) ^ 2 - ((k : ℝ) + 7 / 10 * l) + 729 / 400 * (l : ℝ) ^ 2 - 129 / 80 * l := by
    rcases lt_trichotomy l 0 with hl | hl | hl
    · have hl' : (l : ℝ) ≤ -1 := by exact_mod_cast (show l ≤ -1 by omega)
      nlinarith [sq_nonneg ((k : ℝ) + 7 / 10 * l - 1 / 2)]
    · subst hl
      have : (0 : ℝ) ≤ (k : ℝ) * (k - 1) := by
        rcases le_or_gt k 0 with hk | hk
        · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk
          nlinarith
        · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
          nlinarith
      simp only [Int.cast_zero]
      nlinarith
    · rcases eq_or_lt_of_le (show 1 ≤ l by omega) with h1 | h1
      · subst h1
        simp only [Int.cast_one]
        have : (0 : ℝ) ≤ (k : ℝ) * (k + 2 / 5) := by
          rcases le_or_gt k (-1) with hk | hk
          · have : (k : ℝ) ≤ -1 := by exact_mod_cast hk
            nlinarith
          · have : (0 : ℝ) ≤ k := by exact_mod_cast (show 0 ≤ k by omega)
            nlinarith
        nlinarith
      · have hl' : (2 : ℝ) ≤ l := by exact_mod_cast h1
        nlinarith [sq_nonneg ((k : ℝ) + 7 / 10 * l - 1 / 2)]
  have e : ((k : ℝ) * latA + l * (7 / 10 * latA) - latA / 2) ^ 2 + ((l : ℝ) * (27 / 20 * latA) - 43 / 72 * latA) ^ 2 -
      ((0 - latA / 2) ^ 2 + (0 - 43 / 72 * latA) ^ 2) =
      latA ^ 2 * (((k : ℝ) + 7 / 10 * l) ^ 2 - ((k : ℝ) + 7 / 10 * l) + 729 / 400 * (l : ℝ) ^ 2 - 129 / 80 * l) := by
    ring
  nlinarith [mul_nonneg ha2.le key]

theorem t3_cell_empty {b w : ℝ × ℝ} (hb : b ∈ t3Super) (hw : w ∈ t3Super) :
    (b.1 - (b.1 + latA / 2)) ^ 2 + (b.2 - (b.2 + 43 / 72 * latA)) ^ 2 ≤
      (w.1 - (b.1 + latA / 2)) ^ 2 + (w.2 - (b.2 + 43 / 72 * latA)) ^ 2 := by
  obtain ⟨K, L, h1, h2⟩ := t3_rel_super hb hw
  rw [h1, h2]
  have key := t3_empty_circle K L
  ring_nf at key ⊢
  linarith

theorem t3_cell_rad_lt (b : ℝ × ℝ) :
    uhsDist ((b.1 + latA / 2, b.2 + 43 / 72 * latA), zPlus) (b, 1) < sepS := by
  have hz : (0 : ℝ) < zPlus := by unfold zPlus; norm_num
  rw [uhsDist_lt_iff hz one_pos s4d_sepS_pos.le]
  have hc : Real.cosh sepS = 25 / 24 := by
    rw [Real.cosh_eq, Real.exp_neg, s4d_exp_sepS]
    norm_num
  rw [hc]
  unfold uhsCosh zPlus
  simp only
  rw [show (b.1 + latA / 2 - b.1) ^ 2 + (b.2 + 43 / 72 * latA - b.2) ^ 2 = latA ^ 2 * (1 / 4 + (43 / 72) ^ 2) by ring,
    s4d_latA_sq]
  norm_num

theorem t3_cell_vert (v : T3Net) : ∀ p ∈ t3CellVert v, p ∈ t3NetLift ∧ p.1.pt.2 = 1 ∧
    ((p.1.pt.1.1 - (t3CellWc v).1) ^ 2 + (p.1.pt.1.2 - (t3CellWc v).2) ^ 2 =
      ((t3Plane v).1 - (t3CellWc v).1) ^ 2 + ((t3Plane v).2 - (t3CellWc v).2) ^ 2) := by
  intro p hp
  have hc := t3_circ_eq.2
  rcases hp with rfl | rfl | rfl
  · exact ⟨(t3_netLift_iff _).2 ⟨rfl, t3_plane_mem v⟩, rfl, rfl⟩
  · refine ⟨t3_nbr_mem v 0, rfl, ?_⟩
    simp only [t3NbrPt, t3Top, t3Pt, t3NbrOff, t3CellWc, Prod.fst_add, Prod.snd_add, Matrix.cons_val_zero]
    ring
  · refine ⟨t3_nbr_mem v 1, rfl, ?_⟩
    simp only [t3NbrPt, t3Top, t3Pt, t3NbrOff, t3CellWc, Prod.fst_add, Prod.snd_add, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination (-1 : ℝ) * hc

theorem t3_cell_nearest (v : T3Net) : ∀ w ∈ t3Super,
    ((t3Plane v).1 - (t3CellWc v).1) ^ 2 + ((t3Plane v).2 - (t3CellWc v).2) ^ 2 ≤
      (w.1 - (t3CellWc v).1) ^ 2 + (w.2 - (t3CellWc v).2) ^ 2 :=
  fun _ hw => t3_cell_empty (t3_plane_mem v) hw

theorem t3_cell_rad_lt_sepS (v : T3Net) : t3CellRad v < sepS := t3_cell_rad_lt (t3Plane v)

theorem t3_topShift_unique (i : ℕ) (hi : i < 2) (m : ℤ)
    (h1 : latA / 4 ≤ |7 / 10 * latA + i * (latA / 2) - m * latA|)
    (h2 : |7 / 10 * latA + i * (latA / 2) - m * latA| ≤ latA / 2) : i = 0 := by
  have ha := s4d_latA_pos
  interval_cases i
  · rfl
  · exfalso
    have e : 7 / 10 * latA + ((1 : ℕ) : ℝ) * (latA / 2) - m * latA = latA * (6 / 5 - m) := by
      push_cast
      ring
    rw [e, abs_mul, abs_of_pos ha] at h1 h2
    have h1' : 1 / 4 ≤ |(6 / 5 : ℝ) - m| := by nlinarith
    have h2' : |(6 / 5 : ℝ) - m| ≤ 1 / 2 := by nlinarith
    rcases le_or_gt m 1 with hm | hm
    · have hm' : (m : ℝ) ≤ 1 := by exact_mod_cast hm
      rw [abs_of_pos (by linarith)] at h2' h1'
      have : (0 : ℤ) < m := by
        by_contra h0
        push Not at h0
        have : (m : ℝ) ≤ 0 := by exact_mod_cast h0
        linarith
      have : (1 : ℝ) ≤ m := by exact_mod_cast this
      linarith
    · have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      rw [abs_of_neg (by linarith)] at h2'
      linarith

noncomputable def t3TopShiftOK (i : ℕ) : Prop :=
  i < 2 ∧ ∃ m : ℤ, latA / 4 ≤ |7 / 10 * latA + (i : ℝ) * (latA / 2) - m * latA| ∧
    |7 / 10 * latA + (i : ℝ) * (latA / 2) - m * latA| ≤ latA / 2

open Classical in
theorem t3_topShift_zero : (if h : ∃ i, t3TopShiftOK i then Classical.choose h else 0) = 0 := by
  split_ifs with h
  · have hspec := Classical.choose_spec h
    unfold t3TopShiftOK at hspec
    obtain ⟨hi, m, h1, h2⟩ := hspec
    exact t3_topShift_unique _ hi m h1 h2
  · rfl

theorem t3_floor_H : ⌊27 / 10 * latA / latA⌋ = 2 := by
  have ha := s4d_latA_pos
  rw [mul_div_assoc, div_self ha.ne', mul_one]
  norm_num [Int.floor_eq_iff]

noncomputable def t3CoreMass : ℝ := ∫ x in (0 : ℝ)..lenL, 4 * π * Real.sinh x ^ 2

noncomputable def t3DeepMass : ℝ := 3 * latA * (27 / 10 * latA) * (∫ z in Set.Ioi zPlus, z ^ (-3 : ℝ))

noncomputable def t3RemMass : ℝ := 10 - 6 * t3CoreMass - t3DeepMass

noncomputable def t3DeepPt : T3Pt := t3Pt ((0, 0), 2) (le_trans t3_zMinus_le_one (by norm_num))

noncomputable def t3RemPt : T3Pt := t3Pt ((0, 0), zMinus) le_rfl

theorem t3Quot_height (x y : T3Pt) (h : t3Quot x = t3Quot y) : x.1.pt.2 = y.1.pt.2 := by
  obtain ⟨γ, rfl⟩ := (t3Quot_eq_iff x y).1 h
  rw [t3_smul_pt]

@[instance_reducible] def t3Meas : MeasurableSpace T3PSp := ⊤

attribute [local instance] t3Meas

noncomputable def t3Vol : MeasureTheory.Measure T3PSp :=
  ∑ v : T3Net, ENNReal.ofReal t3CoreMass • MeasureTheory.Measure.dirac (t3Quot (t3NetBase v))
    + ENNReal.ofReal t3DeepMass • MeasureTheory.Measure.dirac (t3Quot t3DeepPt)
    + ENNReal.ofReal t3RemMass • MeasureTheory.Measure.dirac (t3Quot t3RemPt)

noncomputable def t3DeepRegion : Set T3PSp := t3Quot '' {x : T3Pt | zPlus < x.1.pt.2}

noncomputable def t3CoreRegion (v : T3Net) : Set T3PSp := {t3Quot (t3NetBase v)}

theorem t3_mem_deepRegion_iff (x : T3Pt) : t3Quot x ∈ t3DeepRegion ↔ zPlus < x.1.pt.2 := by
  constructor
  · rintro ⟨y, hy, he⟩
    have := t3Quot_height y x he
    rw [← this]
    exact hy
  · intro h
    exact ⟨x, h, rfl⟩

theorem t3_mass_nonneg : 0 ≤ t3CoreMass ∧ 0 < t3DeepMass ∧ 0 ≤ t3RemMass := by
  have hL : (0 : ℝ) ≤ lenL := s4d_lenL_pos.le
  have hcore : 0 ≤ t3CoreMass := by
    unfold t3CoreMass
    apply intervalIntegral.integral_nonneg hL
    intro u _
    positivity
  have hdeep : 0 < t3DeepMass := by
    unfold t3DeepMass
    rw [s4d_integral_Ioi_zPlus]
    have := s4d_latA_pos
    have h3 : (0 : ℝ) < 3 * latA * (27 / 10 * latA) := by positivity
    positivity
  have hrem : 0 ≤ t3RemMass := by
    unfold t3RemMass t3CoreMass t3DeepMass
    linarith [s4d_toy1_disjoint]
  exact ⟨hcore, hdeep, hrem⟩

theorem t3_vol_apply (S : Set T3PSp) : t3Vol S =
    ∑ v : T3Net, ENNReal.ofReal t3CoreMass * S.indicator 1 (t3Quot (t3NetBase v))
      + ENNReal.ofReal t3DeepMass * S.indicator 1 (t3Quot t3DeepPt)
      + ENNReal.ofReal t3RemMass * S.indicator 1 (t3Quot t3RemPt) := by
  unfold t3Vol
  simp only [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sum, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
    MeasureTheory.Measure.dirac_apply' _ MeasurableSpace.measurableSet_top, smul_eq_mul]

theorem t3_vol_core (v : T3Net) : t3Vol (t3CoreRegion v) = ENNReal.ofReal t3CoreMass := by
  rw [t3_vol_apply]
  have hdeep : (t3CoreRegion v).indicator (1 : T3PSp → ENNReal) (t3Quot t3DeepPt) = 0 := by
    rw [Set.indicator_apply_eq_zero]
    intro hm
    exfalso
    have h1 : t3Quot t3DeepPt = t3Quot (t3NetBase v) := hm
    have := t3Quot_height _ _ h1
    have hd : t3DeepPt.1.pt.2 = 2 := rfl
    have hn : (t3NetBase v).1.pt.2 = 1 := rfl
    rw [hd, hn] at this
    norm_num at this
  have hrem : (t3CoreRegion v).indicator (1 : T3PSp → ENNReal) (t3Quot t3RemPt) = 0 := by
    rw [Set.indicator_apply_eq_zero]
    intro hm
    exfalso
    have h1 : t3Quot t3RemPt = t3Quot (t3NetBase v) := hm
    have := t3Quot_height _ _ h1
    have hd : t3RemPt.1.pt.2 = zMinus := rfl
    have hn : (t3NetBase v).1.pt.2 = 1 := rfl
    rw [hd, hn] at this
    linarith [t3_zMinus_lt_one]
  have hcore : ∀ w : T3Net, (t3CoreRegion v).indicator (1 : T3PSp → ENNReal) (t3Quot (t3NetBase w)) =
      if w = v then 1 else 0 := by
    intro w
    by_cases hw : w = v
    · subst hw
      simp [t3CoreRegion]
    · simp only [hw, ite_false, Set.indicator_apply_eq_zero]
      intro hm
      exact absurd (show t3Quot (t3NetBase w) = t3Quot (t3NetBase v) from hm) (t3_net_proj_ne hw)
  simp [hcore, hdeep, hrem]

theorem t3_vol_univ : t3Vol Set.univ = ENNReal.ofReal 10 := by
  rw [t3_vol_apply]
  obtain ⟨hc, hd, hr⟩ := t3_mass_nonneg
  have e : (10 : ℝ) = 6 * t3CoreMass + t3DeepMass + t3RemMass := by
    unfold t3RemMass
    ring
  simp only [Set.indicator_univ, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_prod, Fintype.card_fin]
  rw [e, ENNReal.ofReal_add (add_nonneg (mul_nonneg (by norm_num) hc) hd.le) hr,
    ENNReal.ofReal_add (mul_nonneg (by norm_num) hc) hd.le, ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem t3_vol_deep : t3Vol t3DeepRegion = ENNReal.ofReal t3DeepMass := by
  rw [t3_vol_apply]
  have hcore : ∀ v : T3Net, t3DeepRegion.indicator (1 : T3PSp → ENNReal) (t3Quot (t3NetBase v)) = 0 := by
    intro v
    rw [Set.indicator_apply_eq_zero]
    intro hm
    exfalso
    have := (t3_mem_deepRegion_iff _).1 hm
    have hn : (t3NetBase v).1.pt.2 = 1 := rfl
    rw [hn] at this
    linarith [t3_one_lt_zPlus]
  have hdeep : t3DeepRegion.indicator (1 : T3PSp → ENNReal) (t3Quot t3DeepPt) = 1 := by
    have hm : t3Quot t3DeepPt ∈ t3DeepRegion := (t3_mem_deepRegion_iff _).2 t3_zPlus_lt_two
    rw [Set.indicator_of_mem hm]
    rfl
  have hrem : t3DeepRegion.indicator (1 : T3PSp → ENNReal) (t3Quot t3RemPt) = 0 := by
    rw [Set.indicator_apply_eq_zero]
    intro hm
    exfalso
    have := (t3_mem_deepRegion_iff _).1 hm
    have hd : t3RemPt.1.pt.2 = zMinus := rfl
    rw [hd] at this
    linarith [t3_zMinus_le_zPlus]
  simp only [hcore, hdeep, hrem, mul_zero, mul_one, Finset.sum_const_zero, zero_add, add_zero]

theorem t3_core_deep_null (v : T3Net) : t3Vol (t3CoreRegion v ∩ t3DeepRegion) = 0 := by
  have : t3CoreRegion v ∩ t3DeepRegion = ∅ := by
    ext p
    simp only [t3CoreRegion, Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
      not_and]
    rintro rfl hd
    have := (t3_mem_deepRegion_iff _).1 hd
    have hn : (t3NetBase v).1.pt.2 = 1 := rfl
    rw [hn] at this
    linarith [t3_one_lt_zPlus]
  rw [this]
  simp

theorem t3_core_ae_disjoint {v w : T3Net} (hvw : v ≠ w) :
    t3Vol (t3CoreRegion v ∩ t3CoreRegion w) = 0 := by
  have : t3CoreRegion v ∩ t3CoreRegion w = ∅ := by
    ext p
    simp only [t3CoreRegion, Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
      not_and]
    rintro rfl hd
    exact t3_net_proj_ne hvw hd
  rw [this]
  simp

abbrev T3Tet : Type := Bool × T3Net

noncomputable def t3TriVerts (t : T3Tet) : Fin 3 → T3Net :=
  if t.1 then ![(t.2.1 + 1, t.2.2), (t.2.1, t.2.2 + 1), (t.2.1 + 1, t.2.2 + 1)]
  else ![t.2, (t.2.1 + 1, t.2.2), (t.2.1, t.2.2 + 1)]

noncomputable def t3CornerAt (t : T3Tet) : Fin 4 → T3Net ⊕ Unit :=
  ![Sum.inr (), Sum.inl (t3TriVerts t 0), Sum.inl (t3TriVerts t 1), Sum.inl (t3TriVerts t 2)]

abbrev T3MEdge : Type := Unit

noncomputable def t3EdgeEnds : T3MEdge → (T3Net ⊕ Unit) × (T3Net ⊕ Unit) := fun _ => (Sum.inr (), Sum.inr ())

noncomputable def t3Forest : Finset T3MEdge := {()}

theorem t3_linkTris : ∀ v : T3Net,
    (Finset.univ.filter fun x : T3Tet × Fin 4 => t3CornerAt x.1 x.2 = Sum.inl v).card = 6 := by
  decide

theorem t3_cuspLinkTris :
    (Finset.univ.filter fun x : T3Tet × Fin 4 => t3CornerAt x.1 x.2 = Sum.inr ()).card = 12 := by
  decide

theorem t3_idealCorners : ∀ t : T3Tet,
    (Finset.univ.filter fun i : Fin 4 => (t3CornerAt t i).isRight).card = 1 := by
  decide

theorem t3_killedTets :
    (Finset.univ.filter fun _ : T3Tet => ∃ _ : Fin 4, (() : T3MEdge) ∈ t3Forest).card = 12 := by
  decide

theorem t3_forestFin_card :
    (t3Forest.filter fun e => (t3EdgeEnds e).1.isLeft = true ∧ (t3EdgeEnds e).2.isLeft = true).card = 0 := by
  decide

theorem t3_tet_card : Fintype.card T3Tet = 12 := by
  decide

theorem t3_null_meas (S : Set T3PSp) (μ : MeasureTheory.Measure T3PSp) :
    MeasureTheory.NullMeasurableSet S μ :=
  (show MeasurableSet S from MeasurableSpace.measurableSet_top).nullMeasurableSet

theorem t3_proj_ne_of_height (x y : T3Pt) (h : x.1.pt.2 ≠ y.1.pt.2) : t3Quot x ≠ t3Quot y := by
  intro he
  exact h (t3Quot_height x y he)

theorem t3_vec_ge (g : T3Γ) (hg : g ≠ 1) : (3 * latA) ^ 2 ≤ (t3Vec g).1 ^ 2 + (t3Vec g).2 ^ 2 := by
  have ha := s4d_latA_pos
  set m := (Multiplicative.toAdd g).1 with hm0
  set n := (Multiplicative.toAdd g).2 with hn0
  have hne : m ≠ 0 ∨ n ≠ 0 := by
    by_contra h
    push Not at h
    apply hg
    have : Multiplicative.toAdd g = (0 : ℤ × ℤ) := Prod.ext h.1 h.2
    simpa using congrArg Multiplicative.ofAdd this
  simp only [t3Vec, ← hm0, ← hn0]
  have key : (9 : ℝ) ≤ (3 * (m : ℝ) + 7 / 5 * n) ^ 2 + 729 / 100 * (n : ℝ) ^ 2 := by
    rcases eq_or_ne n 0 with hn | hn
    · have hm : m ≠ 0 := by tauto
      rw [hn]
      have : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
        have : (1 : ℤ) ≤ m ^ 2 := by nlinarith [Int.one_le_abs hm, sq_abs m]
        exact_mod_cast this
      simp only [Int.cast_zero]
      nlinarith
    · rcases le_or_gt 2 |n| with h2 | h2
      · have : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
          have : (4 : ℤ) ≤ n ^ 2 := by nlinarith [sq_abs n]
          exact_mod_cast this
        nlinarith [sq_nonneg (3 * (m : ℝ) + 7 / 5 * n)]
      · have hn1 : n = 1 ∨ n = -1 := by
          have := Int.one_le_abs hn
          rcases abs_cases n with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
        rcases hn1 with h | h <;> rw [h]
        · rcases le_or_gt 0 m with hm | hm
          · have : (0 : ℝ) ≤ m := by exact_mod_cast hm
            push_cast
            nlinarith
          · have : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
            push_cast
            nlinarith
        · rcases le_or_gt m 0 with hm | hm
          · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm
            push_cast
            nlinarith
          · have : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
            push_cast
            nlinarith
  have e : ((m : ℝ) * (3 * latA) + n * (7 / 5 * latA)) ^ 2 + ((n : ℝ) * (27 / 10 * latA)) ^ 2 =
      latA ^ 2 * ((3 * (m : ℝ) + 7 / 5 * n) ^ 2 + 729 / 100 * (n : ℝ) ^ 2) := by
    ring
  rw [e]
  nlinarith [mul_pos ha ha]

theorem t3_no_short (g : T3Γ) (hg : g ≠ 1) (x : T3Pt) (hx : x.1.pt.2 ≤ 1) : sepS ≤ dist (g • x) x := by
  have ha2 := s4d_latA_sq
  have hz := t3_pos x
  have hv := t3_vec_ge g hg
  have hc : Real.cosh sepS = 1 + latA ^ 2 / 2 := by
    rw [ha2, Real.cosh_eq, Real.exp_neg, s4d_exp_sepS]
    norm_num
  have hd : 0 ≤ dist (g • x) x := dist_nonneg
  have hle : Real.cosh sepS ≤ Real.cosh (dist (g • x) x) := by
    rw [dist_comm, t3_para_disp g (t3Vec g) (fun _ => rfl) x, hc]
    have hz2 : x.1.pt.2 ^ 2 ≤ 1 := by nlinarith
    have hpos : 0 < 2 * x.1.pt.2 ^ 2 := by positivity
    rw [add_le_add_iff_left, div_le_div_iff₀ (by norm_num) hpos]
    nlinarith [mul_pos (s4d_latA_pos) (s4d_latA_pos)]
  rw [Real.cosh_le_cosh, abs_of_nonneg s4d_sepS_pos.le, abs_of_nonneg hd] at hle
  exact hle

end LinearVolumeBound
