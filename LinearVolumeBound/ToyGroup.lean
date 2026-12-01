module
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# 玩具群 SL(2,ℤ)×ℤ³ 与群层的引理

玩具模型的群 `ToyΓ` 取 $SL(2,\mathbb Z)\times\mathbb Z^3$，度量是离散的（不同点距离为 $\log 3$），作用是左乘。
本文件给出群、离散度量、有理同调映射、提升轴对 $X=(M,1)$、$Y=\gamma X\gamma^{-1}$ 的定义，以及它们的代数引理：
矩阵幂公式、$X^n$ 与 $Y^n$ 不交换、$A=X^nY^{-n}$ 与 $B=Y^{-n}AY^n$ 不交换、不动点集相等推出交换。
`PremisesToy.lean` 用这些引理证明玩具模型满足前提结构。
-/

@[expose] public section

namespace LinearVolumeBound

abbrev ToyΓ : Type := Matrix.SpecialLinearGroup (Fin 2) ℤ × Multiplicative (Fin 3 → ℤ)

noncomputable instance toyDiscMetric : MetricSpace ToyΓ where
  dist x y := if x = y then 0 else Real.log 3
  dist_self x := by simp
  dist_comm x y := by
    by_cases h : x = y
    · subst h
      rfl
    · simp [h, Ne.symm h]
  dist_triangle x y z := by
    show (if x = z then (0 : ℝ) else Real.log 3) ≤
      (if x = y then (0 : ℝ) else Real.log 3) + (if y = z then (0 : ℝ) else Real.log 3)
    have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
    split_ifs <;> first | linarith | simp_all
  eq_of_dist_eq_zero := by
    intro x y h
    by_contra hne
    have h' : (if x = y then (0 : ℝ) else Real.log 3) = 0 := h
    simp only [hne, ite_false] at h'
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 3)]

theorem toyDist_eq (x y : ToyΓ) : dist x y = if x = y then 0 else Real.log 3 := rfl

theorem toyDist_le_log3 (x y : ToyΓ) : dist x y ≤ Real.log 3 := by
  rw [toyDist_eq]
  split_ifs
  · exact (Real.log_pos (by norm_num)).le
  · exact le_rfl

theorem toyDist_mul_eq_log3 {g : ToyΓ} (x : ToyΓ) (hg : g ≠ 1) : dist (g * x) x = Real.log 3 := by
  rw [toyDist_eq]
  split_ifs with h
  · exact absurd (mul_eq_right.1 h) hg
  · rfl

theorem toyDist_mul_eq_one_of_lt {g x : ToyΓ} (h : dist (g * x) x < Real.log 3) : g = 1 := by
  by_contra hg
  rw [toyDist_mul_eq_log3 x hg] at h
  exact lt_irrefl _ h

theorem toyDist_ne {a b : ToyΓ} (h : a ≠ b) : dist a b = Real.log 3 := by
  simp [toyDist_eq, h]

theorem toy_commute_of_dist_lt {g h x : ToyΓ} (hg : dist (g * x) x < Real.log 3)
    (_hh : dist (h * x) x < Real.log 3) : Commute g h := by
  rw [toyDist_mul_eq_one_of_lt hg]
  exact Commute.one_left h

theorem toy_log3_le_max {g h : ToyΓ} (hc : ¬ Commute g h) (x : ToyΓ) {μ : ℝ} (hμ : μ ≤ Real.log 3) :
    μ ≤ max (dist (g * x) x) (dist (h * x) x) := by
  have hg : g ≠ 1 := by
    rintro rfl
    exact hc (Commute.one_left h)
  rw [toyDist_mul_eq_log3 x hg]
  exact hμ.trans (le_max_left _ _)

theorem toyIso : IsIsometricSMul ToyΓ ToyΓ :=
  ⟨fun g => Isometry.of_dist_eq fun x y => by
    show (if g * x = g * y then (0:ℝ) else Real.log 3) = (if x = y then (0:ℝ) else Real.log 3)
    simp⟩

abbrev toyBdryAct : MulAction ToyΓ ToyΓ := MulAction.compHom ToyΓ MulAut.conj

noncomputable def toyPiCast : (Fin 3 → ℤ) →+ (Fin 3 → ℚ) where
  toFun f k := (f k : ℚ)
  map_zero' := by
    ext k
    simp
  map_add' f g := by
    ext k
    simp

noncomputable def toyHur : ToyΓ →* Multiplicative (Fin 3 → ℚ) :=
  toyPiCast.toMultiplicative.comp (MonoidHom.snd _ _)

theorem toyHur_span :
    Submodule.span ℚ (Set.range fun g : ToyΓ => Multiplicative.toAdd (toyHur g)) = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun ℚ (Fin 3)).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨k, rfl⟩
  exact ⟨(1, Multiplicative.ofAdd (Pi.single k 1)), by ext j; simp [toyHur, toyPiCast, Pi.single_apply]⟩

def toyM : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 2; 0, 1], by simp [Matrix.det_fin_two_of]⟩

def toyN : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 0; 2, 1], by simp [Matrix.det_fin_two_of]⟩

def toyX : ToyΓ := (toyM, 1)

def toyG : ToyΓ := (toyN, 1)

theorem toyM_pow_coe (n : ℕ) :
    ((toyM ^ n : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, 2 * (n : ℤ); 0, 1] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toyM, Matrix.mul_apply, Fin.sum_univ_two]
    ring

theorem toyY_coe :
    ((toyG * toyX * toyG⁻¹ : ToyΓ).1 : Matrix (Fin 2) (Fin 2) ℤ) = !![-3, 2; -8, 5] := by
  rw [Prod.fst_mul, Prod.fst_mul, Prod.fst_inv, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
  simp [toyG, toyX, toyM, toyN, Matrix.adjugate_fin_two]

theorem toyY_pow_coe (n : ℕ) :
    (((toyG * toyX * toyG⁻¹) ^ n : ToyΓ).1 : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1 - 4 * (n : ℤ), 2 * (n : ℤ); -8 * (n : ℤ), 1 + 4 * (n : ℤ)] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, Prod.fst_mul, Matrix.SpecialLinearGroup.coe_mul, ih, toyY_coe]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem toyX_pow_not_commute (n : ℕ) (hn : 1 ≤ n) :
    ¬ Commute (toyX ^ n) ((toyG * toyX * toyG⁻¹) ^ n) := by
  intro h
  have hX : ((toyX ^ n).1 : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 2 * (n : ℤ); 0, 1] := by
    rw [show (toyX ^ n).1 = toyM ^ n from map_pow (MonoidHom.fst _ _) toyX n]
    exact toyM_pow_coe n
  have h0 := congrArg (fun g : ToyΓ => ((g.1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h.eq
  simp only [Prod.fst_mul, Matrix.SpecialLinearGroup.coe_mul] at h0
  rw [hX, toyY_pow_coe] at h0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h0
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  nlinarith

theorem toyX_ne_toyY : toyX ≠ toyG * toyX * toyG⁻¹ := by
  intro h
  have hc := toyX_pow_not_commute 1 le_rfl
  rw [pow_one, pow_one] at hc
  exact hc (h ▸ Commute.refl toyX)

theorem toyY_pow_inv_coe (n : ℕ) :
    ((((toyG * toyX * toyG⁻¹) ^ n)⁻¹ : ToyΓ).1 : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1 + 4 * (n : ℤ), -(2 * (n : ℤ)); 8 * (n : ℤ), 1 - 4 * (n : ℤ)] := by
  rw [Prod.fst_inv, Matrix.SpecialLinearGroup.coe_inv, toyY_pow_coe, Matrix.adjugate_fin_two]
  simp

def toyKerA (n : ℕ) : ToyΓ := toyX ^ n * ((toyG * toyX * toyG⁻¹) ^ n)⁻¹

def toyKerB (n : ℕ) : ToyΓ := ((toyG * toyX * toyG⁻¹) ^ n)⁻¹ * toyKerA n * (toyG * toyX * toyG⁻¹) ^ n

theorem toy_not_commute_kerAB (n : ℕ) (hn : 1 ≤ n) : ¬ Commute (toyKerA n) (toyKerB n) := by
  unfold toyKerB toyKerA
  intro h
  have hB : ((toyG * toyX * toyG⁻¹) ^ n)⁻¹ * (toyX ^ n * ((toyG * toyX * toyG⁻¹) ^ n)⁻¹) *
      (toyG * toyX * toyG⁻¹) ^ n = ((toyG * toyX * toyG⁻¹) ^ n)⁻¹ * toyX ^ n := by
    group
  rw [hB] at h
  have hX : ((toyX ^ n).1 : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 2 * (n : ℤ); 0, 1] := by
    rw [show (toyX ^ n).1 = toyM ^ n from map_pow (MonoidHom.fst _ _) toyX n]
    exact toyM_pow_coe n
  have h0 := congrArg (fun g : ToyΓ => ((g.1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h.eq
  simp only [Prod.fst_mul, Matrix.SpecialLinearGroup.coe_mul] at h0
  rw [hX, toyY_pow_inv_coe] at h0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h0
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 1) hn' 3]

def toyFix (g : ToyΓ) : Set ToyΓ := @MulAction.fixedBy ToyΓ ToyΓ _ toyBdryAct g

theorem toy_commute_of_fixedBy {A B : ToyΓ} (h : toyFix B = toyFix A) : Commute A B := by
  have hA : A ∈ toyFix A := by
    show A * A * A⁻¹ = A
    simp
  rw [← h] at hA
  have hc : B * A * B⁻¹ = A := hA
  exact (mul_inv_eq_iff_eq_mul.1 hc).symm

theorem toy_fix_ne (n : ℕ) (hn : 1 ≤ n) : toyFix (toyKerB n) ≠ toyFix (toyKerA n) :=
  fun h => toy_not_commute_kerAB n hn (toy_commute_of_fixedBy h)
