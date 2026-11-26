module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# 标准事实用到的平面晶格与球面对象

`GeomStandard`（`KnotPremises.lean`）的字段是教科书事实的一般形式。本文件给出这些字段提到的具体对象：

- 平面晶格 `latticeOf`、覆盖关系 `CoversWithin`、覆盖半径平方 `covRadSq`、三角形外接圆半径平方 `triCircumRadSq`；
- 单位球面上的开球冠 `sphCap` 与球面面积测度 `sphereArea`，球面透镜面积公式 `lensFormula`；
- `SphereFacts`：关于 `sphereArea` 的三条标准事实（球冠面积、透镜面积、透镜面积随冠心角距单调），与纽结数据无关；
- 两条与纽结无关的计数引理：有限测度下的容斥下界 `bonferroni_two`，对称关系的有序对计数为偶数 `even_card_offDiag_symm`。

另外证了平面晶格那条标准事实本身（`lattice_covers_circumradius`），只供玩具模型满足 `GeomStandard` 用；主链照验证者的裁定
把它当给定。

约定值：`covRadSq S` 在没有任何 `R2` 覆盖时取 `sInf ∅ = 0`；本项目只对平面晶格取它，晶格总有有限的覆盖半径。
`sphCap e α` 在 `e = 0` 时按 `angle x 0 = π/2` 计算；`GeomStandard` 的球冠字段都要求冠心方向非零。
-/

@[expose] public section

namespace LinearVolumeBound

open Real MeasureTheory

/-! ### 平面晶格 -/

/-- 平面上以 `b₁`、`b₂` 为基的晶格 $\{kb_1+lb_2:k,l\in\mathbb Z\}$。 -/
def latticeOf (b₁ b₂ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {y | ∃ k l : ℤ, y = ((k : ℝ) * b₁.1 + l * b₂.1, (k : ℝ) * b₁.2 + l * b₂.2)}

/-- 平面上每一点到点集 `S` 中某点的距离平方都不超过 `R2`。 -/
def CoversWithin (S : Set (ℝ × ℝ)) (R2 : ℝ) : Prop :=
  ∀ z : ℝ × ℝ, ∃ y ∈ S, (z.1 - y.1) ^ 2 + (z.2 - y.2) ^ 2 ≤ R2

/-- 点集 `S` 的覆盖半径的平方：使 `CoversWithin S R2` 成立的非负 `R2` 的下确界。 -/
noncomputable def covRadSq (S : Set (ℝ × ℝ)) : ℝ := sInf {R2 | 0 ≤ R2 ∧ CoversWithin S R2}

/-- 顶点为 $0$、$b_1$、$b_2$ 的三角形的外接圆半径平方 $\frac{|b_1|^2|b_2|^2|b_1-b_2|^2}{4\det(b_1,b_2)^2}$。 -/
noncomputable def triCircumRadSq (b₁ b₂ : ℝ × ℝ) : ℝ :=
  (b₁.1 ^ 2 + b₁.2 ^ 2) * (b₂.1 ^ 2 + b₂.2 ^ 2) * ((b₁.1 - b₂.1) ^ 2 + (b₁.2 - b₂.2) ^ 2) /
    (4 * (b₁.1 * b₂.2 - b₁.2 * b₂.1) ^ 2)

/-- 覆盖半径平方不超过任一覆盖距离平方。 -/
theorem covRadSq_le {S : Set (ℝ × ℝ)} {R2 : ℝ} (h0 : 0 ≤ R2) (h : CoversWithin S R2) : covRadSq S ≤ R2 :=
  csInf_le ⟨0, fun _ hx => hx.1⟩ ⟨h0, h⟩

/-- 点集变大，覆盖关系保持。 -/
theorem CoversWithin.mono {S T : Set (ℝ × ℝ)} (hST : S ⊆ T) {R2 : ℝ} (h : CoversWithin S R2) :
    CoversWithin T R2 := by
  intro z
  obtain ⟨y, hy, hd⟩ := h z
  exact ⟨y, hST hy, hd⟩

/-- 第二个基向量加上第一个基向量的整数倍，得到的晶格包含于原晶格。 -/
theorem latticeOf_shift (p x h : ℝ) (j : ℤ) : latticeOf (p, 0) (x + j * p, h) ⊆ latticeOf (p, 0) (x, h) := by
  rintro y ⟨k, l, rfl⟩
  refine ⟨k + l * j, l, ?_⟩
  push_cast
  ext <;> simp only <;> ring

/-- 基为 $(p,0)$、$(y,h)$ 时，三角形 $(0,(p,0),(y,h))$ 的外接圆半径平方是 $\frac{(h^2+y^2)(h^2+(p-y)^2)}{4h^2}$。 -/
theorem triCircumRadSq_basis {p y h : ℝ} (hp : p ≠ 0) (hh : h ≠ 0) :
    triCircumRadSq (p, 0) (y, h) = (h ^ 2 + y ^ 2) * (h ^ 2 + (p - y) ^ 2) / (4 * h ^ 2) := by
  unfold triCircumRadSq
  field_simp
  ring

/-- 三角形 $(0,b_1,b_2)$ 里的点（重心坐标 $1-\sigma-\tau,\sigma,\tau$ 非负）到某个顶点的距离平方不超过外接圆半径平方。
外接圆心 $O$ 满足 $2\langle O,b_i\rangle=|b_i|^2$；$\sum\lambda_i|w-v_i|^2=|O|^2-|w-O|^2$ 给出结论。 -/
private theorem n3g_triangle_vertex_near {a₁ a₂ c₁ c₂ σ τ : ℝ} (hΔ : a₁ * c₂ - a₂ * c₁ ≠ 0)
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hστ : σ + τ ≤ 1) :
    let w₁ := σ * a₁ + τ * c₁
    let w₂ := σ * a₂ + τ * c₂
    let R2 := triCircumRadSq (a₁, a₂) (c₁, c₂)
    w₁ ^ 2 + w₂ ^ 2 ≤ R2 ∨ (w₁ - a₁) ^ 2 + (w₂ - a₂) ^ 2 ≤ R2 ∨ (w₁ - c₁) ^ 2 + (w₂ - c₂) ^ 2 ≤ R2 := by
  intro w₁ w₂ R2
  set Δ := a₁ * c₂ - a₂ * c₁ with hΔdef
  set O₁ := ((a₁ ^ 2 + a₂ ^ 2) * c₂ - (c₁ ^ 2 + c₂ ^ 2) * a₂) / (2 * Δ) with hO₁
  set O₂ := (a₁ * (c₁ ^ 2 + c₂ ^ 2) - c₁ * (a₁ ^ 2 + a₂ ^ 2)) / (2 * Δ) with hO₂
  have e1 : 2 * (O₁ * a₁ + O₂ * a₂) = a₁ ^ 2 + a₂ ^ 2 := by
    rw [hO₁, hO₂]
    field_simp
    ring
  have e2 : 2 * (O₁ * c₁ + O₂ * c₂) = c₁ ^ 2 + c₂ ^ 2 := by
    rw [hO₁, hO₂]
    field_simp
    ring
  have eR : R2 = O₁ ^ 2 + O₂ ^ 2 := by
    show triCircumRadSq (a₁, a₂) (c₁, c₂) = O₁ ^ 2 + O₂ ^ 2
    unfold triCircumRadSq
    rw [hO₁, hO₂]
    simp only
    rw [← hΔdef]
    field_simp
    ring
  have key : (1 - σ - τ) * (w₁ ^ 2 + w₂ ^ 2) + σ * ((w₁ - a₁) ^ 2 + (w₂ - a₂) ^ 2) +
      τ * ((w₁ - c₁) ^ 2 + (w₂ - c₂) ^ 2) = R2 - ((w₁ - O₁) ^ 2 + (w₂ - O₂) ^ 2) := by
    rw [eR]
    simp only [w₁, w₂]
    linear_combination (-σ) * e1 + (-τ) * e2
  by_contra hcon
  push Not at hcon
  obtain ⟨h0, h1, h2⟩ := hcon
  have hsq : 0 ≤ (w₁ - O₁) ^ 2 + (w₂ - O₂) ^ 2 := by positivity
  have hsum : (1 - σ - τ) * (w₁ ^ 2 + w₂ ^ 2 - R2) + σ * ((w₁ - a₁) ^ 2 + (w₂ - a₂) ^ 2 - R2) +
      τ * ((w₁ - c₁) ^ 2 + (w₂ - c₂) ^ 2 - R2) = -((w₁ - O₁) ^ 2 + (w₂ - O₂) ^ 2) := by
    linear_combination key
  have p0 := mul_nonneg (show (0 : ℝ) ≤ 1 - σ - τ by linarith) (sub_nonneg.2 h0.le)
  have p1 := mul_nonneg hσ (sub_nonneg.2 h1.le)
  have p2 := mul_nonneg hτ (sub_nonneg.2 h2.le)
  have q0 : (1 - σ - τ) * (w₁ ^ 2 + w₂ ^ 2 - R2) = 0 := by linarith
  have q1 : σ * ((w₁ - a₁) ^ 2 + (w₂ - a₂) ^ 2 - R2) = 0 := by linarith
  have q2 : τ * ((w₁ - c₁) ^ 2 + (w₂ - c₂) ^ 2 - R2) = 0 := by linarith
  have r0 := (mul_eq_zero.1 q0).resolve_right (by linarith)
  have r1 := (mul_eq_zero.1 q1).resolve_right (by linarith)
  have r2 := (mul_eq_zero.1 q2).resolve_right (by linarith)
  linarith

/-- 平面晶格的覆盖半径不超过剖分三角形 $(0,b_1,b_2)$ 的外接圆半径：`GeomStandard.lattice_cover` 那条标准事实本身。
对任意基成立，不要求三角形不钝。 -/
theorem lattice_covers_circumradius (b₁ b₂ : ℝ × ℝ) (hΔ : b₁.1 * b₂.2 - b₁.2 * b₂.1 ≠ 0) :
    CoversWithin (latticeOf b₁ b₂) (triCircumRadSq b₁ b₂) := by
  obtain ⟨a₁, a₂⟩ := b₁
  obtain ⟨c₁, c₂⟩ := b₂
  simp only at hΔ
  intro z
  obtain ⟨z₁, z₂⟩ := z
  set Δ := a₁ * c₂ - a₂ * c₁ with hΔdef
  set s := (z₁ * c₂ - z₂ * c₁) / Δ with hs
  set t := (a₁ * z₂ - a₂ * z₁) / Δ with ht
  have hz₁ : s * a₁ + t * c₁ = z₁ := by
    rw [hs, ht]
    field_simp
    ring
  have hz₂ : s * a₂ + t * c₂ = z₂ := by
    rw [hs, ht]
    field_simp
    ring
  set k := ⌊s⌋ with hk
  set l := ⌊t⌋ with hl
  have hσ0 : 0 ≤ s - k := by linarith [Int.floor_le s]
  have hσ1 : s - k < 1 := by linarith [Int.lt_floor_add_one s]
  have hτ0 : 0 ≤ t - l := by linarith [Int.floor_le t]
  have hτ1 : t - l < 1 := by linarith [Int.lt_floor_add_one t]
  rcases le_or_gt (s - k + (t - l)) 1 with hle | hgt
  · rcases n3g_triangle_vertex_near (σ := s - k) (τ := t - l) hΔ hσ0 hτ0 hle with h | h | h
    · refine ⟨_, ⟨k, l, rfl⟩, ?_⟩
      simp only
      rw [← hz₁, ← hz₂]
      convert h using 2 <;> ring
    · refine ⟨_, ⟨k + 1, l, rfl⟩, ?_⟩
      simp only
      push_cast
      rw [← hz₁, ← hz₂]
      convert h using 2 <;> ring
    · refine ⟨_, ⟨k, l + 1, rfl⟩, ?_⟩
      simp only
      push_cast
      rw [← hz₁, ← hz₂]
      convert h using 2 <;> ring
  · rcases n3g_triangle_vertex_near (σ := 1 - (s - k)) (τ := 1 - (t - l)) hΔ (by linarith) (by linarith)
      (by linarith) with h | h | h
    · refine ⟨_, ⟨k + 1, l + 1, rfl⟩, ?_⟩
      simp only
      push_cast
      rw [← hz₁, ← hz₂]
      convert h using 2 <;> ring
    · refine ⟨_, ⟨k, l + 1, rfl⟩, ?_⟩
      simp only
      push_cast
      rw [← hz₁, ← hz₂]
      convert h using 2 <;> ring
    · refine ⟨_, ⟨k + 1, l, rfl⟩, ?_⟩
      simp only
      push_cast
      rw [← hz₁, ← hz₂]
      convert h using 2 <;> ring

/-- 锚点：$(1,0)$ 属于整数晶格 $\mathbb Z^2$，$(1/2,0)$ 不属于。 -/
theorem latticeOf_anchor :
    ((1 : ℝ), (0 : ℝ)) ∈ latticeOf (1, 0) (0, 1) ∧ ((1 / 2 : ℝ), (0 : ℝ)) ∉ latticeOf (1, 0) (0, 1) := by
  constructor
  · exact ⟨1, 0, by simp⟩
  · rintro ⟨k, l, h⟩
    simp only [Prod.mk.injEq, mul_one, mul_zero, add_zero, zero_add] at h
    have hk : (k : ℝ) = 1 / 2 := h.1.symm
    have h2 : (2 * k : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * (k : ℝ)) = 1)
    omega

/-- 锚点：单位正方形对角剖分的三角形 $(0,(1,0),(0,1))$ 外接圆半径平方为 $1/2$。 -/
theorem triCircumRadSq_anchor : triCircumRadSq (1, 0) (0, 1) = 1 / 2 := by
  unfold triCircumRadSq
  norm_num

/-- 锚点：整数晶格 $\mathbb Z^2$ 的覆盖半径平方恰为 $1/2$（上界由外接圆，下界由点 $(1/2,1/2)$）。 -/
theorem covRadSq_anchor : covRadSq (latticeOf (1, 0) (0, 1)) = 1 / 2 := by
  have hcov : CoversWithin (latticeOf (1, 0) (0, 1)) (1 / 2) := by
    have := lattice_covers_circumradius (1, 0) (0, 1) (by norm_num)
    rwa [triCircumRadSq_anchor] at this
  apply le_antisymm (covRadSq_le (by norm_num) hcov)
  have hne : Set.Nonempty {R2 : ℝ | 0 ≤ R2 ∧ CoversWithin (latticeOf (1, 0) (0, 1)) R2} :=
    ⟨1 / 2, by norm_num, hcov⟩
  unfold covRadSq
  apply le_csInf hne
  rintro R2 ⟨-, hR⟩
  obtain ⟨y, ⟨k, l, rfl⟩, hd⟩ := hR (1 / 2, 1 / 2)
  simp only [mul_one, mul_zero, add_zero, zero_add] at hd
  have hk : 1 / 4 ≤ (1 / 2 - (k : ℝ)) ^ 2 := by
    rcases le_or_gt k 0 with h | h
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast h
      nlinarith
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h
      nlinarith
  have hl : 1 / 4 ≤ (1 / 2 - (l : ℝ)) ^ 2 := by
    rcases le_or_gt l 0 with h | h
    · have : (l : ℝ) ≤ 0 := by exact_mod_cast h
      nlinarith
    · have : (1 : ℝ) ≤ l := by exact_mod_cast h
      nlinarith
  linarith

/-! ### 单位球面 -/

/-- 单位球面上冠心方向为 `e`、角半径为 `α` 的开球冠 $\{x:|x|=1,\ \angle(x,e)<\alpha\}$。 -/
def sphCap (e : EuclideanSpace ℝ (Fin 3)) (α : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ‖x‖ = 1 ∧ InnerProductGeometry.angle x e < α}

/-- 单位球面的面积测度：Mathlib 的 `Measure.toSphere`（锥测度，球面集合 $A$ 的面积等于 $3$ 乘以 $A$ 上方单位锥的体积），
推到 $\mathbb R^3$ 上。 -/
noncomputable def sphereArea : Measure (EuclideanSpace ℝ (Fin 3)) :=
  (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.map Subtype.val

/-- 球冠可测。 -/
theorem measurableSet_sphCap (e : EuclideanSpace ℝ (Fin 3)) (α : ℝ) : MeasurableSet (sphCap e α) := by
  have hang : Measurable fun x : EuclideanSpace ℝ (Fin 3) => InnerProductGeometry.angle x e := by
    unfold InnerProductGeometry.angle
    fun_prop
  exact (measurableSet_eq_fun (by fun_prop) measurable_const).inter (measurableSet_lt hang measurable_const)

/-- 锚点：单位球面的总面积为 $4\pi$（两个方向由等式同时给出）。 -/
theorem sphereArea_univ : sphereArea Set.univ = ENNReal.ofReal (4 * π) := by
  unfold sphereArea
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ,
    Measure.toSphere_apply_univ, EuclideanSpace.volume_ball_fin_three]
  rw [finrank_euclideanSpace, Fintype.card_fin]
  rw [ENNReal.ofReal_one, one_pow, one_mul]
  rw [show ((3 : ℕ) : ENNReal) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

instance : IsFiniteMeasure sphereArea := ⟨by rw [sphereArea_univ]; exact ENNReal.ofReal_lt_top⟩

/-- 冠心角距不小于 $2\alpha$ 的两个角半径 $\alpha$ 的开球冠不交（角的三角不等式），交集面积为 $0$。 -/
theorem sphCap_inter_eq_empty {e f : EuclideanSpace ℝ (Fin 3)} {α : ℝ}
    (h : 2 * α ≤ InnerProductGeometry.angle e f) : sphCap e α ∩ sphCap f α = ∅ := by
  ext x
  simp only [sphCap, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨-, hxe⟩, ⟨-, hxf⟩⟩
  have := InnerProductGeometry.angle_le_angle_add_angle e x f
  rw [InnerProductGeometry.angle_comm e x] at this
  linarith

/-- 锚点：以 $e_3$ 为冠心、角半径 $\pi/2$ 的开球冠含 $e_3$，不含 $-e_3$。 -/
theorem sphCap_anchor :
    EuclideanSpace.single 2 1 ∈ sphCap (EuclideanSpace.single 2 1) (π / 2) ∧
      -EuclideanSpace.single 2 1 ∉ sphCap (EuclideanSpace.single 2 1) (π / 2) := by
  have hne : (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    intro h
    have := congrArg (fun x => x 2) h
    simp at this
  constructor
  · refine ⟨by simp, ?_⟩
    rw [InnerProductGeometry.angle_self hne]
    linarith [Real.pi_pos]
  · rintro ⟨-, h⟩
    rw [InnerProductGeometry.angle_neg_left, InnerProductGeometry.angle_self hne] at h
    linarith [Real.pi_pos]

/-- 两个角半径 $\alpha\in(0,\pi/2)$ 的球冠在冠心角距 $\vartheta$ 时的交集面积公式：$\vartheta<2\alpha$ 时为
$2\pi-4\cos\alpha\arccos\frac{\tan(\vartheta/2)}{\tan\alpha}-4\arcsin\frac{\sin(\vartheta/2)}{\sin\alpha}$（Gauss–Bonnet 公式），
否则为 $0$。 -/
noncomputable def lensFormula (α ϑ : ℝ) : ℝ :=
  if ϑ < 2 * α then
    2 * π - 4 * Real.cos α * Real.arccos (Real.tan (ϑ / 2) / Real.tan α) -
      4 * Real.arcsin (Real.sin (ϑ / 2) / Real.sin α)
  else 0

/-- 锚点：$\alpha=\pi/4$ 时，冠心角距 $0$ 的值是整个球冠面积 $2\pi(1-\cos\alpha)$，冠心角距 $\pi/2$ 的值为 $0$。 -/
theorem lensFormula_anchor :
    lensFormula (π / 4) 0 = 2 * π * (1 - Real.cos (π / 4)) ∧ lensFormula (π / 4) (π / 2) = 0 := by
  constructor
  · have hc : (0 : ℝ) < 2 * (π / 4) := by linarith [Real.pi_pos]
    unfold lensFormula
    simp only [hc, ↓reduceIte, zero_div, Real.tan_zero, Real.sin_zero, Real.arccos_zero, Real.arcsin_zero]
    ring
  · have hc : ¬ π / 2 < 2 * (π / 4) := by linarith
    unfold lensFormula
    simp only [hc, ↓reduceIte]

/-- 关于单位球面面积测度 `sphereArea` 的标准事实，与纽结数据无关。`GeomStandard` 以字段 `sphere` 包含它；
玩具模型的见证以它为前提，它写对与否靠对照教科书，不靠玩具模型。 -/
structure SphereFacts : Prop where
  /-- 标准事实（Archimedes）：角半径 $\alpha\in[0,\pi]$ 的球冠面积为 $2\pi(1-\cos\alpha)$。出处：Archimedes《论球与圆柱》
  第 I 卷命题 42、43（编号依版本，待查）。 -/
  cap_area : ∀ e : EuclideanSpace ℝ (Fin 3), e ≠ 0 → ∀ α : ℝ, 0 ≤ α → α ≤ π →
    sphereArea (sphCap e α) = ENNReal.ofReal (2 * π * (1 - Real.cos α))
  /-- 标准事实：两个角半径 $\alpha\in(0,\pi/2)$ 的球冠的交集面积等于 `lensFormula`（冠心角距小于 $2\alpha$ 时由
  Gauss–Bonnet 公式、小圆的测地曲率与直角球面三角形的边角关系算出，否则两球冠不交）。出处：M. P. do Carmo,
  *Differential Geometry of Curves and Surfaces*，第 4-5 节（Gauss–Bonnet 定理），节号待查。 -/
  lens_area : ∀ e f : EuclideanSpace ℝ (Fin 3), e ≠ 0 → f ≠ 0 → ∀ α : ℝ, 0 < α → α < π / 2 →
    sphereArea (sphCap e α ∩ sphCap f α) = ENNReal.ofReal (lensFormula α (InnerProductGeometry.angle e f))
  /-- 标准事实：两个全等球冠的交集面积随冠心角距单调不增，即 `lensFormula α` 在 $[0,\pi]$ 上单调不增
  （对公式求导可验证，导数为 $2(\cos^2\alpha-\cos^2(\vartheta/2))/(\cos(\vartheta/2)\sqrt{\sin^2\alpha-\sin^2(\vartheta/2)})$）。
  出处待查。 -/
  lens_antitone : ∀ α : ℝ, 0 < α → α < π / 2 → ∀ ϑ₁ ϑ₂ : ℝ, 0 ≤ ϑ₁ → ϑ₁ ≤ ϑ₂ → ϑ₂ ≤ π →
    lensFormula α ϑ₂ ≤ lensFormula α ϑ₁

/-! ### 计数引理 -/

/-- 有限测度下的容斥下界：$\mu(\bigcup_{i\in s}A_i)\ge\sum_i\mu(A_i)-\frac12\sum_i\sum_{j\ne i}\mu(A_i\cap A_j)$。 -/
theorem bonferroni_two {α ι : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] [DecidableEq ι]
    (A : ι → Set α) (hA : ∀ i, MeasurableSet (A i)) (s : Finset ι) :
    ∑ i ∈ s, μ.real (A i) - (∑ i ∈ s, ∑ j ∈ s.erase i, μ.real (A i ∩ A j)) / 2 ≤
      μ.real (⋃ i ∈ s, A i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hU : MeasurableSet (⋃ i ∈ s, A i) := Finset.measurableSet_biUnion s (fun i _ => hA i)
    have hunion : (⋃ i ∈ insert a s, A i) = A a ∪ ⋃ i ∈ s, A i := Finset.set_biUnion_insert a s A
    have hadd := measureReal_union_add_inter (μ := μ) (s := A a) hU (measure_ne_top _ _) (measure_ne_top _ _)
    have hinter : μ.real (A a ∩ ⋃ i ∈ s, A i) ≤ ∑ i ∈ s, μ.real (A a ∩ A i) := by
      rw [Set.inter_iUnion₂]
      exact measureReal_biUnion_finset_le s _
    have hsplit : ∑ i ∈ insert a s, ∑ j ∈ (insert a s).erase i, μ.real (A i ∩ A j) =
        ∑ j ∈ s, μ.real (A a ∩ A j) +
          ∑ i ∈ s, (μ.real (A i ∩ A a) + ∑ j ∈ s.erase i, μ.real (A i ∩ A j)) := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      have hia : i ≠ a := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hia.symm, Finset.sum_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    have hcomm : ∑ i ∈ s, μ.real (A i ∩ A a) = ∑ i ∈ s, μ.real (A a ∩ A i) :=
      Finset.sum_congr rfl (fun i _ => by rw [Set.inter_comm])
    rw [hunion, Finset.sum_insert ha, hsplit, Finset.sum_add_distrib, hcomm]
    linarith

/-- 对称关系在有限类型上的有序非对角点对个数是偶数：按某个全序拆成 $i<j$ 与 $i>j$ 两半，交换坐标给出两半的双射。 -/
theorem even_card_offDiag_symm {ι : Type*} [Fintype ι] [DecidableEq ι] (R : ι → ι → Prop) [DecidableRel R]
    (hR : ∀ i j, R i j → R j i) :
    Even (Finset.univ.filter fun e : ι × ι => e.1 ≠ e.2 ∧ R e.1 e.2).card := by
  set S := Finset.univ.filter fun e : ι × ι => e.1 ≠ e.2 ∧ R e.1 e.2 with hS
  let g := Fintype.equivFin ι
  have hhalf : (S.filter fun e => g e.2 < g e.1).card = (S.filter fun e => ¬ g e.2 < g e.1).card := by
    apply Finset.card_bij (fun e _ => e.swap)
    · intro e he
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact ⟨⟨fun h => he.1.1 h.symm, hR _ _ he.1.2⟩, by simp [Prod.swap]; exact he.2.le⟩
    · intro e₁ _ e₂ _ h
      exact Prod.swap_injective h
    · intro e he
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at he
      refine ⟨e.swap, ?_, by simp⟩
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap, Prod.snd_swap]
      refine ⟨⟨fun h => he.1.1 h.symm, hR _ _ he.1.2⟩, ?_⟩
      have hne : g e.1 ≠ g e.2 := fun h => he.1.1 (g.injective h)
      push Not at he
      exact lt_of_le_of_ne he.2 (fun h => hne h)
  rw [← Finset.card_filter_add_card_filter_not (fun e : ι × ι => g e.2 < g e.1), hhalf]
  exact ⟨_, rfl⟩

end LinearVolumeBound
