module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# 通用的 `…Of` 定义与它们的锚点

`KnotPremises.lean` 里 `KnotData` 层的定义（`NetCovers`、`DelaunaySmall` 等）是这里的通用定义在 `KnotData` 字段上的实例。
锚点打在通用定义上，验证它们的语义；`KnotData` 层的接线由 `KnotPremises.lean` 里的刻画定理（`Iff.rfl`）钉住。
-/

@[expose] public section

namespace LinearVolumeBound

/-- 锚点用的距离：$d(0,1)=d(1,0)=1/10$，其余不同点对为 $1$，对角为 $0$。 -/
noncomputable def anchorDist (i j : Fin 3) : ℝ :=
  if i = j then 0 else if (i : ℕ) + j = 1 then 1 / 10 else 1

/-- 各点在群作用下的轨道之并：$\{\gamma\cdot b_i\}$。 -/
def orbitUnionOf {ι G X : Type} (act : G → X → X) (base : ι → X) : Set X :=
  {x | ∃ (i : ι) (γ : G), x = act γ (base i)}

/-- 距离严格小于 $s$ 的点对连边的图。 -/
def excGraphOf {ι : Type} (d : ι → ι → ℝ) (s : ℝ) : SimpleGraph ι :=
  SimpleGraph.fromRel fun a b => d a b < s

/-- 图的连通分量个数。 -/
noncomputable def chainCountOf {ι : Type} (G : SimpleGraph ι) : ℕ := Nat.card G.ConnectedComponent

open Classical in
/-- 图的第 $i$ 个连通分量的点数（分量按 `Finite.equivFin` 编号）。 -/
noncomputable def chainSizeOf {ι : Type} [Finite ι] (G : SimpleGraph ι) (i : Fin (chainCountOf G)) : ℕ :=
  Nat.card {h : ι // G.connectedComponentMk h = (Finite.equivFin G.ConnectedComponent).symm i}

/-- 「$S$ 的每个点处位移小于 $s$ 的非平凡元至多为某个非 `par` 元 $g$ 与 $g^{-1}$」。 -/
def ShortCyclicOf {G X : Type} [Group G] (act : G → X → X) (d : X → X → ℝ) (S : Set X) (par : G → Prop) (s : ℝ) :
    Prop :=
  ∀ x ∈ S, ∃ g : G, (g ≠ 1 → ¬ par g) ∧ ∀ h : G, h ≠ 1 → d (act h x) x < s → h = g ∨ h = g⁻¹

/-- 「每个基点与它的每个邻点共处于一颗半径至多为 $s$、内部不含 $S$ 的点的球面上」。 -/
def SupportBallsOf {ι X : Type} {N : ι → Type} (d : X → X → ℝ) (base : ι → X) (nbr : ∀ v, N v → X) (S : Set X)
    (s : ℝ) : Prop :=
  ∀ (v : ι) (h : N v), ∃ (c : X) (ρ : ℝ), ρ ≤ s ∧ d c (base v) = ρ ∧ d c (nbr v h) = ρ ∧ ∀ y ∈ S, ρ ≤ d c y

/-- 「不同基点的轨道相距至少 $s$」。 -/
def SeparatedOf {ι G X : Type} (act : G → X → X) (d : X → X → ℝ) (base : ι → X) (s : ℝ) : Prop :=
  ∀ v w : ι, v ≠ w → ∀ γ : G, s ≤ d (base v) (act γ (base w))

/-- 「非平凡、非 `par` 的元素长度至少为 $L$」。 -/
def SystoleOf {G : Type} [One G] (par : G → Prop) (len : G → ℝ) (L : ℝ) : Prop :=
  ∀ g : G, g ≠ 1 → ¬ par g → L ≤ len g

/-- 某个平移之后高度大于 $z$ 的点。 -/
def DeepLiftOf {G X : Type} (act : G → X → X) (h : X → ℝ) (z : ℝ) : Set X :=
  {x | ∃ γ : G, z < h (act γ x)}

/-- 「满足 `outside` 的点离 $S$ 的某点严格小于 $s$」。 -/
def NetCoversOf {X : Type} (S : Set X) (outside : X → Prop) (d : X → X → ℝ) (s : ℝ) : Prop :=
  ∀ x, outside x → ∃ y ∈ S, d x y < s

/-- 两族集合两两的交测度为零。 -/
def NullInterOf {ι κ α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α) (A : ι → Set α) (B : κ → Set α) :
    Prop :=
  ∀ i k, μ (A i ∩ B k) = 0

/-- 「一族集合的平移像与另一员不同时，两者的点相距至少 $s$」。 -/
def SphereSepOf {ι G X : Type} (act : G → X → X) (sph : ι → Set X) (d : X → X → ℝ) (s : ℝ) : Prop :=
  ∀ (c c' : ι) (γ : G), act γ '' sph c' ≠ sph c → ∀ x ∈ sph c, ∀ y ∈ act γ '' sph c', s ≤ d x y

/-- 「每个紧胞的外接球内部不含 $S$ 的点，胞顶点属于 $S$ 且在球面上」。 -/
def DelaunayExistsOf {T X : Type} (compact : T → Prop) (center : T → X) (rad : T → ℝ) (vert : T → Set X) (S : Set X)
    (d : X → X → ℝ) : Prop :=
  ∀ t, compact t → (∀ y ∈ S, rad t ≤ d (center t) y) ∧ ∀ p ∈ vert t, p ∈ S ∧ d (center t) p = rad t

/-- 「紧胞半径不超过 $s$；非紧胞半径小于 $s$、球心在高度 $z_+$ 时底端高于 $z_-$、内部不含 $S$ 的点」。 -/
def DelaunaySmallOf {T X : Type} (compact : T → Prop) (center : T → X) (rad : T → ℝ) (S : Set X) (d : X → X → ℝ)
    (s zm zp : ℝ) : Prop :=
  ∀ t, (compact t → rad t ≤ s) ∧
    (¬ compact t → rad t < s ∧ zm < zp * Real.exp (-rad t) ∧ ∀ y ∈ S, rad t ≤ d (center t) y)

/-- 锚点用的作用：$\mathbb Z$ 在 $\mathbb R$ 上平移。 -/
def anchorShift (g : Multiplicative ℤ) (x : ℝ) : ℝ := x + ((Multiplicative.toAdd g : ℤ) : ℝ)

/-- 锚点用的距离 $|x-y|$。 -/
def anchorAbsDist (x y : ℝ) : ℝ := |x - y|

/-- 锚点：$0$ 的平移轨道含 $2$，不含 $1/2$。 -/
theorem orbitUnionOf_anchor :
    (2 : ℝ) ∈ orbitUnionOf anchorShift (fun _ : Unit => (0 : ℝ)) ∧
      (1 / 2 : ℝ) ∉ orbitUnionOf anchorShift (fun _ : Unit => (0 : ℝ)) := by
  refine ⟨⟨(), Multiplicative.ofAdd 2, by norm_num [anchorShift]⟩, ?_⟩
  rintro ⟨_, γ, h⟩
  have h1 : (2 * Multiplicative.toAdd γ : ℝ) = 1 := by
    unfold anchorShift at h
    linarith
  have h2 : 2 * Multiplicative.toAdd γ = 1 := by exact_mod_cast h1
  omega

/-- 锚点：距离恰为阈值的点对不连边，小于阈值的连边，自身不连边。 -/
theorem excGraphOf_anchor :
    ¬ (excGraphOf anchorDist (1 / 10)).Adj 0 1 ∧ (excGraphOf anchorDist (1 / 2)).Adj 0 1 ∧
      ¬ (excGraphOf anchorDist (1 / 2)).Adj 0 0 := by
  unfold excGraphOf
  simp only [SimpleGraph.fromRel_adj]
  norm_num [anchorDist]

/-- 锚点：三点完全图连通，一个分量，分量有 $3$ 个点。 -/
theorem chainOf_anchor :
    chainCountOf (⊤ : SimpleGraph (Fin 3)) = 1 ∧ ∀ i, chainSizeOf (⊤ : SimpleGraph (Fin 3)) i = 3 := by
  have hsub : Subsingleton (⊤ : SimpleGraph (Fin 3)).ConnectedComponent :=
    SimpleGraph.subsingleton_connectedComponent_iff.2 SimpleGraph.connected_top.preconnected
  refine ⟨?_, fun i => ?_⟩
  · unfold chainCountOf
    exact Nat.card_eq_one_iff_unique.2 ⟨hsub, ⟨(⊤ : SimpleGraph (Fin 3)).connectedComponentMk 0⟩⟩
  · unfold chainSizeOf
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim _ _)]
    simp

/-- 锚点：步长 $1$ 的平移群里，阈值不超过 $2$ 时，位移严格小于阈值的非平凡元只有 $\pm1$，取 $g=1$（不是抛物元）即可。 -/
theorem shortCyclicOf_anchor_of_le_two (s : ℝ) (hs : s ≤ 2) :
    ShortCyclicOf anchorShift anchorAbsDist {0} (fun _ => False) s := by
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  refine ⟨Multiplicative.ofAdd 1, fun _ h => h, fun h hne hd => ?_⟩
  unfold anchorShift anchorAbsDist at hd
  simp only [zero_add, sub_zero] at hd
  rw [abs_lt] at hd
  obtain ⟨h1, h2⟩ := hd
  have h3r : ((-2 : ℤ) : ℝ) < ((Multiplicative.toAdd h : ℤ) : ℝ) := by push_cast; linarith
  have h4r : ((Multiplicative.toAdd h : ℤ) : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; linarith
  have h3 : -2 < Multiplicative.toAdd h := Int.cast_lt.mp h3r
  have h4 : Multiplicative.toAdd h < 2 := Int.cast_lt.mp h4r
  have h5 : Multiplicative.toAdd h ≠ 0 := fun e => hne (by rw [← ofAdd_toAdd h, e]; rfl)
  rcases (show Multiplicative.toAdd h = 1 ∨ Multiplicative.toAdd h = -1 by omega) with e | e
  · left
    rw [← ofAdd_toAdd h, e]
  · right
    rw [← ofAdd_toAdd h, e]
    rfl

/-- 锚点：步长 $1$ 的平移群里，阈值 $3/2$ 时只有 $\pm1$ 短，成立；阈值 $5/2$ 时 $\pm2$ 也短，不成立。 -/
theorem shortCyclicOf_anchor :
    ShortCyclicOf anchorShift anchorAbsDist {0} (fun _ => False) (3 / 2) ∧
      ¬ ShortCyclicOf anchorShift anchorAbsDist {0} (fun _ => False) (5 / 2) := by
  refine ⟨shortCyclicOf_anchor_of_le_two _ (by norm_num), ?_⟩
  · intro hS
    obtain ⟨g, -, hg⟩ := hS 0 rfl
    have key : ∀ n : ℤ, n ≠ 0 → |(n : ℝ)| < 5 / 2 →
        n = Multiplicative.toAdd g ∨ n = -Multiplicative.toAdd g := by
      intro n hn hlt
      have hne : Multiplicative.ofAdd n ≠ 1 := fun e => hn (by simpa using congrArg Multiplicative.toAdd e)
      rcases hg (Multiplicative.ofAdd n) hne (by simpa [anchorShift, anchorAbsDist] using hlt) with e | e
      · left
        have := congrArg Multiplicative.toAdd e
        simpa using this
      · right
        have := congrArg Multiplicative.toAdd e
        simp only [toAdd_ofAdd, toAdd_inv] at this
        exact this
    have k1 := key 1 one_ne_zero (by norm_num)
    have k2 := key 2 two_ne_zero (by norm_num)
    omega

/-- 锚点：$0$ 与邻点 $2$ 共处于以 $1$ 为心、半径 $1$ 的球面上，$0$、$2$ 都在球面上不算在球内，成立；半径上限取 $1/2$ 时不成立。 -/
theorem supportBallsOf_anchor :
    SupportBallsOf (N := fun _ : Unit => Unit) anchorAbsDist (fun _ => 0) (fun _ _ => 2) {0, 2} 1 ∧
      ¬ SupportBallsOf (N := fun _ : Unit => Unit) anchorAbsDist (fun _ => 0) (fun _ _ => 2) {0, 2} (1 / 2) := by
  constructor
  · intro _ _
    refine ⟨1, 1, le_rfl, by norm_num [anchorAbsDist], by norm_num [anchorAbsDist], fun y hy => ?_⟩
    rcases hy with rfl | rfl <;> norm_num [anchorAbsDist]
  · intro h
    obtain ⟨c, ρ, hρ, h0, h2, -⟩ := h () ()
    simp only [anchorAbsDist, sub_zero] at h0 h2
    have t := abs_sub_le (0 : ℝ) c 2
    rw [abs_sub_comm 0 c, sub_zero, h0, h2] at t
    norm_num at t
    linarith

/-- 锚点：两个基点 $0$、$1$ 相距恰为 $1$，阈值 $1$ 时成立。 -/
theorem separatedOf_anchor : SeparatedOf (fun (_ : Unit) (x : ℝ) => x) anchorAbsDist ![(0 : ℝ), 1] 1 := by
  intro v w hvw _
  fin_cases v <;> fin_cases w <;> simp_all [anchorAbsDist]

/-- 锚点：步长 $1$ 的平移群里长度取 $|n|$，下界 $1$ 成立，$3/2$ 不成立。 -/
theorem systoleOf_anchor :
    SystoleOf (fun _ : Multiplicative ℤ => False) (fun g => |((Multiplicative.toAdd g : ℤ) : ℝ)|) 1 ∧
      ¬ SystoleOf (fun _ : Multiplicative ℤ => False) (fun g => |((Multiplicative.toAdd g : ℤ) : ℝ)|) (3 / 2) := by
  constructor
  · intro g hg _
    have hn : Multiplicative.toAdd g ≠ 0 := fun e => hg (by rw [← ofAdd_toAdd g, e]; rfl)
    have h1 : (1 : ℤ) ≤ |Multiplicative.toAdd g| := Int.one_le_abs hn
    have h2 : (1 : ℝ) ≤ ((|Multiplicative.toAdd g| : ℤ) : ℝ) := by exact_mod_cast h1
    rwa [Int.cast_abs] at h2
  · intro h
    have := h (Multiplicative.ofAdd 1) (by decide) (fun h => h)
    norm_num at this

/-- 锚点：高度函数取恒等、群平凡时，高度恰为 $1$ 的点不在 $z=1$ 的深部，高度 $2$ 的点在。 -/
theorem deepLiftOf_anchor :
    (1 : ℝ) ∉ DeepLiftOf (fun (_ : Unit) (x : ℝ) => x) id 1 ∧ (2 : ℝ) ∈ DeepLiftOf (fun (_ : Unit) (x : ℝ) => x) id 1 := by
  refine ⟨fun ⟨_, h⟩ => lt_irrefl _ h, ⟨(), by norm_num⟩⟩

/-- 锚点：$S=\{0\}$、阈值 $1$；只要求覆盖 $|x|<1/2$ 的点时成立，要求覆盖 $|x|<2$ 的点时不成立（$x=3/2$）。 -/
theorem netCoversOf_anchor :
    NetCoversOf {(0 : ℝ)} (fun x => |x| < 1 / 2) anchorAbsDist 1 ∧
      ¬ NetCoversOf {(0 : ℝ)} (fun x => |x| < 2) anchorAbsDist 1 := by
  constructor
  · intro x hx
    exact ⟨0, rfl, by unfold anchorAbsDist; rw [sub_zero]; linarith⟩
  · intro h
    obtain ⟨y, hy, hd⟩ := h (3 / 2) (by norm_num)
    rw [Set.mem_singleton_iff] at hy
    subst hy
    norm_num [anchorAbsDist] at hd

/-- 锚点：$[0,1]\cap[1,2]$ 的 Lebesgue 测度为 $0$，$[0,2]\cap[1,3]$ 的不为 $0$。 -/
theorem nullInterOf_anchor :
    NullInterOf MeasureTheory.volume (fun _ : Unit => Set.Icc (0 : ℝ) 1) (fun _ : Unit => Set.Icc (1 : ℝ) 2) ∧
      ¬ NullInterOf MeasureTheory.volume (fun _ : Unit => Set.Icc (0 : ℝ) 2) (fun _ : Unit => Set.Icc (1 : ℝ) 3) := by
  constructor
  · intro _ _
    rw [Set.Icc_inter_Icc, Real.volume_Icc]
    norm_num
  · intro h
    have := h () ()
    rw [Set.Icc_inter_Icc, Real.volume_Icc] at this
    norm_num at this

/-- 锚点：同一集合里的两点相距 $1/10$ 也不受约束；两个不同集合 $\{0\}$、$\{1/2\}$ 相距 $1/2<1$ 时不成立。 -/
theorem sphereSepOf_anchor :
    SphereSepOf (fun (_ : Unit) (x : ℝ) => x) (fun _ : Unit => ({0, 1 / 10} : Set ℝ)) anchorAbsDist 1 ∧
      ¬ SphereSepOf (fun (_ : Unit) (x : ℝ) => x) ![({0} : Set ℝ), {1 / 2}] anchorAbsDist 1 := by
  constructor
  · intro _ _ _ h
    exact absurd (Set.image_id' _) h
  · intro h
    have hne : (fun x : ℝ => x) '' ({1 / 2} : Set ℝ) ≠ ({0} : Set ℝ) := by
      rw [Set.image_id']
      intro e
      have : (1 / 2 : ℝ) ∈ ({0} : Set ℝ) := e ▸ rfl
      norm_num at this
    have := h 0 1 () hne 0 rfl (1 / 2) ⟨1 / 2, rfl, rfl⟩
    norm_num [anchorAbsDist] at this

/-- 锚点：球心 $0$、半径 $1$。$S=\{1,5\}$、顶点 $\{1\}$ 时成立；$S=\{1/2\}$（球内有点）时不成立；顶点 $\{5\}$（不在球面上）时不成立。 -/
theorem delaunayExistsOf_anchor :
    DelaunayExistsOf (fun _ : Unit => True) (fun _ => (0 : ℝ)) (fun _ => 1) (fun _ => {1}) {1, 5} anchorAbsDist ∧
      ¬ DelaunayExistsOf (fun _ : Unit => True) (fun _ => (0 : ℝ)) (fun _ => 1) (fun _ => ∅) {1 / 2} anchorAbsDist ∧
      ¬ DelaunayExistsOf (fun _ : Unit => True) (fun _ => (0 : ℝ)) (fun _ => 1) (fun _ => {5}) {1, 5} anchorAbsDist := by
  refine ⟨fun _ _ => ⟨fun y hy => ?_, fun p hp => ?_⟩, fun h => ?_, fun h => ?_⟩
  · rcases hy with rfl | rfl <;> norm_num [anchorAbsDist]
  · rw [Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨Or.inl rfl, by norm_num [anchorAbsDist]⟩
  · have := (h () trivial).1 (1 / 2) rfl
    norm_num [anchorAbsDist] at this
  · have := ((h () trivial).2 5 rfl).2
    norm_num [anchorAbsDist] at this

/-- 锚点：阈值 $s=1$、$z_-=1/2$、$z_+=2$。紧胞半径恰为 $1$、非紧胞半径 $1/2$ 时成立（$S=\{1/2\}$ 恰在非紧球面上，取到空性里的等号）；
非紧胞半径恰为 $1$ 时不成立。 -/
theorem delaunaySmallOf_anchor :
    DelaunaySmallOf (fun t : Bool => t = true) (fun _ => (0 : ℝ)) (fun t => if t then 1 else 1 / 2) {1 / 2}
        anchorAbsDist 1 (1 / 2) 2 ∧
      ¬ DelaunaySmallOf (fun t : Bool => t = true) (fun _ => (0 : ℝ)) (fun _ => 1) {10} anchorAbsDist 1 (1 / 2) 2 := by
  constructor
  · intro t
    cases t
    · refine ⟨fun h => absurd h (by decide), fun _ => ⟨by norm_num, ?_, fun y hy => ?_⟩⟩
      · have he : (1 : ℝ) - 1 / 2 ≤ Real.exp (-(1 / 2)) := by
          have := Real.add_one_le_exp (-(1 / 2 : ℝ))
          linarith
        simp only [Bool.false_eq_true, ↓reduceIte]
        linarith
      · rw [Set.mem_singleton_iff] at hy
        subst hy
        norm_num [anchorAbsDist]
    · exact ⟨fun _ => by norm_num, fun h => absurd rfl h⟩
  · intro h
    have := ((h false).2 (by decide)).1
    norm_num at this

/-- 锚点：非紧胞半径 $1/2$、$z_+=2$，$z_-=2e^{-1/2}$ 恰等于 $z_+e^{-1/2}$ 时，严格不等式 $z_-<z_+e^{-r}$ 不成立，命题也不成立。 -/
theorem delaunaySmallOf_strict_anchor :
    ¬ DelaunaySmallOf (fun t : Bool => t = true) (fun _ => (0 : ℝ)) (fun t => if t then 1 else 1 / 2) {10}
        anchorAbsDist 1 (2 * Real.exp (-(1 / 2))) 2 := by
  intro h
  have := ((h false).2 (by decide)).2.1
  simp at this

/-- 锚点：两个不同的集合 $\{0\}$、$\{1\}$ 相距恰为 $1$，阈值 $1$ 时成立（等号取到）。 -/
theorem sphereSepOf_tight_anchor :
    SphereSepOf (fun (_ : Unit) (x : ℝ) => x) ![({0} : Set ℝ), {1}] anchorAbsDist 1 := by
  intro c c' γ hne x hx y hy
  fin_cases c <;> fin_cases c' <;> simp_all [anchorAbsDist]

/-- 锚点：步长 $1$ 的平移群里，阈值 $2$ 时 $\pm2$ 的位移恰为阈值，不算短，只有 $\pm1$ 短，成立；位移不严格小于阈值的写法下 $\pm2$ 也算短，不成立。 -/
theorem shortCyclicOf_two_anchor : ShortCyclicOf anchorShift anchorAbsDist {0} (fun _ => False) 2 :=
  shortCyclicOf_anchor_of_le_two 2 le_rfl

/-- 锚点：基点 $0$、$1$ 在 $\mathbb Z$ 平移下，$1+(-1)$ 与 $0$ 重合，距离为 $0<1/2$，不分离；去掉群作用后 $d(0,1)=1\ge1/2$，会误判为分离。 -/
theorem separatedOf_shift_anchor :
    ¬ SeparatedOf anchorShift anchorAbsDist ![(0 : ℝ), 1] (1 / 2) := by
  intro h
  have := h 0 1 (by decide) (Multiplicative.ofAdd (-1))
  norm_num [anchorShift, anchorAbsDist] at this

/-- 锚点：平移群 $\mathbb Z$ 作用下，高度函数取恒等时，点 $1/2$ 平移 $+1$ 后高于 $z=1$，属于深部；只剩恒等元的写法下不属于。 -/
theorem deepLiftOf_shift_anchor :
    (1 / 2 : ℝ) ∈ DeepLiftOf anchorShift (fun x : ℝ => x) 1 :=
  ⟨Multiplicative.ofAdd 1, by norm_num [anchorShift]⟩

end LinearVolumeBound
