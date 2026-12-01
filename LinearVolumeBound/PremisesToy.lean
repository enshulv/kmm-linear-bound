module

public import LinearVolumeBound.MainShort
public import LinearVolumeBound.ToyGroup

/-!
# 前提结构的相容性：玩具模型

前提结构的字段若互相矛盾，主定理就空成立。本文件给一组具体数据 `toyData`，断言它在 `SphereCapArea` 与
`LensFacts` 成立时同时满足全部前提结构（`premises_consistent`），作为主定理的有条件见证。

玩具模型不是任何真实纽结，只用来说明字段之间没有矛盾：

- $P_N\equiv1$，没有辅助链环（$n_B=0$），$J_{K,N}=[N]$（平凡纽结）。理想剖分是空的（$T=0$，没有边和面），
  状态和 $U_r=1$；Detcherry–Kalfagianni–Yang 公式右边是 $\frac1r\sum_{N=1}^{(r-1)/2}|q^N-q^{-N}|^2=1$（`s4d_toy_dky`）。
  $6j$-符号的模取 `sixjAbs`。
- 不钻孔（$j=0$），$V_K=10$，一个尖点；引理 8.1 与第一步的字段都只对 $i<j$ 断言，空成立。
  群取 `ToyΓ`（离散度量，左乘作用），提升轴对取空类型；Margulis 数的两个字段对离散度量证明，不空成立。
- 一个尖点、6 个顶层网点（$H=\frac{27}{10}a$，$n=\lfloor H/a\rfloor=2$），每点 4 个邻点，
  在 Poincaré 球里位于 $\pm\tanh s\,e_1$、$\pm\tanh s\,e_2$；两两距离都大于 $s$，没有例外边。
  混合剖分 $M=12=2b$：12 个四面体各有一个理想角、三个角落在网点上，每个网点落 6 个角（链环 5 个顶点），
  尖点链环 6 个顶点、12 个三角形。真顶点 $0$，复杂度 $0$。所有定性命题字段取 `True`。

两个模型共用的标准事实（`GeomStandard`）：平面晶格的覆盖半径由 `lattice_covers_circumradius` 证明；球面面积测度取
真正的 `sphereArea`，总面积 $4\pi$ 与不交球冠已证；透镜的外转角、弧长、测地曲率积分与直角三角形的角取边角关系给出的真值，
重叠面积 `toyCapOverlap` 取透镜面积公式 `lensFormula` 的值。两种三角剖分谓词取它们的面数公式。

见证是有条件的：`premises_consistent`、`premises_consistent₂`、`exists_premises` 以 `SphereCapArea`（球冠面积）与
`LensFacts`（透镜面积公式、透镜面积随冠心角距单调）为前提。条件里只有关于单位球面面积测度、与纽结数据无关的事实，
它们为真不靠玩具模型：`SphereCapArea` 是教科书事实（Archimedes 的球冠面积）；`LensFacts` 的透镜面积是由 Gauss–Bonnet
公式与球面三角推导出的公式，它为真靠这一推导与数值核对（30 位精度的数值积分）。在 Lean 里把真实测度的积分硬算出来，
原则上可以证出这两条，那是证明工作，本项目没有做。玩具模型只说明在这些事实成立时，前提结构可以同时满足。
`lensFormula` 与 `LensFacts` 只在本文件里，前提结构不引用它们：透镜面积 $O$ 在命题 9.1 的推导里由 Gauss–Bonnet 等字段
照原稿推出（`lens_overlap`）。
-/

@[expose] public section

namespace LinearVolumeBound

open Real

/-- 玩具模型的邻点坐标：$\pm\tanh s\,e_1$、$\pm\tanh s\,e_2$。 -/
noncomputable def toyPos : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![EuclideanSpace.single 0 (Real.tanh sepS), EuclideanSpace.single 0 (-Real.tanh sepS),
    EuclideanSpace.single 1 (Real.tanh sepS), EuclideanSpace.single 1 (-Real.tanh sepS)]

/-- 玩具模型的多色 Jones 值：$K$ 赋色 $N$ 时为 $[N]$；$B$ 的分支都赋色 $1$ 时乘 $1$，否则乘 $0$。 -/
noncomputable def toyJ (nB a r : ℕ) (i : Fin (nB + 1) → ℕ) : ℂ :=
  qBracket (qOf a r) (i 0) * ∏ j : Fin nB, if i j.succ = 1 then 1 else 0

/-- 玩具模型的邻点距离：由 Poincaré 距离公式定义。 -/
noncomputable def toyDist (h₁ h₂ : Fin 4) : ℝ :=
  2 * Real.arsinh (‖toyPos h₁ - toyPos h₂‖ /
    Real.sqrt ((1 - ‖toyPos h₁‖ ^ 2) * (1 - ‖toyPos h₂‖ ^ 2)))

/-- 玩具模型的直角球面三角形在透镜角点处的角：$\arcsin(\sin(\vartheta/2)/\sin\alpha)$，$\sin\alpha=U$。 -/
noncomputable def toyHalfCorner (ϑ : ℝ) : ℝ := Real.arcsin (Real.sin (ϑ / 2) / capU)

/-- 玩具模型的直角球面三角形在冠心处的角：$\arccos(\tan(\vartheta/2)/\tan\alpha)$。 -/
noncomputable def toyHalfCenter (ϑ : ℝ) : ℝ := Real.arccos (Real.tan (ϑ / 2) / Real.tan (Real.arcsin capU))

/-- 玩具模型的透镜外转角：角点处的角的两倍。 -/
noncomputable def toyLensExt (ϑ : ℝ) : ℝ := 2 * toyHalfCorner ϑ

/-- 玩具模型的透镜边界弧张角：冠心处的角的两倍。 -/
noncomputable def toyLensArc (ϑ : ℝ) : ℝ := 2 * toyHalfCenter ϑ

/-- 玩具模型的透镜边界弧长：$\sin\alpha$ 乘张角。 -/
noncomputable def toyLensArcLen (ϑ : ℝ) : ℝ := capU * toyLensArc ϑ

/-- 玩具模型的透镜边界弧测地曲率积分：$\cos\alpha$ 乘张角。 -/
noncomputable def toyLensArcCurv (ϑ : ℝ) : ℝ := capC * toyLensArc ϑ

/-- 玩具模型的两球冠重叠面积：冠心角距小于 $2\alpha$ 时取 Gauss–Bonnet 公式的值，否则为 $0$。 -/
noncomputable def toyCapOverlap (ϑ : ℝ) : ℝ :=
  if ϑ < 2 * Real.arcsin capU then 2 * π - 2 * toyLensArcCurv ϑ - 2 * toyLensExt ϑ else 0

/-- 玩具模型的混合剖分：第 $t$ 个四面体的第 0 个角落在理想顶点，第 $i=1,2,3$ 个角落在网点 $(t+i-1)\bmod6$。 -/
def toyCorner (t : Fin 12) (i : Fin 4) : Fin 6 ⊕ Unit :=
  if i = 0 then Sum.inr () else Sum.inl ⟨(t.val + i.val - 1) % 6, Nat.mod_lt _ (by norm_num)⟩

/-- 玩具的邻点提升：四个互异的群元素，离散度量下两两距离为 $\log3$。 -/
noncomputable def toyNbrPt (h : Fin 4) : ToyΓ :=
  (1, Multiplicative.ofAdd (Pi.single (0 : Fin 3) (((h : ℕ) : ℤ) + 1)))

/-- 玩具模型。 -/
noncomputable def toyData : KnotData where
  coeffP := fun _ => Finsupp.single 0 1
  sixj := sixjAbs
  nB := 0
  T := 0
  Edge := Empty
  Face := Empty
  tetEdge := Fin.elim0
  tetFace := Fin.elim0
  faceEdge := Empty.elim
  tetFace_edges := fun t => Fin.elim0 t
  face_two := fun f => Empty.elim f
  Jmulti := toyJ 0
  Junred := fun a r N => qBracket (qOf a r) N
  TVr := fun a r => 2 ^ 0 * ((‖qOf a r - (qOf a r)⁻¹‖ ^ 2 / r : ℝ) : ℂ) * ∑ i ∈ colorBox 0 ((r - 1) / 2), ((‖toyJ 0 a r i‖ ^ 2 : ℝ) : ℂ)
  TV3 := 2 ^ 0
  b2 := 0
  drillCount := 0
  vol := fun _ => 10
  cusps := fun i => i + 1
  len := fun _ => 1 / 10
  tube := fun _ => 1
  drillSimple := fun _ => True
  LiftPair := fun _ => Empty
  pairR := fun e => Empty.elim e
  pairTheta := fun e => Empty.elim e
  pairP := fun e => Empty.elim e
  pairG₁ := fun e => Empty.elim e
  pairG₂ := fun e => Empty.elim e
  JorgDisc := fun _ _ => False
  HPt := ToyΓ
  hptMetric := toyDiscMetric
  Γ := fun _ => ToyΓ
  Γgroup := fun _ => inferInstance
  Γact := fun _ => inferInstance
  Γiso := fun _ => toyIso
  Bdry := ToyΓ
  Γbdry := fun _ => toyBdryAct
  H1 := fun _ => Fin 3 → ℚ
  h1Add := fun _ => inferInstance
  h1Mod := fun _ => inferInstance
  hur := fun _ => toyHur
  InfVol := fun _ _ => True
  coreB0 := fun _ => 1
  coreB2 := fun _ => 2
  coreB3 := fun _ => 0
  midPt := fun e => Empty.elim e
  cuspEmbeds := fun _ => True
  Cusp := Unit
  latH := fun _ => 27 / 10 * latA
  latTau := fun _ => 0
  topCount := fun _ => 6
  NetPt := Fin 6
  topCusp := fun _ => some ()
  Nbr := fun _ => Fin 4
  nbrFintype := fun _ => inferInstanceAs (Fintype (Fin 4))
  nbrPos := fun h => toyPos h
  ballCoord := fun _ _ => 0
  capOverlap := toyCapOverlap
  lensExt := toyLensExt
  lensArc := toyLensArc
  lensArcLen := toyLensArcLen
  lensArcCurv := toyLensArcCurv
  lensHalfCorner := toyHalfCorner
  lensHalfCenter := toyHalfCenter
  coreVol := fun _ => ∫ x in (0 : ℝ)..lenL, 4 * π * Real.sinh x ^ 2
  deepVol := fun _ => 3 * latA * (27 / 10 * latA) * (∫ z in Set.Ioi zPlus, z ^ (-3 : ℝ))
  Tet := Fin 12
  tetFintype := inferInstanceAs (Fintype (Fin 12))
  cornerAt := toyCorner
  linkVerts := fun _ => 5
  cuspLinkVerts := fun _ => 6
  IsSphereTriangulation := fun p f => f + 4 = 2 * p
  IsTorusTriangulation := fun p f => f = 2 * p
  trueVerts := 0
  complexity := 0
  complexityAlm := 0
  minIdealTets := 0
  irredOrient := True
  leftOrd := True
  hypM := fun _ => True
  isSpine := True
  netBase := fun _ => 1
  nbrPt := fun h => toyNbrPt h
  cuspChart := fun _ _ => ((0, 0), 1)
  cuspRegion := fun _ => ∅
  horoHeight := fun _ _ => 1
  compactLift := ∅
  transLen := fun _ => 1
  IsParabolic := fun _ => False
  OnAxis := fun _ _ => False
  Cell := Unit
  cellCompact := fun _ => True
  cellCenter := fun _ => 1
  cellRad := fun _ => 1
  cellVert := fun _ => ∅
  PSp := Unit
  volP := 0
  proj := fun _ => ()
  coreRegion := fun _ => ∅
  deepRegion := fun _ => ∅
  solidAngle := fun _ _ => 4 * π
  MEdge := Unit
  edgeEnds := fun _ => (Sum.inl 0, Sum.inl 0)
  tetEdgeM := fun _ _ => ()
  forest := ∅
  dihedral := fun _ _ => 0

/-! ### 数值辅助引理（两个玩具模型共用） -/

theorem s4d_exp_sepS : Real.exp sepS = 4 / 3 := by
  unfold sepS
  exact Real.exp_log (by norm_num)

theorem s4d_sepS_pos : 0 < sepS := by
  unfold sepS
  exact Real.log_pos (by norm_num)

theorem s4d_log43_gt : 1 / 4 < Real.log (4 / 3) := by
  have h := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 3 / 4 by norm_num) (by norm_num)
  have h2 : Real.log (4 / 3) = -Real.log (3 / 4) := by
    rw [← Real.log_inv]
    norm_num
  linarith

theorem s4d_tanh_sepS : Real.tanh sepS = 7 / 25 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, s4d_exp_sepS]
  norm_num

theorem s4d_sqrt3_bounds : 17 / 10 < Real.sqrt 3 ∧ Real.sqrt 3 < 7 / 4 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

theorem s4d_latA_bounds : 6 / 25 < latA ∧ latA < 3 / 10 := by
  rw [latA_eq]
  obtain ⟨h1, h2⟩ := s4d_sqrt3_bounds
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    linarith

theorem s4d_latA_pos : 0 < latA := by
  linarith [s4d_latA_bounds.1]

theorem s4d_latA_sq : latA ^ 2 = 1 / 12 := by
  rw [latA_eq, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem s4d_lenL_pos : 0 < lenL := by
  rw [lenL_eq_half_sepS]
  linarith [s4d_sepS_pos]

/-- 距离小于 $s$ 当且仅当 $\sinh(d/2)<\sinh(s/2)=\mathrm{latA}/2$。 -/
theorem s4d_lt_sepS_iff (d : ℝ) : d < sepS ↔ Real.sinh (d / 2) < latA / 2 := by
  have hl : latA / 2 = Real.sinh (sepS / 2) := by
    unfold latA
    ring
  rw [hl, Real.sinh_lt_sinh]
  constructor <;> intro h <;> linarith

theorem s4d_sinh_arsinh_half (X : ℝ) : Real.sinh (2 * Real.arsinh X / 2) = X := by
  rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sinh_arsinh]

theorem s4d_norm_sq (x : EuclideanSpace ℝ (Fin 3)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

theorem s4d_norm_eq_of_sq {x : EuclideanSpace ℝ (Fin 3)}
    (h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = (7 / 25 : ℝ) ^ 2) : ‖x‖ = 7 / 25 := by
  have h2 : ‖x‖ ^ 2 = (7 / 25 : ℝ) ^ 2 := by
    rw [s4d_norm_sq, h]
  exact (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 h2

/-- 两点模长都是 $7/25$ 时，$\sinh(d/2)$ 等于欧氏距离乘 $625/576$（$1-(7/25)^2=576/625$）。 -/
theorem s4d_sinh_eq (p q : EuclideanSpace ℝ (Fin 3)) (hp : ‖p‖ = 7 / 25) (hq : ‖q‖ = 7 / 25) :
    Real.sinh (2 * Real.arsinh (‖p - q‖ / Real.sqrt ((1 - ‖p‖ ^ 2) * (1 - ‖q‖ ^ 2))) / 2)
      = ‖p - q‖ * (625 / 576) := by
  rw [s4d_sinh_arsinh_half, hp, hq]
  have h1 : Real.sqrt ((1 - (7 / 25 : ℝ) ^ 2) * (1 - (7 / 25 : ℝ) ^ 2)) = 576 / 625 := by
    rw [show (1 - (7 / 25 : ℝ) ^ 2) * (1 - (7 / 25 : ℝ) ^ 2) = (576 / 625) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [h1, div_eq_mul_inv]
  norm_num

theorem s4d_norm_toyPos (h : Fin 4) : ‖toyPos h‖ = 7 / 25 := by
  apply s4d_norm_eq_of_sq
  fin_cases h <;> simp [toyPos, s4d_tanh_sepS, PiLp.single_apply] <;> norm_num

theorem s4d_toyDist_sinh (i j : Fin 4) :
    Real.sinh (toyDist i j / 2) = ‖toyPos i - toyPos j‖ * (625 / 576) :=
  s4d_sinh_eq _ _ (s4d_norm_toyPos i) (s4d_norm_toyPos j)

theorem s4d_colorBox_card (nB m : ℕ) : (colorBox nB m).card = m ^ (nB + 1) := by
  unfold colorBox
  rw [Fintype.card_piFinset]
  simp

theorem s4d_norm_qOf (a r : ℕ) : ‖qOf a r‖ = 1 := by
  unfold qOf
  rw [Complex.norm_exp]
  simp

theorem s4d_norm_qBracket (q : ℂ) (hq : ‖q‖ = 1) (N : ℕ) :
    ‖qBracket q N‖ * ‖q - q⁻¹‖ ≤ 2 := by
  unfold qBracket
  by_cases h : q - q⁻¹ = 0
  · rw [h, div_zero, norm_zero, zero_mul]
    norm_num
  · rw [← norm_mul, div_mul_cancel₀ _ h]
    have hqi : ‖q⁻¹‖ = 1 := by rw [norm_inv, hq, inv_one]
    calc ‖q ^ N - q⁻¹ ^ N‖ ≤ ‖q ^ N‖ + ‖q⁻¹ ^ N‖ := norm_sub_le _ _
      _ = 2 := by
        rw [norm_pow, norm_pow, hq, hqi]
        norm_num

/-- 玩具模型 $P_N=t^0$（与 $N$ 无关）的支撑与系数和：对所有 $N\ge1$，支撑满足 $|k|\le D_0N^2$，系数的模之和不超过 $A_0^N$。 -/
theorem s4d_gar : ∃ A₀ D₀ : ℝ, 1 ≤ A₀ ∧ 0 < D₀ ∧ ∀ N : ℕ, 1 ≤ N →
    (∀ k ∈ (Finsupp.single (0 : ℤ) (1 : ℂ)).support, |(k : ℝ)| ≤ D₀ * (N : ℝ) ^ 2) ∧
      (Finsupp.single (0 : ℤ) (1 : ℂ)).sum (fun _ c => ‖c‖) ≤ A₀ ^ N := by
  refine ⟨1, 1, le_rfl, one_pos, fun N _ => ⟨fun k hk => ?_, ?_⟩⟩
  · have hk0 : k = 0 := by simpa [Finsupp.support_single_ne_zero] using hk
    subst hk0
    simp only [Int.cast_zero, abs_zero, one_mul]
    positivity
  · simp [Finsupp.sum_single_index]

/-- 玩具模型的 `Real.log` 下界：$\log 3\ge1$。 -/
theorem s4d_one_le_log3 : 1 ≤ Real.log 3 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  linarith [Real.exp_one_lt_d9]

/-- 玩具模型的 $\|j_N\|=1$。 -/
theorem s4d_toy1_jN (N : ℕ) : ‖toyData.jN N‖ = 1 := by
  simp [KnotData.jN, jNOf, laurentEval, toyData]

theorem s4d_sepS_lt_one : sepS < 1 := by
  unfold sepS
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)]

theorem s4d_toy_dist_ne (i j : Fin 4) (hij : i ≠ j) : dist (toyNbrPt i) (toyNbrPt j) = Real.log 3 := by
  have hne : toyNbrPt i ≠ toyNbrPt j := by
    intro h
    apply hij
    have h2 := congrArg (fun x : ToyΓ => Multiplicative.toAdd x.2 0) h
    apply Fin.ext
    simp [toyNbrPt] at h2
    omega
  show (if toyNbrPt i = toyNbrPt j then 0 else Real.log 3) = Real.log 3
  rw [if_neg hne]

/-! ### 玩具模型 `toyData` 的前提 -/

/-- 锚点：玩具模型的 $V_K=10$。 -/
theorem toyData_volK : toyData.volK = 10 := by
  rfl

/-- 锚点（上方向，与 `not_LLe_neg_one` 配对）：玩具模型 $j_N\equiv1$，$L(K)\le0$。 -/
theorem toyData_LLe_zero : LLe toyData 0 := by
  refine lle_of_bound toyData le_rfl (A := 1) (p := 0) (fun N _ => ?_)
  rw [s4d_toy1_jN]
  simp

/-- 锚点用的数据：在 `toyData` 上把 $P_N$ 换成常数 $e^N$，$|j_N|=e^N$。只用来锚定 `LLe` 的尺度。 -/
noncomputable def toyDataExp : KnotData := { toyData with coeffP := fun N => Finsupp.single 0 (Real.exp N : ℂ) }

theorem s4d_toyExp_jN (N : ℕ) : ‖toyDataExp.jN N‖ = Real.exp N := by
  simp [KnotData.jN, jNOf, laurentEval, toyDataExp, Complex.norm_exp]

/-- 锚点（尺度）：$|j_N|=e^N$ 时 $\frac{2\pi}N\log\max(1,|j_N|)=2\pi$，所以 $L(K)\le2\pi$ 成立、$L(K)\le6$ 不成立。
把定义里的 $2\pi/N$ 换成 $1/N$，左边变成 $1$，$L(K)\le6$ 就成立了。 -/
theorem LLe_scale_anchor : LLe toyDataExp (2 * π) ∧ ¬ LLe toyDataExp 6 := by
  have key : ∀ N : ℕ, 1 ≤ N → 2 * π / N * Real.log (max 1 ‖toyDataExp.jN N‖) = 2 * π := by
    intro N hN
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    rw [s4d_toyExp_jN, max_eq_right (Real.one_le_exp (Nat.cast_nonneg _)), Real.log_exp]
    field_simp
  constructor
  · intro ε hε
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    rw [key N hN]
    linarith
  · intro h
    obtain ⟨N, hN, hN1⟩ := ((h (1 / 10) (by norm_num)).and (Filter.eventually_ge_atTop 1)).exists
    rw [key N hN1] at hN
    linarith [Real.pi_gt_d2]

theorem s4d_toy1_waist : toyData.waist = 3 * latA := by
  simp [KnotData.waist, waistOf, toyData]

theorem s4d_toy1_topNum : toyData.topNum = 6 := by
  decide

theorem s4d_toy1_coord (i j : Fin 4) (hij : i ≠ j) :
    (7 / 25 : ℝ) ^ 2 ≤ (toyPos i - toyPos j) 0 ^ 2 + (toyPos i - toyPos j) 1 ^ 2
      + (toyPos i - toyPos j) 2 ^ 2 := by
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl hij
      | (simp [toyPos, s4d_tanh_sepS, PiLp.single_apply] <;> norm_num)

theorem s4d_toy1_norm_ge (i j : Fin 4) (hij : i ≠ j) : 7 / 25 ≤ ‖toyPos i - toyPos j‖ := by
  have h := s4d_toy1_coord i j hij
  rw [← s4d_norm_sq] at h
  nlinarith [norm_nonneg (toyPos i - toyPos j)]

theorem s4d_toy1_dist_not_lt (i j : Fin 4) (hij : i ≠ j) : ¬ toyDist i j < sepS := by
  rw [s4d_lt_sepS_iff, s4d_toyDist_sinh]
  have h1 := s4d_toy1_norm_ge i j hij
  have h2 := s4d_latA_bounds.2
  intro h
  linarith

theorem s4d_toy1_excEdge (v : toyData.NetPt) : toyData.excEdgeCount v = 0 := by
  have hc : excEdgeCountOf (fun h₁ h₂ : toyData.Nbr v => toyData.nbrDist h₁ h₂) sepS = 0 := by
    unfold excEdgeCountOf
    have hno : ∀ e : toyData.Nbr v × toyData.Nbr v,
        ¬ (e.1 ≠ e.2 ∧ toyData.nbrDist e.1 e.2 < sepS) := by
      rintro ⟨i, j⟩ ⟨hij, hd⟩
      have hd2 : toyData.nbrDist i j = Real.log 3 := s4d_toy_dist_ne i j hij
      linarith [hd2, s4d_one_le_log3, s4d_sepS_lt_one]
    simp [hno]
  exact hc

theorem s4d_core_le : ∫ x in (0 : ℝ)..lenL, 4 * π * Real.sinh x ^ 2 ≤ lenL * (π / 12) := by
  have hL : 0 ≤ lenL := s4d_lenL_pos.le
  have hsinh : Real.sinh lenL ^ 2 = 1 / 48 := by
    have h1 : Real.sinh lenL = latA / 2 := by
      rw [lenL_eq_half_sepS]
      unfold latA
      ring
    rw [h1, div_pow, s4d_latA_sq]
    norm_num
  have hmono : ∫ x in (0 : ℝ)..lenL, 4 * π * Real.sinh x ^ 2 ≤
      ∫ x in (0 : ℝ)..lenL, 4 * π * Real.sinh lenL ^ 2 := by
    apply intervalIntegral.integral_mono_on hL
    · exact (by fun_prop : Continuous fun x : ℝ => 4 * π * Real.sinh x ^ 2).intervalIntegrable _ _
    · exact intervalIntegrable_const
    · intro x hx
      have hsx : 0 ≤ Real.sinh x := Real.sinh_nonneg_iff.2 hx.1
      have hsl : Real.sinh x ≤ Real.sinh lenL := Real.sinh_le_sinh.2 hx.2
      have hsq : Real.sinh x ^ 2 ≤ Real.sinh lenL ^ 2 := pow_le_pow_left₀ hsx hsl 2
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
  rw [intervalIntegral.integral_const, smul_eq_mul, hsinh] at hmono
  linarith

theorem s4d_integral_Ioi_zPlus : (∫ z in Set.Ioi zPlus, z ^ (-3 : ℝ)) = 441 / 1250 := by
  have hz : zPlus = 25 / 21 := rfl
  have hpos : (0 : ℝ) < zPlus := by
    rw [hz]
    norm_num
  have hp : zPlus ^ ((-3 : ℝ) + 1) = (zPlus ^ 2)⁻¹ := by
    rw [show ((-3 : ℝ) + 1) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast]
  rw [integral_Ioi_rpow_of_lt (by norm_num) hpos, hp, hz]
  norm_num

/-- 玩具模型的 $\mathrm{lenL}\le3/20$：由 $\mathrm{lenL}=\mathrm{sepS}/2$ 与 $\mathrm{sepS}<0.292$ 推出。 -/
theorem s4d_lenL_le : lenL ≤ 3 / 20 := by
  rw [lenL_eq_half_sepS]
  linarith [sepS_lt_0292]

/-! ### 玩具模型的数值字段 -/

theorem s4d_toy1_reduced (c : Unit) :
    |toyData.latTau c| ≤ toyData.waist / 2 ∧ Real.sqrt 3 * toyData.waist / 2 ≤ toyData.latH c := by
  rw [s4d_toy1_waist]
  obtain ⟨hA, _⟩ := s4d_latA_bounds
  have h3 := s4d_sqrt3_bounds.2
  show |(0 : ℝ)| ≤ 3 * latA / 2 ∧ Real.sqrt 3 * (3 * latA) / 2 ≤ 27 / 10 * latA
  constructor
  · rw [abs_zero]
    linarith
  · nlinarith

theorem s4d_toy1_disjoint : (6 : ℝ) * (∫ x in (0 : ℝ)..lenL, 4 * π * Real.sinh x ^ 2)
    + 3 * latA * (27 / 10 * latA) * (∫ z in Set.Ioi zPlus, z ^ (-3 : ℝ)) ≤ 10 := by
  have h1 := s4d_core_le
  have hl := s4d_lenL_le
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have hlπ : lenL * π ≤ 3 / 20 * 3.15 :=
    mul_le_mul hl hpi.le hpi0.le (by norm_num)
  have hA : 3 * latA * (27 / 10 * latA) = 27 / 40 := by
    linear_combination (81 / 10 : ℝ) * s4d_latA_sq
  rw [hA, s4d_integral_Ioi_zPlus]
  nlinarith

/-- 玩具模型的 `cap` 数值：由公开的面积界。 -/
theorem s4d_cap_bounds : 179 / 1000 < capArea ∧ capArea < 181 / 1000 ∧
    71 / 1000 < lensArea ∧ lensArea < 72 / 1000 :=
  capArea_lensArea_bounds

theorem s4d_cosh_two_ge : 3 ≤ Real.cosh 2 := by
  rw [Real.cosh_eq]
  have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have h1 := Real.exp_one_gt_d9
  have h2 : 0 < Real.exp (-2) := Real.exp_pos _
  nlinarith

theorem s4d_cosh_four_ge : 26 ≤ Real.cosh 4 := by
  rw [Real.cosh_eq]
  have he : Real.exp 4 = Real.exp 2 * Real.exp 2 := by
    rw [← Real.exp_add]
    norm_num
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have h1 := Real.exp_one_gt_d9
  have h2 : 0 < Real.exp (-4) := Real.exp_pos _
  have hA : (7.38 : ℝ) < Real.exp 2 := by
    rw [he2]
    nlinarith
  have hB : (54 : ℝ) < Real.exp 4 := by
    rw [he]
    nlinarith
  linarith

/-- $\tanh 2\le1$（玩具模型的数值辅助）。 -/
theorem s4d_tanh_two_le : Real.tanh 2 ≤ 1 := (Real.tanh_lt_one 2).le

/-! ### 非退化见证 `toyData₂`

`toyData` 在几个维度上退化（不钻孔、体积为常数、全是顶层点、没有例外点对、提升轴对为空）。`toyData₂` 补上这些维度：

- 钻孔 $j=2$，3 个尖点（腰长 $W=16a/5$，走 `margulis_embedding` 一支）；体积 $10,\ 10.1,\ 10.2$ 严格递增。
- 每次钻孔的测地线 $\ell=1/10$，提升轴对取 $r=2$、$\theta=\pi$、$p=\pi/2$。这时对一切 $n\ge1$ 有 $S^2\ge1/3$，
  $h_1(2)\approx0.12\le2\pi\ell$。离散度量（`toyDiscMetric`）下非单位元的位移都是 $\log3$；`toyDisp` 是螺旋模型中的位移，不小于 $\log3$（`s4d_log3_le_toyDisp`）。
- 群 $\Gamma_i$ 取 `ToyΓ`，提升轴 $X=(M,1)$、$Y=\gamma X\gamma^{-1}$，$\gamma=(N,1)$；$M,N$ 是 $SL(2,\mathbb Z)$ 中的 $\begin{pmatrix}1&2\\0&1\end{pmatrix}$、$\begin{pmatrix}1&0\\2&1\end{pmatrix}$。
  $\mathbb H^3$ 的点取 `ToyΓ`，度量离散（不同点距离为 $\log3$），作用是左乘。等距性 `toyIso` 由离散度量下左乘消去证明。
- 18 个顶层网点（每尖点 6 个，$H=\frac{28}{10}a$）加 1 个非顶层网点。每点 4 个邻点，第 0、1 个邻点的距离落在 $[L,s)$，
  构成唯一的例外点对；连通分量点数为 $2,1,1$。混合剖分 $M=37$：36 个四面体各有一个理想角（每尖点 12 个），
  另 1 个四面体的 4 个角都落在非顶层网点上（链环 4 个顶点）。真顶点 $0$，$T=0$。
- 辅助链环 $n_B=2$，与钻孔次数一致。 -/

/-- `toyData₂` 螺旋模型中提升轴对的位移：$\cosh(\mathrm{toyDisp}\,n)=2S^2+1$，$S^2$ 取 $\ell=1/10$、$\theta=\pi$、$r=2$、$p=\pi/2$。离散度量下实际位移是 $\log3$，它不超过这个值（`s4d_log3_le_toyDisp`）。 -/
noncomputable def toyDisp (n : ℕ) : ℝ :=
  Real.log ((2 * sSq n (1 / 10) π 2 (π / 2) + 1) +
    Real.sqrt ((2 * sSq n (1 / 10) π 2 (π / 2) + 1) ^ 2 - 1))

/-- `toyData₂` 的邻点坐标：$\rho e_1$、$\rho(\frac{12}{13},\frac5{13},0)$、$-\rho e_1$、$-\rho e_2$，$\rho=\tanh s$。 -/
noncomputable def toyPos₂ : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![EuclideanSpace.single 0 (Real.tanh sepS),
    EuclideanSpace.single 0 (Real.tanh sepS * 12 / 13) + EuclideanSpace.single 1 (Real.tanh sepS * 5 / 13),
    EuclideanSpace.single 0 (-Real.tanh sepS), EuclideanSpace.single 1 (-Real.tanh sepS)]

/-- `toyData₂` 的邻点距离：由 Poincaré 距离公式定义。 -/
noncomputable def toyDist₂ (h₁ h₂ : Fin 4) : ℝ :=
  2 * Real.arsinh (‖toyPos₂ h₁ - toyPos₂ h₂‖ /
    Real.sqrt ((1 - ‖toyPos₂ h₁‖ ^ 2) * (1 - ‖toyPos₂ h₂‖ ^ 2)))

/-- `toyData₂` 的混合剖分：第 $t<36$ 个四面体属于尖点 $c=\lfloor t/12\rfloor$，第 0 个角落在该理想顶点，
第 $i=1,2,3$ 个角落在网点 $6c+((t\bmod12)+i-1)\bmod6$；第 36 个四面体的 4 个角都落在网点 18。 -/
def toyCorner₂ (t : Fin 37) (i : Fin 4) : Fin 19 ⊕ Fin 3 :=
  if t.val < 36 then
    if i = 0 then Sum.inr ⟨t.val / 12 % 3, Nat.mod_lt _ (by norm_num)⟩
    else Sum.inl ⟨(6 * (t.val / 12) + (t.val % 12 + i.val - 1) % 6) % 19, Nat.mod_lt _ (by norm_num)⟩
  else Sum.inl ⟨18, by norm_num⟩

/-- 非退化见证。 -/
noncomputable def toyData₂ : KnotData where
  coeffP := fun _ => Finsupp.single 0 1
  sixj := sixjAbs
  nB := 2
  T := 0
  Edge := Empty
  Face := Empty
  tetEdge := Fin.elim0
  tetFace := Fin.elim0
  faceEdge := Empty.elim
  tetFace_edges := fun t => Fin.elim0 t
  face_two := fun f => Empty.elim f
  Jmulti := toyJ 2
  Junred := fun a r N => qBracket (qOf a r) N
  TVr := fun a r => 2 ^ 2 * ((‖qOf a r - (qOf a r)⁻¹‖ ^ 2 / r : ℝ) : ℂ) * ∑ i ∈ colorBox 2 ((r - 1) / 2), ((‖toyJ 2 a r i‖ ^ 2 : ℝ) : ℂ)
  TV3 := 2 ^ 2
  b2 := 2
  drillCount := 2
  vol := fun i => 10 + i / 10
  cusps := fun i => i + 1
  len := fun _ => 1 / 10
  tube := fun _ => 2
  drillSimple := fun _ => True
  LiftPair := fun _ => Unit
  pairR := fun _ => 2
  pairTheta := fun _ => π
  pairP := fun _ => π / 2
  pairG₁ := fun _ => toyX
  pairG₂ := fun _ => toyG * toyX * toyG⁻¹
  JorgDisc := fun _ _ => False
  HPt := ToyΓ
  hptMetric := toyDiscMetric
  Γ := fun _ => ToyΓ
  Γgroup := fun _ => inferInstance
  Γact := fun _ => inferInstance
  Γiso := fun _ => toyIso
  Bdry := ToyΓ
  Γbdry := fun _ => toyBdryAct
  H1 := fun _ => Fin 3 → ℚ
  h1Add := fun _ => inferInstance
  h1Mod := fun _ => inferInstance
  hur := fun _ => toyHur
  InfVol := fun _ _ => True
  coreB0 := fun _ => 1
  coreB2 := fun _ => 2
  coreB3 := fun _ => 0
  midPt := fun _ => (1 : ToyΓ)
  cuspEmbeds := fun w => w ≤ 2 / Real.sqrt 3
  Cusp := Fin 3
  latH := fun _ => 28 / 10 * latA
  latTau := fun _ => 0
  topCount := fun _ => 6
  NetPt := Fin 19
  topCusp := fun v => if h : v.val < 18 then some ⟨v.val / 6, by omega⟩ else none
  Nbr := fun _ => Fin 4
  nbrFintype := fun _ => inferInstanceAs (Fintype (Fin 4))
  nbrPos := fun h => toyPos₂ h
  ballCoord := fun _ _ => 0
  capOverlap := toyCapOverlap
  lensExt := toyLensExt
  lensArc := toyLensArc
  lensArcLen := toyLensArcLen
  lensArcCurv := toyLensArcCurv
  lensHalfCorner := toyHalfCorner
  lensHalfCenter := toyHalfCenter
  coreVol := fun _ => ∫ x in (0 : ℝ)..lenL, 4 * π * Real.sinh x ^ 2
  deepVol := fun _ => 16 * latA / 5 * (28 / 10 * latA) * (∫ z in Set.Ioi zPlus, z ^ (-3 : ℝ))
  Tet := Fin 37
  tetFintype := inferInstanceAs (Fintype (Fin 37))
  cornerAt := toyCorner₂
  linkVerts := fun v => if v.val < 18 then 5 else 4
  cuspLinkVerts := fun _ => 6
  IsSphereTriangulation := fun p f => f + 4 = 2 * p
  IsTorusTriangulation := fun p f => f = 2 * p
  trueVerts := 0
  complexity := 0
  complexityAlm := 0
  minIdealTets := 0
  irredOrient := True
  leftOrd := True
  hypM := fun _ => True
  isSpine := True
  netBase := fun _ => 1
  nbrPt := fun h => toyNbrPt h
  cuspChart := fun _ _ => ((0, 0), 1)
  cuspRegion := fun _ => ∅
  horoHeight := fun _ _ => 1
  compactLift := ∅
  transLen := fun _ => 1
  IsParabolic := fun _ => False
  OnAxis := fun _ _ => False
  Cell := Unit
  cellCompact := fun _ => True
  cellCenter := fun _ => 1
  cellRad := fun _ => 1
  cellVert := fun _ => ∅
  PSp := Unit
  volP := 0
  proj := fun _ => ()
  coreRegion := fun _ => ∅
  deepRegion := fun _ => ∅
  solidAngle := fun _ _ => 4 * π
  MEdge := Unit
  edgeEnds := fun _ => (Sum.inl 0, Sum.inl 0)
  tetEdgeM := fun _ _ => ()
  forest := ∅
  dihedral := fun _ _ => 0

/-- 锚点：$V_K$ 取 $M_0$ 的体积 $10$，与 $P=M_2$ 的体积 $51/5$ 不同。 -/
theorem toyData₂_volK : toyData₂.volK = 10 ∧ toyData₂.vol toyData₂.drillCount = 51 / 5 := by
  constructor
  · norm_num [KnotData.volK, toyData₂]
  · norm_num [toyData₂]

/-- 锚点：19 个网点里 18 个在顶层。 -/
theorem toyData₂_topNum : toyData₂.topNum = 18 := by
  decide

theorem s4d_toy2_waist : toyData₂.waist = 16 * latA / 5 := by
  simp [KnotData.waist, waistOf, toyData₂]

theorem s4d_norm_toyPos₂ (h : Fin 4) : ‖toyPos₂ h‖ = 7 / 25 := by
  apply s4d_norm_eq_of_sq
  fin_cases h <;> simp [toyPos₂, s4d_tanh_sepS, PiLp.single_apply] <;> norm_num

theorem s4d_toy2_sinh (i j : Fin 4) :
    Real.sinh (toyDist₂ i j / 2) = ‖toyPos₂ i - toyPos₂ j‖ * (625 / 576) :=
  s4d_sinh_eq _ _ (s4d_norm_toyPos₂ i) (s4d_norm_toyPos₂ j)

theorem s4d_toy2_coord (i j : Fin 4) (hij : i ≠ j)
    (hne : ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))) :
    (7 / 25 : ℝ) ^ 2 ≤ (toyPos₂ i - toyPos₂ j) 0 ^ 2 + (toyPos₂ i - toyPos₂ j) 1 ^ 2
      + (toyPos₂ i - toyPos₂ j) 2 ^ 2 := by
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl hij
      | exact absurd (Or.inl ⟨rfl, rfl⟩) hne
      | exact absurd (Or.inr ⟨rfl, rfl⟩) hne
      | (simp [toyPos₂, s4d_tanh_sepS, PiLp.single_apply] <;> norm_num)

theorem s4d_toy2_norm_ge (i j : Fin 4) (hij : i ≠ j)
    (hne : ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))) :
    7 / 25 ≤ ‖toyPos₂ i - toyPos₂ j‖ := by
  have h := s4d_toy2_coord i j hij hne
  rw [← s4d_norm_sq] at h
  nlinarith [norm_nonneg (toyPos₂ i - toyPos₂ j)]

theorem s4d_toy2_01 : ‖toyPos₂ 0 - toyPos₂ 1‖ < 11 / 100 := by
  have h : (toyPos₂ 0 - toyPos₂ 1) 0 ^ 2 + (toyPos₂ 0 - toyPos₂ 1) 1 ^ 2
      + (toyPos₂ 0 - toyPos₂ 1) 2 ^ 2 = 98 / 8125 := by
    simp [toyPos₂, s4d_tanh_sepS, PiLp.single_apply] <;> norm_num
  rw [← s4d_norm_sq] at h
  nlinarith [norm_nonneg (toyPos₂ 0 - toyPos₂ 1)]

theorem s4d_toy2_lt_iff (i j : Fin 4) :
    (i ≠ j ∧ toyDist₂ i j < sepS) ↔ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) := by
  constructor
  · rintro ⟨hij, hd⟩
    by_contra hne
    rw [s4d_lt_sepS_iff, s4d_toy2_sinh] at hd
    have h1 := s4d_toy2_norm_ge i j hij hne
    have h2 := s4d_latA_bounds.2
    linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨by decide, ?_⟩
      rw [s4d_lt_sepS_iff, s4d_toy2_sinh]
      have h1 := s4d_toy2_01
      have h2 := s4d_latA_bounds.1
      linarith
    · refine ⟨by decide, ?_⟩
      rw [s4d_lt_sepS_iff, s4d_toy2_sinh, norm_sub_rev]
      have h1 := s4d_toy2_01
      have h2 := s4d_latA_bounds.1
      linarith

open Classical in
theorem s4d_toy2_excEdge (v : toyData₂.NetPt) : toyData₂.excEdgeCount v = 0 := by
  have hc : excEdgeCountOf (fun h₁ h₂ : toyData₂.Nbr v => toyData₂.nbrDist h₁ h₂) sepS = 0 := by
    unfold excEdgeCountOf
    have hno : ∀ e : toyData₂.Nbr v × toyData₂.Nbr v,
        ¬ (e.1 ≠ e.2 ∧ toyData₂.nbrDist e.1 e.2 < sepS) := by
      rintro ⟨i, j⟩ ⟨hij, hd⟩
      have hd2 : toyData₂.nbrDist i j = Real.log 3 := s4d_toy_dist_ne i j hij
      linarith [hd2, s4d_one_le_log3, s4d_sepS_lt_one]
    simp [hno]
  exact hc

/-- 锚点：每个网点恰有一对例外邻点。 -/
theorem toyData₂_excEdgeCount (v : Fin 19) : toyData₂.excEdgeCount v = 0 := by
  exact s4d_toy2_excEdge v

open Classical in
theorem s4d_toy2_card (c : toyData₂.Cusp) :
    (Finset.univ.filter fun v : toyData₂.NetPt => toyData₂.topCusp v = some c).card = 6 := by
  let : DecidableEq toyData₂.Cusp := inferInstanceAs (DecidableEq (Fin 3))
  rw [Finset.filter_congr_decidable]
  revert c
  decide

theorem s4d_sSq_ge (n : ℕ) (hn : 1 ≤ n) : 1 / 3 ≤ sSq n (1 / 10) π 2 (π / 2) := by
  rw [(sSq_zero_pi_div_two n (1 / 10) π 2).2]
  have hA : 0 ≤ coordA n (1 / 10) π 2 ^ 2 := sq_nonneg _
  rcases Nat.lt_or_ge n 2 with h | h
  · have hn1 : n = 1 := by omega
    subst hn1
    have hcos : Real.cos (((1 : ℕ) : ℝ) * π) = -1 := by simp
    have h1 : 1 ≤ Real.cosh (((1 : ℕ) : ℝ) * (1 / 10)) := Real.one_le_cosh _
    have h2 : 2 ≤ Real.sinh 2 := Real.self_le_sinh_iff.2 (by norm_num)
    have h3 : 1 ≤ Real.cosh 2 := Real.one_le_cosh 2
    have hA4 : 4 ≤ coordA 1 (1 / 10) π 2 := by
      unfold coordA
      rw [hcos]
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
        mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3)]
    nlinarith
  · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast h
    have hC : 3 / 5 ≤ coordC n (1 / 10) 2 := by
      unfold coordC
      have hsin : (n : ℝ) * (1 / 10) ≤ Real.sinh ((n : ℝ) * (1 / 10)) :=
        Real.self_le_sinh_iff.2 (by positivity)
      have hc3 := s4d_cosh_two_ge
      have hcpos := Real.cosh_pos 2
      nlinarith
    nlinarith

theorem s4d_cosh_toyDisp (n : ℕ) :
    Real.cosh (toyDisp n) = 2 * sSq n (1 / 10) π 2 (π / 2) + 1 := by
  have hS : 0 ≤ sSq n (1 / 10) π 2 (π / 2) := by
    unfold sSq
    positivity
  unfold toyDisp
  set c := 2 * sSq n (1 / 10) π 2 (π / 2) + 1 with hc
  have hc1 : 1 ≤ c := by
    rw [hc]
    linarith
  set s := Real.sqrt (c ^ 2 - 1) with hs
  have hs2 : s ^ 2 = c ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hy : 0 < c + s := by linarith
  have hinv : (c + s)⁻¹ = c - s := inv_eq_of_mul_eq_one_right (by linear_combination -hs2)
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hy, hinv]
  ring

theorem s4d_log3_le_toyDisp (n : ℕ) (hn : 1 ≤ n) : Real.log 3 ≤ toyDisp n := by
  unfold toyDisp
  apply Real.log_le_log (by norm_num)
  have hS := s4d_sSq_ge n hn
  have hsq : 4 / 3 ≤ Real.sqrt ((2 * sSq n (1 / 10) π 2 (π / 2) + 1) ^ 2 - 1) := by
    have hy : 0 ≤ (2 * sSq n (1 / 10) π 2 (π / 2) + 1) ^ 2 - 1 := by nlinarith
    rw [Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 4 / 3) hy]
    nlinarith
  linarith

open Matrix in
theorem s4d_toy2_model (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ (2 : ℝ) ∧ 0 ≤ π ∧ π ≤ π ∧ 0 ≤ π / 2 ∧ π / 2 ≤ π ∧
      Real.cosh (toyDisp n) = -lorentzInner (helixPt n (1 / 10) π 2) (halfTurn (π / 2) *ᵥ helixPt n (1 / 10) π 2) ∧
      Real.cosh (toyDisp n) = -lorentzInner (helixInvPt n (1 / 10) π 2) (halfTurn (π / 2) *ᵥ helixInvPt n (1 / 10) π 2) := by
  have hp := Real.pi_pos
  have e1 := helix_halfTurn_sSq n (1 / 10) π 2 (π / 2)
  have e2 := helixInv_halfTurn_sSq n (1 / 10) π 2 (π / 2)
  have hc := s4d_cosh_toyDisp n
  refine ⟨by norm_num, hp.le, le_rfl, by positivity, by linarith, ?_, ?_⟩
  · rw [hc]
    linarith
  · rw [hc]
    linarith

/-- $B(4/5)<\pi/5$：玩具模型 `toyData₂` 里用来把 $z_0$ 夹在 $4/5$ 以下（$B$ 在递减支上严格递减）。 -/
theorem s4d_hkB_four_fifths_lt : hkB (4 / 5) < π / 5 := by
  unfold hkB
  have hk : tubeK = 33957 / 10000 := rfl
  rw [hk]
  have hpi := Real.pi_gt_d2
  norm_num
  linarith

theorem s4d_hk_ineq (z : ℝ) (h0 : 4 / 5 ≤ z) (h1 : z ≤ 1) : 17 / 20 * hkD z ≤ hkN z := by
  unfold hkN hkD
  have hz2 : 0 ≤ z := by linarith
  nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)) hz2,
    mul_nonneg (mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)) (mul_nonneg hz2 hz2),
    pow_nonneg hz2 3, pow_nonneg hz2 4, pow_nonneg hz2 5]

theorem s4d_hkNc : Continuous hkN := by
  unfold hkN
  fun_prop

theorem s4d_hkDc : Continuous hkD := by
  unfold hkD
  fun_prop

theorem s4d_hk_integrable (a b : ℝ) (ha : 16 / 25 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    IntervalIntegrable (fun z => hkN z / hkD z) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div s4d_hkNc.continuousOn s4d_hkDc.continuousOn
  intro z hz
  rw [Set.uIcc_of_le hab] at hz
  exact (hkN_hkD_pos (le_trans ha hz.1) (le_trans hz.2 hb)).2.ne'

theorem s4d_toy_drilled : (0 : ℝ) < 1 / 10 ∧ (1 / 10 : ℝ) < lenL := by
  refine ⟨by norm_num, ?_⟩
  have h := s4d_log43_gt
  have hL : lenL = 1 / 2 * Real.log (4 / 3) := rfl
  rw [hL]
  linarith

/-- 第 $i$ 次钻孔的体积增量在玩具模型里不超过 $\frac k4\int_{z_0}^1N/D$：$z_0\in(16/25,4/5)$，积分 $\ge 17/100$。 -/
theorem s4d_toy2_drill_inc (z₀ : ℝ) (hz0 : Real.sqrt (Real.sqrt 5 - 2) ≤ z₀) (hz1 : z₀ ≤ 1)
    (hB : hkB z₀ = 2 * π * (1 / 10)) :
    (1 / 10 : ℝ) ≤ tubeK / 4 * ∫ z in z₀..1, hkN z / hkD z := by
  have hlo : 16 / 25 < z₀ := lower_limit_gt s4d_toy_drilled.2.le hz0 hz1 hB
  obtain ⟨hsq16, hanti⟩ := hkB_strictAntiOn
  have hhi : z₀ < 4 / 5 := by
    by_contra hcon
    have hge : 4 / 5 ≤ z₀ := not_lt.mp hcon
    have hmono : hkB z₀ ≤ hkB (4 / 5) :=
      hanti.antitoneOn ⟨by linarith, by norm_num⟩ ⟨hz0, hz1⟩ hge
    have := s4d_hkB_four_fifths_lt
    linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (s4d_hk_integrable z₀ (4 / 5) hlo.le (by norm_num) hhi.le)
    (s4d_hk_integrable (4 / 5) 1 (by norm_num) le_rfl (by norm_num))
  have hfirst : 0 ≤ ∫ z in z₀..4 / 5, hkN z / hkD z := by
    apply intervalIntegral.integral_nonneg hhi.le
    intro z hz
    have hp := hkN_hkD_pos (le_trans hlo.le hz.1) (by linarith [hz.2])
    exact (div_pos hp.1 hp.2).le
  have hsecond : (17 / 100 : ℝ) ≤ ∫ z in (4 / 5 : ℝ)..1, hkN z / hkD z := by
    have hconst : ∫ _z in (4 / 5 : ℝ)..1, (17 / 20 : ℝ) = (1 - 4 / 5) * (17 / 20) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    have hmono : ∫ _z in (4 / 5 : ℝ)..1, (17 / 20 : ℝ) ≤ ∫ z in (4 / 5 : ℝ)..1, hkN z / hkD z := by
      apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        (s4d_hk_integrable (4 / 5) 1 (by norm_num) le_rfl (by norm_num))
      intro z hz
      have hp := hkN_hkD_pos (by linarith [hz.1]) hz.2
      rw [le_div_iff₀ hp.2]
      exact s4d_hk_ineq z hz.1 hz.2
    rw [hconst] at hmono
    linarith
  have hk : tubeK = 33957 / 10000 := rfl
  rw [← hsplit, hk]
  norm_num at hsecond
  nlinarith

theorem s4d_toy2_drill (i : ℕ) (hi : i < 2) (z₀ : ℝ) (h0 : Real.sqrt (Real.sqrt 5 - 2) ≤ z₀)
    (h1 : z₀ ≤ 1) (hB : hkB z₀ = 2 * π * toyData₂.len i) :
    toyData₂.vol (i + 1) - toyData₂.vol i ≤ tubeK / 4 * ∫ z in z₀..1, hkN z / hkD z := by
  have hv : toyData₂.vol (i + 1) - toyData₂.vol i = 1 / 10 := by
    interval_cases i <;> norm_num [toyData₂]
  rw [hv]
  exact s4d_toy2_drill_inc z₀ h0 h1 hB

theorem s4d_toy2_tube : tubeH1 2 ≤ 2 * π * (1 / 10) := by
  unfold tubeH1
  have hc := s4d_cosh_four_ge
  have ht := s4d_tanh_two_le
  have hpi := Real.pi_gt_d2
  have hk : tubeK = 33957 / 10000 := rfl
  have h4 : (2 : ℝ) * 2 = 4 := by norm_num
  rw [hk, h4]
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem s4d_toy1_adams (i : ℕ) (hi : i ≤ 0) (_ : True) :
    ((toyData.cusps i : ℕ) : ℝ) * v3 ≤ toyData.vol i := by
  have : i = 0 := by omega
  subst this
  norm_num [toyData]
  linarith [v3_bounds.2]

theorem s4d_toy2_adams (i : ℕ) (hi : i ≤ 2) (_ : True) :
    ((toyData₂.cusps i : ℕ) : ℝ) * v3 ≤ toyData₂.vol i := by
  interval_cases i <;> norm_num [toyData₂] <;> linarith [v3_bounds.2]

theorem s4d_laurent_one (t : ℂ) : laurentEval (Finsupp.single (0 : ℤ) (1 : ℂ)) t = 1 := by
  simp [laurentEval]

theorem s4d_cap_integral_nonneg :
    0 ≤ ∫ x in lenL / 2..lenL, 2 * π * (1 - Real.tanh (lenL / 2) / Real.tanh x) * Real.sinh x ^ 2 := by
  have hL : 0 < lenL := s4d_lenL_pos
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b → Real.tanh a ≤ Real.tanh b := by
    intro a b ha hab
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
      div_le_div_iff₀ (Real.cosh_pos a) (Real.cosh_pos b)]
    have h1 : 0 ≤ Real.sinh (b - a) := Real.sinh_nonneg_iff.2 (by linarith)
    rw [Real.sinh_sub] at h1
    nlinarith
  apply intervalIntegral.integral_nonneg (by linarith)
  intro x hx
  have htp : 0 < Real.tanh (lenL / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 (by linarith)) (Real.cosh_pos _)
  have htx : Real.tanh (lenL / 2) ≤ Real.tanh x := key _ _ (by linarith) hx.1
  have hratio : Real.tanh (lenL / 2) / Real.tanh x ≤ 1 := by
    rw [div_le_one (lt_of_lt_of_le htp htx)]
    exact htx
  exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg _)



theorem s4d_diam_aux (p q : EuclideanSpace ℝ (Fin 3)) (hp : ‖p‖ = 7 / 25) (hq : ‖q‖ = 7 / 25) :
    inner ℝ p ((‖p‖)⁻¹ • p) = ‖p‖ ∧ inner ℝ p ((‖q‖)⁻¹ • q) ≤ ‖q‖ := by
  constructor
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hp]
    norm_num
  · rw [real_inner_smul_right, hq]
    have h := real_inner_le_norm p q
    rw [hq, hp] at h
    norm_num
    linarith

theorem s4d_diam1 (h₁ h₂ : Fin 4) :
    ∃ w : EuclideanSpace ℝ (Fin 3), ‖w‖ ≤ Real.tanh sepS ∧
      inner ℝ w ((‖toyPos h₂‖)⁻¹ • toyPos h₂) = ‖toyPos h₂‖ ∧
      inner ℝ w ((‖toyPos h₁‖)⁻¹ • toyPos h₁) ≤ ‖toyPos h₁‖ :=
  ⟨toyPos h₂, by rw [s4d_norm_toyPos, s4d_tanh_sepS], (s4d_diam_aux _ _ (s4d_norm_toyPos h₂) (s4d_norm_toyPos h₁)).1,
    (s4d_diam_aux _ _ (s4d_norm_toyPos h₂) (s4d_norm_toyPos h₁)).2⟩

theorem s4d_diam2 (h₁ h₂ : Fin 4) :
    ∃ w : EuclideanSpace ℝ (Fin 3), ‖w‖ ≤ Real.tanh sepS ∧
      inner ℝ w ((‖toyPos₂ h₂‖)⁻¹ • toyPos₂ h₂) = ‖toyPos₂ h₂‖ ∧
      inner ℝ w ((‖toyPos₂ h₁‖)⁻¹ • toyPos₂ h₁) ≤ ‖toyPos₂ h₁‖ :=
  ⟨toyPos₂ h₂, by rw [s4d_norm_toyPos₂, s4d_tanh_sepS], (s4d_diam_aux _ _ (s4d_norm_toyPos₂ h₂) (s4d_norm_toyPos₂ h₁)).1,
    (s4d_diam_aux _ _ (s4d_norm_toyPos₂ h₂) (s4d_norm_toyPos₂ h₁)).2⟩

theorem s4d_poincare1 (h₁ h₂ : Fin 4) :
    Real.sinh (toyDist h₁ h₂ / 2) =
      ‖toyPos h₁ - toyPos h₂‖ / Real.sqrt ((1 - ‖toyPos h₁‖ ^ 2) * (1 - ‖toyPos h₂‖ ^ 2)) := by
  unfold toyDist
  exact s4d_sinh_arsinh_half _

theorem s4d_poincare2 (h₁ h₂ : Fin 4) :
    Real.sinh (toyDist₂ h₁ h₂ / 2) =
      ‖toyPos₂ h₁ - toyPos₂ h₂‖ / Real.sqrt ((1 - ‖toyPos₂ h₁‖ ^ 2) * (1 - ‖toyPos₂ h₂‖ ^ 2)) := by
  unfold toyDist₂
  exact s4d_sinh_arsinh_half _

theorem s4d_toy2_disjoint : ∑ _v : Fin 19, (∫ x in (0 : ℝ)..lenL, 4 * π * Real.sinh x ^ 2) +
    ∑ _c : Fin 3, 16 * latA / 5 * (28 / 10 * latA) * (∫ z in Set.Ioi zPlus, z ^ (-3 : ℝ)) ≤ 51 / 5 := by
  have h1 := s4d_core_le
  have hl := s4d_lenL_le
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have hlπ : lenL * π ≤ 3 / 20 * 3.15 := mul_le_mul hl hpi.le hpi0.le (by norm_num)
  have hB : 16 * latA / 5 * (28 / 10 * latA) = 56 / 75 := by
    linear_combination (224 / 25 : ℝ) * s4d_latA_sq
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hB, s4d_integral_Ioi_zPlus]
  push_cast
  linarith [h1, hlπ]

open Classical in
theorem s4d_toy1_top (c : toyData.Cusp) :
    toyData.topCount c = 3 * (⌊toyData.latH c / latA⌋).toNat ∧
      (Finset.univ.filter fun v : toyData.NetPt => toyData.topCusp v = some c).card = toyData.topCount c := by
  have hfl : ⌊(27 / 10 * latA) / latA⌋ = 2 := by
    rw [mul_div_assoc, div_self s4d_latA_pos.ne', mul_one]
    rw [Int.floor_eq_iff]
    norm_num
  refine ⟨?_, ?_⟩
  · show 6 = 3 * (⌊27 / 10 * latA / latA⌋).toNat
    rw [hfl]
    norm_num
  · rw [Finset.filter_true_of_mem (p := fun v : toyData.NetPt => toyData.topCusp v = some c) (fun _ _ => rfl)]
    exact Finset.card_univ.trans (Fintype.card_fin 6)

open Classical in
theorem s4d_toy2_topCount (c : toyData₂.Cusp) :
    toyData₂.topCount c = 3 * (⌊toyData₂.latH c / latA⌋).toNat ∧
      (Finset.univ.filter fun v : toyData₂.NetPt => toyData₂.topCusp v = some c).card = toyData₂.topCount c := by
  have hfl : ⌊(28 / 10 * latA) / latA⌋ = 2 := by
    rw [mul_div_assoc, div_self s4d_latA_pos.ne', mul_one]
    rw [Int.floor_eq_iff]
    norm_num
  refine ⟨?_, ?_⟩
  · show 6 = 3 * (⌊28 / 10 * latA / latA⌋).toNat
    rw [hfl]
    norm_num
  · rw [show toyData₂.topCount c = 6 from rfl]
    exact s4d_toy2_card c

theorem s4d_toy2_reduced (c : Fin 3) :
    |toyData₂.latTau c| ≤ toyData₂.waist / 2 ∧
      Real.sqrt 3 * toyData₂.waist / 2 ≤ toyData₂.latH c := by
  rw [s4d_toy2_waist]
  have hA := s4d_latA_bounds.1
  have h3 := s4d_sqrt3_bounds.2
  show |(0 : ℝ)| ≤ 16 * latA / 5 / 2 ∧ Real.sqrt 3 * (16 * latA / 5) / 2 ≤ 28 / 10 * latA
  constructor
  · rw [abs_zero]
    linarith
  · nlinarith

/-- 锚点：`toyData` 的邻点 $\tanh s\,e_1$ 与 $-\tanh s\,e_1$ 夹角为 $\pi$，与 $\tanh s\,e_2$ 夹角为 $\pi/2$。 -/
theorem toyData_nbrAngle :
    toyData.nbrAngle (v := (0 : Fin 6)) (0 : Fin 4) (1 : Fin 4) = π ∧
      toyData.nbrAngle (v := (0 : Fin 6)) (0 : Fin 4) (2 : Fin 4) = π / 2 := by
  have hne : toyPos 0 ≠ 0 := by
    intro h
    have := s4d_norm_toyPos 0
    rw [h, norm_zero] at this
    norm_num at this
  have hneg : toyPos 1 = -toyPos 0 := by
    ext k
    fin_cases k <;> simp [toyPos]
  have hperp : inner ℝ (toyPos 0) (toyPos 2) = 0 := by
    simp [toyPos, PiLp.inner_apply, Fin.sum_univ_three, PiLp.single_apply]
  constructor
  · show InnerProductGeometry.angle (toyPos 0) (toyPos 1) = π
    rw [hneg, InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle_self hne]
    ring
  · show InnerProductGeometry.angle (toyPos 0) (toyPos 2) = π / 2
    exact (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).1 hperp

theorem s4d_lenL_le_sepS : lenL ≤ sepS := by
  rw [lenL_eq_half_sepS]
  linarith [s4d_sepS_pos]

theorem s4d_sinh_lenL_half_le : Real.sinh (lenL / 2) ≤ latA / 4 := by
  have hL : Real.sinh lenL = latA / 2 := by
    rw [lenL_eq_half_sepS]
    unfold latA
    ring
  have h2 : lenL = 2 * (lenL / 2) := by ring
  rw [h2, Real.sinh_two_mul] at hL
  have hs : 0 ≤ Real.sinh (lenL / 2) := Real.sinh_nonneg_iff.2 (by linarith [s4d_lenL_pos])
  have hc : 1 ≤ Real.cosh (lenL / 2) := Real.one_le_cosh _
  nlinarith [mul_nonneg hs (sub_nonneg.2 hc)]

theorem s4d_toy1_nbr_dist (h₁ h₂ : Fin 4) (hne : h₁ ≠ h₂) : lenL ≤ toyDist h₁ h₂ := by
  have h := not_lt.1 (s4d_toy1_dist_not_lt h₁ h₂ hne)
  linarith [s4d_lenL_le_sepS]

theorem s4d_toy2_01_ge : (1 / 10 : ℝ) ≤ ‖toyPos₂ 0 - toyPos₂ 1‖ := by
  have h : (toyPos₂ 0 - toyPos₂ 1) 0 ^ 2 + (toyPos₂ 0 - toyPos₂ 1) 1 ^ 2
      + (toyPos₂ 0 - toyPos₂ 1) 2 ^ 2 = 98 / 8125 := by
    simp [toyPos₂, s4d_tanh_sepS, PiLp.single_apply] <;> norm_num
  rw [← s4d_norm_sq] at h
  nlinarith [norm_nonneg (toyPos₂ 0 - toyPos₂ 1)]

theorem s4d_toy2_nbr_dist (h₁ h₂ : Fin 4) (hne : h₁ ≠ h₂) : lenL ≤ toyDist₂ h₁ h₂ := by
  by_cases hc : (h₁ = 0 ∧ h₂ = 1) ∨ (h₁ = 1 ∧ h₂ = 0)
  · have hsin : Real.sinh (lenL / 2) ≤ Real.sinh (toyDist₂ h₁ h₂ / 2) := by
      have h1 := s4d_toy2_01_ge
      have h2 := s4d_latA_bounds.2
      have h3 := s4d_sinh_lenL_half_le
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [s4d_toy2_sinh]
        linarith
      · rw [s4d_toy2_sinh, norm_sub_rev]
        linarith
    have := Real.sinh_le_sinh.1 hsin
    linarith
  · have hn : ¬ toyDist₂ h₁ h₂ < sepS := fun hd => hc ((s4d_toy2_lt_iff h₁ h₂).1 ⟨hne, hd⟩)
    linarith [not_lt.1 hn, s4d_lenL_le_sepS]

theorem s4d_unred_toy1 (a r N : ℕ) :
    ‖toyData.Junred a r N‖ = ‖qBracket (qOf a r) N‖ *
      ‖laurentEval (toyData.coeffP N) (qOf a r ^ 2)‖ := by
  show ‖qBracket (qOf a r) N‖ = ‖qBracket (qOf a r) N‖ *
    ‖laurentEval (Finsupp.single (0 : ℤ) (1 : ℂ)) (qOf a r ^ 2)‖
  rw [s4d_laurent_one, norm_one, mul_one]

theorem s4d_unred_toy2 (a r N : ℕ) :
    ‖toyData₂.Junred a r N‖ = ‖qBracket (qOf a r) N‖ *
      ‖laurentEval (toyData₂.coeffP N) (qOf a r ^ 2)‖ := by
  show ‖qBracket (qOf a r) N‖ = ‖qBracket (qOf a r) N‖ *
    ‖laurentEval (Finsupp.single (0 : ℤ) (1 : ℂ)) (qOf a r ^ 2)‖
  rw [s4d_laurent_one, norm_one, mul_one]

/-! ### 两个玩具模型共用的标准事实 -/

/-- 两个角半径 $\alpha\in(0,\pi/2)$ 的球冠在冠心角距 $\vartheta$ 时的交集面积公式：$\vartheta<2\alpha$ 时为
$2\pi-4\cos\alpha\arccos\frac{\tan(\vartheta/2)}{\tan\alpha}-4\arcsin\frac{\sin(\vartheta/2)}{\sin\alpha}$，否则为 $0$。
只供见证用。 -/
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

/-- 锚点：$\alpha=\vartheta=\pi/3$ 时 $\tan(\pi/6)/\tan(\pi/3)=1/3$、$\sin(\pi/6)/\sin(\pi/3)=1/\sqrt3$，
$\arccos(1/3)=2\arcsin(1/\sqrt3)$，值为 $2\pi-8\arcsin(1/\sqrt3)\approx1.35935$。 -/
theorem lensFormula_anchor_pi_div_three :
    lensFormula (π / 3) (π / 3) = 2 * π - 8 * Real.arcsin (1 / Real.sqrt 3) := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3p : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hc : π / 3 < 2 * (π / 3) := by linarith [Real.pi_pos]
  have htan6 : Real.tan (π / 6) = 1 / Real.sqrt 3 := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_six, Real.cos_pi_div_six]
    field_simp
  have htan3 : Real.tan (π / 3) = Real.sqrt 3 := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_three, Real.cos_pi_div_three]
    field_simp
  have hx : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, hs3]; norm_num
  have hx0 : 0 ≤ 1 / Real.sqrt 3 := by positivity
  have hx1 : 1 / Real.sqrt 3 ≤ 1 := by rw [div_le_one hs3p]; nlinarith
  set θ := Real.arcsin (1 / Real.sqrt 3) with hθ
  have hθ0 : 0 ≤ θ := Real.arcsin_nonneg.2 hx0
  have hθ1 : θ ≤ π / 2 := Real.arcsin_le_pi_div_two _
  have hsinθ : Real.sin θ = 1 / Real.sqrt 3 := Real.sin_arcsin (by linarith) hx1
  have hacos : Real.arccos (1 / 3) = 2 * θ := by
    have hcos : Real.cos (2 * θ) = 1 / 3 := by
      rw [Real.cos_two_mul, Real.cos_sq', hsinθ, hx]
      norm_num
    rw [← hcos, Real.arccos_cos (by linarith) (by linarith)]
  unfold lensFormula
  rw [if_pos hc, show π / 3 / 2 = π / 6 by ring, htan6, htan3, Real.sin_pi_div_six, Real.sin_pi_div_three,
    Real.cos_pi_div_three]
  have e1 : 1 / Real.sqrt 3 / Real.sqrt 3 = 1 / 3 := by field_simp; rw [hs3]
  have e2 : (1 / 2 : ℝ) / (Real.sqrt 3 / 2) = 1 / Real.sqrt 3 := by field_simp
  rw [e1, e2, hacos]
  ring

/-- 只供见证用的两条事实，与纽结数据无关，不被任何前提结构引用：两个全等球冠的交集面积等于 `lensFormula`，
且随冠心角距单调不增。前者是由 Gauss–Bonnet 公式与球面三角推导出的透镜面积公式，为真靠这一推导与数值核对；
后者可对公式求导验证；出处待查。 -/
structure LensFacts : Prop where
  /-- 两个角半径 $\alpha\in(0,\pi/2)$ 的球冠的交集面积等于 `lensFormula α`（冠心角距的函数）。 -/
  lens_area : ∀ e f : EuclideanSpace ℝ (Fin 3), e ≠ 0 → f ≠ 0 → ∀ α : ℝ, 0 < α → α < π / 2 →
    sphereArea (sphCap e α ∩ sphCap f α) = ENNReal.ofReal (lensFormula α (InnerProductGeometry.angle e f))
  /-- `lensFormula α` 在 $[0,\pi]$ 上单调不增。 -/
  lens_antitone : ∀ α : ℝ, 0 < α → α < π / 2 → ∀ ϑ₁ ϑ₂ : ℝ, 0 ≤ ϑ₁ → ϑ₁ ≤ ϑ₂ → ϑ₂ ≤ π →
    lensFormula α ϑ₂ ≤ lensFormula α ϑ₁

/-- $0<U<1$。 -/
private theorem n3g_capU_bounds : 0 < capU ∧ capU < 1 := by
  have hs := s4d_sepS_pos
  have hU0 : 0 < capU := by
    unfold capU
    exact div_pos (Real.sinh_pos_iff.2 (by linarith)) (Real.sinh_pos_iff.2 (by linarith))
  have hU2 := cap_exact.1
  exact ⟨hU0, by nlinarith⟩

/-- `toyCapOverlap` 就是角半径 $\arcsin U$ 的透镜面积公式。 -/
private theorem n3g_toyCapOverlap_eq (ϑ : ℝ) : toyCapOverlap ϑ = lensFormula (Real.arcsin capU) ϑ := by
  obtain ⟨hU0, hU1⟩ := n3g_capU_bounds
  have hsinα : Real.sin (Real.arcsin capU) = capU := Real.sin_arcsin (by linarith) hU1.le
  unfold toyCapOverlap lensFormula toyLensArcCurv toyLensExt toyLensArc toyHalfCenter toyHalfCorner capC
  rw [hsinα]
  split_ifs <;> ring

/-- 角半径 $\alpha=\arcsin U$ 满足 $0<\alpha<\pi/2$。 -/
private theorem n3g_alpha_bounds : 0 < Real.arcsin capU ∧ Real.arcsin capU < π / 2 := by
  obtain ⟨hU0, hU1⟩ := n3g_capU_bounds
  exact ⟨Real.arcsin_pos.2 hU0, Real.arcsin_lt_pi_div_two.2 hU1⟩

/-- 锚点：冠心角距 $0$ 时重叠面积是整个球冠面积 $A$，冠心角距 $\pi$ 时为 $0$。 -/
theorem toyCapOverlap_anchor : toyCapOverlap 0 = capArea ∧ toyCapOverlap π = 0 := by
  obtain ⟨hU0, hU1⟩ := n3g_capU_bounds
  have hα0 : 0 < Real.arcsin capU := Real.arcsin_pos.2 hU0
  have hαπ : Real.arcsin capU < π / 2 := Real.arcsin_lt_pi_div_two.2 hU1
  constructor
  · unfold toyCapOverlap toyLensArcCurv toyLensExt toyLensArc toyHalfCenter toyHalfCorner capArea
    have hc : (0 : ℝ) < 2 * Real.arcsin capU := by linarith
    simp only [hc, ↓reduceIte, zero_div, Real.sin_zero, Real.tan_zero, Real.arcsin_zero, Real.arccos_zero]
    ring
  · unfold toyCapOverlap
    have hc : ¬ π < 2 * Real.arcsin capU := by linarith
    simp only [hc, ↓reduceIte]

/-- 玩具模型的重叠面积随冠心角距单调不增（`AuthorAssertions.cap_overlap_antitone`）：`LensFacts` 的透镜面积单调性推出。 -/
private theorem n3g_toy_cap_antitone (hS : LensFacts) (D : KnotData) (hcap : D.capOverlap = toyCapOverlap) :
    ∀ ϑ₁ ϑ₂ : ℝ, 0 ≤ ϑ₁ → ϑ₁ ≤ ϑ₂ → ϑ₂ ≤ π → D.capOverlap ϑ₂ ≤ D.capOverlap ϑ₁ := fun ϑ₁ ϑ₂ h0 h12 h2 => by
  rw [hcap, n3g_toyCapOverlap_eq, n3g_toyCapOverlap_eq]
  exact hS.lens_antitone _ n3g_alpha_bounds.1 n3g_alpha_bounds.2 ϑ₁ ϑ₂ h0 h12 h2

open Pointwise Matrix in
def NewStdFacts (D : KnotData) : Prop :=
  (∀ i ≤ D.drillCount, Submodule.span ℚ (Set.range fun g : D.Γ i => Multiplicative.toAdd (D.hur i g)) = ⊤) ∧
  (∀ i ≤ D.drillCount, D.hypM i → ∀ H : Subgroup (D.Γ i), H.index = 0 → D.InfVol i H) ∧
  (∀ i ≤ D.drillCount, D.coreB0 i + D.coreB2 i = D.b1 i + D.coreB3 i) ∧
  (∀ i ≤ D.drillCount, D.coreB0 i = 1) ∧
  (∀ i ≤ D.drillCount, D.coreB3 i = 0) ∧
  (∀ i ≤ D.drillCount, D.cusps i ≤ D.coreB2 i + 1) ∧
  (∀ i < D.drillCount, D.hypM i → ∀ (pr : D.LiftPair i) (n : ℕ), 1 ≤ n →
    ¬ Commute (D.pairX pr n) (D.pairY pr n)) ∧
  (∀ i < D.drillCount, D.hypM i → ∀ (pr : D.LiftPair i) (n : ℕ), 1 ≤ n →
    Commute (D.kerA pr n) (D.kerB pr n) → D.fixSet (D.kerB pr n) = D.fixSet (D.kerA pr n)) ∧
  (∀ i < D.drillCount, D.hypM i → ∀ (pr : D.LiftPair i) (n : ℕ), 1 ≤ n →
    (D.pairY pr n)⁻¹ • D.fixSet (D.kerA pr n) = D.fixSet (D.kerA pr n) →
      Commute (D.pairY pr n)⁻¹ (D.kerA pr n)) ∧
  (∀ i < D.drillCount, D.hypM i → ∀ (pr : D.LiftPair i) (n : ℕ), 1 ≤ n →
    0 ≤ D.pairR pr ∧ 0 ≤ D.pairTheta pr ∧ D.pairTheta pr ≤ π ∧ 0 ≤ D.pairP pr ∧ D.pairP pr ≤ π ∧
    Real.cosh (D.dispFwd pr n) ≤ -lorentzInner (helixPt n (D.len i) (D.pairTheta pr) (D.pairR pr))
        (halfTurn (D.pairP pr) *ᵥ helixPt n (D.len i) (D.pairTheta pr) (D.pairR pr)) ∧
    Real.cosh (D.dispBwd pr n) ≤ -lorentzInner (helixInvPt n (D.len i) (D.pairTheta pr) (D.pairR pr))
        (halfTurn (D.pairP pr) *ᵥ helixInvPt n (D.len i) (D.pairTheta pr) (D.pairR pr))) ∧
  (D.hypM D.drillCount → ∀ c : D.Cusp, D.deepVol c = D.waist * D.latH c * (∫ z in Set.Ioi zPlus, z ^ (-3 : ℝ)))

/-- 两个玩具模型共用的标准事实：在 `SphereCapArea` 与 `LensFacts` 成立时，透镜数据取 `toy…` 系列定义的数据满足
`GeomStandard`，只要两种三角剖分谓词满足面数公式、距离公式成立。 -/
private theorem n3g_toy_std (hC : SphereCapArea) (hS : LensFacts) (D : KnotData) (hcap : D.capOverlap = toyCapOverlap) (hext : D.lensExt = toyLensExt)
    (harc : D.lensArc = toyLensArc) (hlen : D.lensArcLen = toyLensArcLen) (hcurv : D.lensArcCurv = toyLensArcCurv)
    (hcor : D.lensHalfCorner = toyHalfCorner) (hcen : D.lensHalfCenter = toyHalfCenter)
    (hsl : ∀ p f, D.IsSphereTriangulation p f → f + 4 = 2 * p)
    (htl : ∀ p f, D.IsTorusTriangulation p f → f = 2 * p)
    (cz : D.cusps 0 = 1) (cd : ∀ i < D.drillCount, D.cusps (i + 1) = D.cusps i + 1)
    (ds : ∀ i < D.drillCount, 0 < D.tube i → D.drillSimple i)
    (tg : ∀ i < D.drillCount, ∀ ρ : ℝ, (∀ pr : D.LiftPair i, ρ < D.pairR pr) → ρ ≤ D.tube i)
    (em : ∀ w w' : ℝ, D.cuspEmbeds w → 0 < w' → w' ≤ w → D.cuspEmbeds w')
    (rb : ∀ c : D.Cusp, |D.latTau c| ≤ D.waist / 2 ∧ Real.sqrt 3 * D.waist / 2 ≤ D.latH c)
    (io : D.hypM D.drillCount → D.irredOrient) (hn : NewStdFacts D) :
    GeomStandard D := by
  obtain ⟨hsp, hif, hce, hcb0, hcb3, hbs, hpn, hcf, hfs, hmp, hdv⟩ := hn
  obtain ⟨hU0, hU1⟩ := n3g_capU_bounds
  have hsinα : Real.sin (Real.arcsin capU) = capU := Real.sin_arcsin (by linarith) hU1.le
  have hαπ : Real.arcsin capU < π / 2 := Real.arcsin_lt_pi_div_two.2 hU1
  refine
    { lattice_cover := lattice_covers_circumradius
      sphere_area := sphereArea_univ
      cusps_zero := cz
      cusps_drill := cd
      drilled_simple := ds
      tube_ge_of_pairs := tg
      embeds_mono := em
      reduced_basis := rb
      irreducible_orientable := io
      sphere_cap := hC
      cap_inter_null := fun e f _ _ α _ h => by rw [sphCap_inter_eq_empty h, MeasureTheory.measure_empty]
      cap_inter_eq := fun e f he hf => by
        rw [hcap, n3g_toyCapOverlap_eq]
        exact hS.lens_area e f he hf _ n3g_alpha_bounds.1 n3g_alpha_bounds.2
      gauss_bonnet_lens := fun ϑ _ h1 => by
        rw [hcap, hcurv, hext]
        unfold toyCapOverlap
        simp only [h1, ↓reduceIte]
        ring
      small_circle_length := fun ϑ _ _ => by
        rw [hlen, harc, hsinα]
        rfl
      small_circle_curvature := fun ϑ _ _ => by
        rw [hcurv, hlen, hsinα]
        unfold toyLensArcCurv toyLensArcLen capC
        field_simp
      right_triangle_sin := fun ϑ h0 h1 => by
        rw [hcor, hsinα]
        have hs0 : 0 ≤ Real.sin (ϑ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        have hs1 : Real.sin (ϑ / 2) ≤ capU := by
          rw [← hsinα]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hαπ.le (by linarith)
        have hx0 : 0 ≤ Real.sin (ϑ / 2) / capU := div_nonneg hs0 hU0.le
        have hx1 : Real.sin (ϑ / 2) / capU ≤ 1 := (div_le_one hU0).2 hs1
        exact ⟨Real.arcsin_nonneg.2 hx0, Real.arcsin_le_pi_div_two _, Real.sin_arcsin (by linarith) hx1⟩
      right_triangle_cos := fun ϑ h0 h1 => by
        rw [hcen]
        have htα : 0 < Real.tan (Real.arcsin capU) :=
          Real.tan_pos_of_pos_of_lt_pi_div_two (Real.arcsin_pos.2 hU0) hαπ
        have ht0 : 0 ≤ Real.tan (ϑ / 2) := Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by linarith)
        have ht1 : Real.tan (ϑ / 2) < Real.tan (Real.arcsin capU) :=
          Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) hαπ (by linarith)
        have hx0 : 0 ≤ Real.tan (ϑ / 2) / Real.tan (Real.arcsin capU) := div_nonneg ht0 htα.le
        have hx1 : Real.tan (ϑ / 2) / Real.tan (Real.arcsin capU) ≤ 1 := (div_le_one htα).2 ht1.le
        exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.2 hx0, Real.cos_arccos (by linarith) hx1⟩
      sphere_triangulation_faces := hsl
      torus_triangulation_faces := htl
      hur_span := hsp
      infVol_of_index := hif
      core_euler := hce
      core_b0 := hcb0
      core_b3 := hcb3
      boundary_span := hbs
      pair_noncomm := hpn
      commute_fix := hcf
      fix_stab_commute := hfs
      model_placement := hmp
      deep_vol := hdv
      ball_dist := sorry
      ball_norm := sorry
      ball_sphere := sorry
      trans_disp := sorry
      trans_disp_eq := sorry
      axis_midpoint := sorry
      centralizer_cyclic := sorry
      stab_parabolic := sorry
      para_disp := sorry
      horo_lip := sorry
      other_top_height := sorry
      core_polar := sorry
      solid_angle_bound := sorry
      solid_angle_le := sorry
      solid_angle_integrable := sorry
      proj_eq_iff := sorry
      dihedral_sum := sorry }

theorem toy1_b1 (i : ℕ) : toyData.b1 i = 3 :=
  Module.finrank_fin_fun ℚ

theorem toy2_b1 (i : ℕ) : toyData₂.b1 i = 3 :=
  Module.finrank_fin_fun ℚ

theorem toy1_newStd : NewStdFacts toyData := by
  refine ⟨fun _ _ => toyHur_span, fun _ _ _ _ _ => trivial, fun i _ => ?_, fun _ _ => rfl,
    fun _ _ => rfl, fun i _ => ?_, fun i hi => absurd hi (Nat.not_lt_zero i),
    fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => absurd hi (Nat.not_lt_zero i),
    fun i hi => absurd hi (Nat.not_lt_zero i), fun _ c => ?_⟩
  · show 1 + 2 = toyData.b1 i + 0
    simp [toy1_b1]
  · obtain rfl := Nat.le_zero.1 ‹i ≤ toyData.drillCount›
    show 0 + 1 ≤ 2 + 1
    norm_num
  · rw [s4d_toy1_waist]
    rfl

theorem toy2_cosh_le (n : ℕ) (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) (hxl : x ≤ Real.log 3) :
    Real.cosh x ≤ Real.cosh (toyDisp n) := by
  rw [Real.cosh_le_cosh, abs_of_nonneg hx, abs_of_nonneg (hx.trans (hxl.trans (s4d_log3_le_toyDisp n hn)))]
  exact hxl.trans (s4d_log3_le_toyDisp n hn)

theorem toy2_newStd : NewStdFacts toyData₂ := by
  refine ⟨fun _ _ => toyHur_span, fun _ _ _ _ _ => trivial, fun i _ => ?_, fun _ _ => rfl,
    fun _ _ => rfl, fun i _ => ?_, fun _ _ _ _ n hn => toyX_pow_not_commute n hn,
    fun _ _ _ pr n hn hc => absurd hc (toy_not_commute_kerAB n hn), fun _ _ _ _ n hn h => ?_,
    fun _ _ _ pr n hn => ?_, fun _ c => ?_⟩
  · show 1 + 2 = toyData₂.b1 i + 0
    simp [toy2_b1]
  · show i + 1 ≤ 2 + 1
    have hi' : i ≤ 2 := ‹i ≤ toyData₂.drillCount›
    omega
  · unfold KnotData.fixSet at h
    rw [MulAction.smul_fixedBy, inv_inv] at h
    exact (toy_fix_ne n hn h).elim
  · have h := s4d_toy2_model n hn
    have hf : 0 ≤ toyData₂.dispFwd pr n ∧ toyData₂.dispFwd pr n ≤ Real.log 3 :=
      ⟨dist_nonneg, toyDist_le_log3 _ _⟩
    have hb : 0 ≤ toyData₂.dispBwd pr n ∧ toyData₂.dispBwd pr n ≤ Real.log 3 :=
      ⟨dist_nonneg, toyDist_le_log3 _ _⟩
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      (toy2_cosh_le n hn hf.1 hf.2).trans h.2.2.2.2.2.1.le,
      (toy2_cosh_le n hn hb.1 hb.2).trans h.2.2.2.2.2.2.le⟩
  · rw [s4d_toy2_waist]
    rfl

theorem toy_margulis_sub (H : Subgroup ToyΓ) {μ : ℝ} (hμ : μ ≤ Real.log 3) :
    MargulisAtOf (fun g h : H => Commute (g : ToyΓ) h) (fun (g : H) (x : ToyΓ) => dist ((g : ToyΓ) • x) x) μ :=
  fun _ _ _ hc => toy_log3_le_max hc _ hμ

/-- `toyData` 每个网点落 6 个四面体角。 -/
private theorem n3g_toy1_linkTris (v : toyData.NetPt) : toyData.linkTris v = 6 := by
  unfold KnotData.linkTris
  let : DecidableEq (toyData.NetPt ⊕ toyData.Cusp) := inferInstanceAs (DecidableEq (Fin 6 ⊕ Unit))
  rw [Finset.filter_congr_decidable]
  revert v
  decide

/-- `toyData` 的尖点落 12 个四面体角。 -/
private theorem n3g_toy1_cuspLinkTris (c : toyData.Cusp) : toyData.cuspLinkTris c = 12 := by
  unfold KnotData.cuspLinkTris
  let : DecidableEq (toyData.NetPt ⊕ toyData.Cusp) := inferInstanceAs (DecidableEq (Fin 6 ⊕ Unit))
  rw [Finset.filter_congr_decidable]
  revert c
  decide

/-- `toyData₂` 的顶层网点各落 6 个四面体角，非顶层网点落 4 个。 -/
private theorem n3g_toy2_linkTris (v : toyData₂.NetPt) :
    toyData₂.linkTris v + 4 = 2 * toyData₂.linkVerts v := by
  unfold KnotData.linkTris
  let : DecidableEq (toyData₂.NetPt ⊕ toyData₂.Cusp) := inferInstanceAs (DecidableEq (Fin 19 ⊕ Fin 3))
  rw [Finset.filter_congr_decidable]
  revert v
  decide

/-- `toyData₂` 的每个尖点落 12 个四面体角。 -/
private theorem n3g_toy2_cuspLinkTris (c : toyData₂.Cusp) : toyData₂.cuspLinkTris c = 12 := by
  unfold KnotData.cuspLinkTris
  let : DecidableEq (toyData₂.NetPt ⊕ toyData₂.Cusp) := inferInstanceAs (DecidableEq (Fin 19 ⊕ Fin 3))
  rw [Finset.filter_congr_decidable]
  revert c
  decide

/-! ### 两个玩具模型共用的第 2 节数据 -/

/-- 给 $B$ 的分支都赋色 $1$ 时，玩具模型的多色 Jones 值是 $[N]$。 -/
theorem s4d_toyJ_cons (nB a r N : ℕ) : toyJ nB a r (Fin.cons N fun _ => 1) = qBracket (qOf a r) N := by
  simp [toyJ]

/-- 空剖分（没有四面体、边、面）的状态和为 $1$。 -/
theorem s4d_stateSum_empty {K : Type*} [Field K] (br : ℕ → K) (r : ℕ) :
    stateSumOf (Fin.elim0 : Fin 0 → Fin 6 → Empty) (Empty.elim : Empty → Fin 3 → Empty) br r = 1 := by
  have hset : admissibleColorings (Fin.elim0 : Fin 0 → Fin 6 → Empty) r = {fun e => e.elim} := by
    ext c
    simp only [mem_admissibleColorings, Finset.mem_singleton]
    constructor
    · intro _
      funext e
      exact e.elim
    · intro _
      exact ⟨fun e => e.elim, fun t => t.elim0⟩
  unfold stateSumOf
  rw [hset, Finset.sum_singleton]
  simp

/-- 玩具模型的多色 Jones 平方和只剩 $B$ 全赋色 $1$ 的一片：$\sum_{\mathbf i}|J_{\mathbf i}|^2=\sum_{N=1}^m|[N]|^2$。 -/
theorem s4d_toyJ_sum (nB a r m : ℕ) (hm : 1 ≤ m) :
    ∑ i ∈ colorBox nB m, ‖toyJ nB a r i‖ ^ 2 = ∑ N ∈ Finset.Icc 1 m, ‖qBracket (qOf a r) N‖ ^ 2 := by
  classical
  set g : Fin (nB + 1) → ℕ → ℝ :=
    Fin.cons (fun x => ‖qBracket (qOf a r) x‖ ^ 2) (fun _ x => if x = 1 then 1 else 0) with hg
  have hJ : ∀ i : Fin (nB + 1) → ℕ, ‖toyJ nB a r i‖ ^ 2 = ∏ k, g k (i k) := by
    intro i
    rw [Fin.prod_univ_succ]
    simp only [hg, Fin.cons_zero, Fin.cons_succ, toyJ, norm_mul, norm_prod, mul_pow, ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> simp
  simp only [hJ]
  unfold colorBox
  rw [← Finset.prod_univ_sum, Fin.prod_univ_succ]
  simp only [hg, Fin.cons_zero, Fin.cons_succ]
  rw [Finset.prod_eq_one, mul_one]
  intro j _
  rw [Finset.sum_ite_eq']
  simp [hm]

/-- $r$ 为奇数、$q$ 是本原 $r$ 次单位根时 $\sum_{N=1}^{(r-1)/2}|q^N-q^{-N}|^2=r$。 -/
theorem s4d_sum_norm_sq (q : ℂ) (r : ℕ) (hodd : Odd r) (hr3 : 3 ≤ r) (hq : IsPrimitiveRoot q r) :
    ∑ N ∈ Finset.Icc 1 ((r - 1) / 2), ‖q ^ N - q⁻¹ ^ N‖ ^ 2 = r := by
  obtain ⟨m, rfl⟩ := hodd
  have hm : (2 * m + 1 - 1) / 2 = m := by omega
  rw [hm]
  have hr1 : 1 < 2 * m + 1 := by omega
  have hcop : Nat.Coprime 2 (2 * m + 1) := Nat.coprime_two_left.2 ⟨m, rfl⟩
  have hw := hq.pow_of_coprime 2 hcop
  set w := q ^ 2 with hwdef
  have hq1 : ‖q‖ = 1 := hq.norm'_eq_one (by omega)
  have hq0 : q ≠ 0 := by intro h; rw [h, norm_zero] at hq1; exact zero_ne_one hq1
  have hw0 : w ≠ 0 := pow_ne_zero 2 hq0
  have hwr : w ^ (2 * m + 1) = 1 := hw.pow_eq_one
  have hgeom : ∑ N ∈ Finset.range (2 * m + 1), w ^ N = 0 := hw.geom_sum_eq_zero hr1
  -- 每一项：$|q^N-q^{-N}|^2=2-w^N-w^{-N}$
  have hterm : ∀ N : ℕ, ((‖q ^ N - q⁻¹ ^ N‖ ^ 2 : ℝ) : ℂ) = 2 - w ^ N - w⁻¹ ^ N := by
    intro N
    have hc : (starRingEnd ℂ) q = q⁻¹ := (Complex.inv_eq_conj hq1).symm
    have h1 : q ^ N * q⁻¹ ^ N = 1 := by rw [← mul_pow, mul_inv_cancel₀ hq0, one_pow]
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sub, map_pow, map_pow, map_inv₀, hc, inv_inv, hwdef]
    linear_combination 2 * h1
  -- $w^{-N}=w^{r-N}$，$N\mapsto r-N$ 把 $\{1,\ldots,m\}$ 映到 $\{m+1,\ldots,2m\}$
  have hrefl : ∑ N ∈ Finset.Icc 1 m, w⁻¹ ^ N = ∑ N ∈ Finset.Icc (m + 1) (2 * m), w ^ N := by
    apply Finset.sum_nbij' (fun N => 2 * m + 1 - N) (fun N => 2 * m + 1 - N)
    · intro N hN
      simp only [Finset.mem_coe, Finset.mem_Icc] at hN ⊢
      omega
    · intro N hN
      simp only [Finset.mem_coe, Finset.mem_Icc] at hN ⊢
      omega
    · intro N hN
      simp only [Finset.mem_coe, Finset.mem_Icc] at hN
      omega
    · intro N hN
      simp only [Finset.mem_coe, Finset.mem_Icc] at hN
      omega
    · intro N hN
      simp only [Finset.mem_Icc] at hN
      rw [pow_sub₀ w hw0 (by omega), hwr, one_mul, inv_pow]
  have hsplit : ∑ N ∈ Finset.range (2 * m + 1), w ^ N =
      1 + (∑ N ∈ Finset.Icc 1 m, w ^ N + ∑ N ∈ Finset.Icc (m + 1) (2 * m), w ^ N) := by
    rw [← Finset.sum_union]
    · rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), pow_zero]
      congr 1
      apply Finset.sum_congr _ fun _ _ => rfl
      ext N
      simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]
      omega
    · rw [Finset.disjoint_left]
      intro N h1 h2
      simp only [Finset.mem_Icc] at h1 h2
      omega
  have hC : ((∑ N ∈ Finset.Icc 1 m, ‖q ^ N - q⁻¹ ^ N‖ ^ 2 : ℝ) : ℂ) = ((2 * m + 1 : ℕ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hrefl, Finset.sum_const, Nat.card_Icc]
    have h0 := hgeom
    rw [hsplit] at h0
    push_cast
    linear_combination -h0
  exact_mod_cast hC

/-- 玩具模型的 Detcherry–Kalfagianni–Yang 公式：空剖分的状态和为 $1$；$r\ge3$ 为奇数、$q=A^2$、$A$ 为本原
$2r$ 次单位根时右边是 $\frac{|q-q^{-1}|^2}r\sum_{N=1}^{(r-1)/2}|[N]|^2=\frac1r\sum_{N=1}^{(r-1)/2}|q^N-q^{-N}|^2=1$。 -/
theorem s4d_toy_dky (nB a r : ℕ) (hodd : Odd r) (hr3 : 3 ≤ r)
    (hA : ∃ A : ℂ, IsPrimitiveRoot A (2 * r) ∧ A ^ 2 = qOf a r) :
    stateSumOf (Fin.elim0 : Fin 0 → Fin 6 → Empty) (Empty.elim : Empty → Fin 3 → Empty) (qBracket (qOf a r)) r =
      ((‖qOf a r - (qOf a r)⁻¹‖ ^ 2 / r : ℝ) : ℂ) *
        ∑ i ∈ colorBox nB ((r - 1) / 2), ((‖toyJ nB a r i‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨A, hAprim, hA2⟩ := hA
  have hq : IsPrimitiveRoot (qOf a r) r := by
    rw [← hA2]
    exact hAprim.pow (by omega) (by ring)
  set q := qOf a r with hqdef
  have hm : 1 ≤ (r - 1) / 2 := by omega
  have hqq : q - q⁻¹ ≠ 0 := by
    intro h0
    have hq0 : q ≠ 0 := hq.ne_zero (by omega)
    have h2 : q ^ 2 = 1 := by
      have : q = q⁻¹ := sub_eq_zero.mp h0
      calc q ^ 2 = q * q⁻¹ := by rw [sq]; nth_rewrite 2 [this]; rfl
        _ = 1 := mul_inv_cancel₀ hq0
    have := (hq.pow_eq_one_iff_dvd 2).mp h2
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hbr : ∀ N : ℕ, ‖q - q⁻¹‖ ^ 2 * ‖qBracket q N‖ ^ 2 = ‖q ^ N - q⁻¹ ^ N‖ ^ 2 := by
    intro N
    rw [← mul_pow, ← norm_mul]
    unfold qBracket
    rw [mul_div_cancel₀ _ hqq]
  have hreal : ‖q - q⁻¹‖ ^ 2 / r * ∑ i ∈ colorBox nB ((r - 1) / 2), ‖toyJ nB a r i‖ ^ 2 = 1 := by
    rw [s4d_toyJ_sum nB a r _ hm, div_mul_eq_mul_div, Finset.mul_sum]
    simp only [← hqdef, hbr]
    rw [s4d_sum_norm_sq q r hodd hr3 hq, div_self (by exact_mod_cast (show r ≠ 0 by omega))]
  rw [s4d_stateSum_empty, ← Complex.ofReal_sum, ← Complex.ofReal_mul, hreal, Complex.ofReal_one]

/-! ### 玩具模型 `toyData` 的前提结构 -/

/-- 玩具模型的 Turaev–Viro 分解（`Sec2Literature.tv_thm29` 的玩具实例）：`TVr` 与 `TV3` 取 $2^{n_B}$ 倍的 DKY 右端，于是 `tv_thm29`
由 `s4d_toy_dky` 推出。 -/
private theorem s4d_toy_tv29 (nB a r : ℕ) (hodd : Odd r) (hr3 : 3 ≤ r)
    (hA : ∃ A : ℂ, IsPrimitiveRoot A (2 * r) ∧ A ^ 2 = qOf a r) :
    (2 : ℂ) ^ nB * ((‖qOf a r - (qOf a r)⁻¹‖ ^ 2 / r : ℝ) : ℂ) * ∑ i ∈ colorBox nB ((r - 1) / 2), ((‖toyJ nB a r i‖ ^ 2 : ℝ) : ℂ) =
      (2 : ℂ) ^ nB * stateSumOf (Fin.elim0 : Fin 0 → Fin 6 → Empty) (Empty.elim : Empty → Fin 3 → Empty)
        (qBracket (qOf a r)) r := by
  rw [s4d_toy_dky nB a r hodd hr3 hA, mul_assoc]

/-- 玩具里没有真顶点（`trueVerts = 0`），含选边的四面体数不超过四面体总数。 -/
private theorem toy_collapse_kills (D : KnotData) (h0 : D.trueVerts = 0) : D.trueVerts + D.killedTets.card ≤ D.mixedTetra := by
  rw [h0, zero_add]
  exact Finset.card_le_univ _

open Classical in
/-- 玩具的顶层网点数等于超晶格对尖点平移格的指数：由 `KnotData.top_index` 与玩具的 $3n$ 个顶层点。 -/
private theorem toy_top_count_index (D : KnotData) (c : D.Cusp) (hW : 0 < D.waist) (hH : 0 < D.latH c)
    (h : D.topCount c = 3 * (⌊D.latH c / latA⌋).toNat ∧
      (Finset.univ.filter fun v : D.NetPt => D.topCusp v = some c).card = D.topCount c)
    (hc : 0 < D.topCount c) :
    D.topCount c = (D.cuspLat c).relIndex (D.superLat c) ∧
      (Finset.univ.filter fun v : D.NetPt => D.topCusp v = some c).card = D.topCount c := by
  refine ⟨?_, h.2⟩
  rw [D.top_index c hW hH (by omega)]
  exact h.1

/-- 前提结构相容（有条件）：关于单位球面面积测度的事实 `SphereCapArea`、`LensFacts` 成立时，玩具模型同时满足
文献定理、标准事实、作者断言、构造与作者论证的全部字段。条件与纽结数据无关，为真的依据见文件头。 -/
theorem premises_consistent (hC : SphereCapArea) (hS : LensFacts) :
    LiteraturePremises toyData ∧ AuthorArgumentsUnverified toyData ∧ Sec2Standard toyData ∧
      AuthorAssertions toyData ∧ ConstructionFacts toyData ∧ TheoremPremises toyData := by
  refine ⟨{ sec2 := { tv_thm11 := fun _ _ _ _ _ => rfl,
                      tv_thm29 := fun a r hodd hr3 hA => s4d_toy_tv29 0 a r hodd hr3 hA,
                      tv3_pow := rfl,
                      garoufalidis_le := s4d_gar },
            sec3 := { racah := fun r hr3 _ col _ => (abs_sum_qMin_eq_sixjAbs 1 (by omega) col).symm },
            geom := { std := n3g_toy_std hC hS toyData rfl rfl rfl rfl rfl rfl rfl
                        (fun _ _ h => h) (fun _ _ h => h)
                        rfl (fun _ _ => rfl) (fun i hi => absurd hi (Nat.not_lt_zero i))
                        (fun i hi => absurd hi (Nat.not_lt_zero i)) (fun _ _ _ _ _ => trivial)
                        s4d_toy1_reduced (fun _ => trivial) toy1_newStd,
                      margulis_log_three := fun _ _ _ H _ => toy_margulis_sub H le_rfl,
                      margulis_0292 := fun _ _ _ _ => toy_margulis_sub ⊤ (by linarith [s4d_one_le_log3]),
                      tube_area := fun i hi => absurd hi (Nat.not_lt_zero i),
                      adams := fun i hi h => s4d_toy1_adams i hi h,
                      deBlois := fun _ h => absurd (h (0 : Fin 6) (1 : Fin 6) (fun h' => absurd (congrArg Fin.val h') (by norm_num)) (1 : ToyΓ)) (not_le.mpr (by show dist (1 : ToyΓ) ((1 : ToyΓ) • (1 : ToyΓ)) < sepS; simp only [one_smul, dist_self]; exact s4d_sepS_pos)),
                      boyer_rolfsen_wiest := fun _ _ => trivial,
                      martelli_alm := rfl,
                      matveev_ideal := fun _ => rfl,
                      gmm_drill := fun i hi => absurd hi (Nat.not_lt_zero i),
                      jorgensen_ineq := fun _ _ h => h.elim } },
          { geom := { drill_volume_increment := fun i hi => absurd hi (Nat.not_lt_zero i),
                      lens_isosceles := fun _ _ _ => ⟨rfl, rfl⟩,
                      collapse_is_spine := trivial } },
          { trivial_color_deletes_B := fun a _ => ⟨0, fun r _ _ N _ _ => s4d_toyJ_cons 0 a r N⟩,
                      unreduced_value := fun a _ => ⟨0, fun r _ _ N _ _ => s4d_unred_toy1 a r N⟩,
                      link_b2 := rfl },
          { racah_pow_two := fun a _ => ⟨1, fun r hr _ col _ => (abs_sum_qMin_eq_sixjAbs a (by omega) col).symm⟩,
            cap_overlap_antitone := n3g_toy_cap_antitone hS toyData rfl,
            horoball_overlap := fun _ h => (h trivial).elim,
            delaunay_center_not_deep := sorry,
            dihedral_lt_pi := fun _ _ _ _ => Real.pi_pos,
            collapse_kills := toy_collapse_kills _ rfl,
            jorgensen_pair := fun _ h => (h trivial).elim },
          { link_components := rfl,
            drilled_length := fun i hi => absurd hi (Nat.not_lt_zero i),
            final_systole := fun _ _ _ => (by show lenL ≤ 1; linarith [s4d_lenL_le]),
            card_cusp := (by simp [toyData]),
            net_separated := sorry,
            nbr_in_cell := sorry,
            link_is_sphere := fun v => by
              show toyData.linkTris v + 4 = 2 * 5
              rw [n3g_toy1_linkTris],
            cusp_link_is_torus := fun c => by
              show toyData.cuspLinkTris c = 2 * 6
              rw [n3g_toy1_cuspLinkTris],
            link_vertices := fun _ => rfl,
            cusp_link_vertices := fun c => (s4d_toy1_top c).2.symm,
            one_ideal_corner := by decide,
            triangulation_minimal := rfl,
            spine_complexity := fun _ => le_rfl,
            pair_conj := fun i hi => absurd hi (Nat.not_lt_zero i),
            top_count := fun c => toy_top_count_index toyData c
              (by rw [s4d_toy1_waist]; exact mul_pos (by norm_num) s4d_latA_pos)
              (mul_pos (by norm_num) s4d_latA_pos) (s4d_toy1_top c) (by show 0 < 6; norm_num),
            nbr_pos := sorry,
            chart_isometry := sorry,
            nbr_mem := sorry,
            nbr_inj := sorry,
            nbr_pos_coord := sorry,
            horo_pos := fun _ _ => one_pos,
            chart_height := sorry,
            region_mem := sorry,
            region_decomp := sorry,
            compact_maximal := sorry,
            top_on_sphere := sorry,
            top_lattice_lift := sorry,
            nontop_height := sorry,
            para_conj := sorry,
            core_in_ball := sorry,
            deep_proj := sorry,
            core_measure := sorry,
            deep_measure := sorry,
            vol_measure := sorry,
            core_ae_disjoint := sorry,
            core_meas := sorry,
            deep_meas := sorry,
            deep_ae_disjoint := sorry,
            noncompact_cell := sorry,
            forest_fin_card := sorry,
            forest_fin_finite_tets := sorry,
            ideal_tet_selected := sorry,
            forest_lift_acyclic := sorry },
          { knot_hyperbolic := trivial } ⟩

/-- 主定理的见证（有条件）：`SphereCapArea`、`LensFacts` 成立时，存在同时满足全部前提结构的数据。 -/
theorem exists_premises (hC : SphereCapArea) (hS : LensFacts) :
    ∃ D : KnotData, LiteraturePremises D ∧ AuthorArgumentsUnverified D ∧ Sec2Standard D ∧
      AuthorAssertions D ∧ ConstructionFacts D ∧ TheoremPremises D := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := premises_consistent hC hS
  exact ⟨toyData, h1, h2, h3, h4, h5, h6⟩

/-! ### 非退化见证 `toyData₂` 的前提结构 -/

/-- 前提结构相容的非退化见证（有条件）：`SphereCapArea`、`LensFacts` 成立时，`toyData₂` 同时满足全部字段。 -/
theorem premises_consistent₂ (hC : SphereCapArea) (hS : LensFacts) :
    LiteraturePremises toyData₂ ∧ AuthorArgumentsUnverified toyData₂ ∧ Sec2Standard toyData₂ ∧
      AuthorAssertions toyData₂ ∧ ConstructionFacts toyData₂ ∧ TheoremPremises toyData₂ := by
  refine ⟨{ sec2 := { tv_thm11 := fun _ _ _ _ _ => rfl,
                      tv_thm29 := fun a r hodd hr3 hA => s4d_toy_tv29 2 a r hodd hr3 hA,
                      tv3_pow := rfl,
                      garoufalidis_le := s4d_gar },
            sec3 := { racah := fun r hr3 _ col _ => (abs_sum_qMin_eq_sixjAbs 1 (by omega) col).symm },
            geom := { std := n3g_toy_std hC hS toyData₂ rfl rfl rfl rfl rfl rfl rfl
                        (fun _ _ h => h) (fun _ _ h => h)
                        rfl (fun _ _ => rfl) (fun _ _ _ => trivial)
                        (fun _ _ ρ h => (h ()).le) (fun _ _ hw _ hle => hle.trans hw)
                        s4d_toy2_reduced (fun _ => trivial) toy2_newStd,
                      margulis_log_three := fun _ _ _ H _ => toy_margulis_sub H le_rfl,
                      margulis_0292 := fun _ _ _ _ => toy_margulis_sub ⊤ (by linarith [s4d_one_le_log3]),
                      tube_area := fun _ _ _ => s4d_toy2_tube,
                      adams := fun i hi h => s4d_toy2_adams i hi h,
                      deBlois := fun _ h => absurd (h (0 : Fin 19) (1 : Fin 19) (fun h' => absurd (congrArg Fin.val h') (by norm_num)) (1 : ToyΓ)) (not_le.mpr (by show dist (1 : ToyΓ) ((1 : ToyΓ) • (1 : ToyΓ)) < sepS; simp only [one_smul, dist_self]; exact s4d_sepS_pos)),
                      boyer_rolfsen_wiest := fun _ _ => trivial,
                      martelli_alm := rfl,
                      matveev_ideal := fun _ => rfl,
                      gmm_drill := fun _ _ _ _ => trivial,
                      jorgensen_ineq := fun _ _ h => h.elim } },
          { geom := { drill_volume_increment := fun i hi _ z₀ h0 h1 hB => s4d_toy2_drill i hi z₀ h0 h1 hB,
                      lens_isosceles := fun _ _ _ => ⟨rfl, rfl⟩,
                      collapse_is_spine := trivial } },
          { trivial_color_deletes_B := fun a _ => ⟨0, fun r _ _ N _ _ => s4d_toyJ_cons 2 a r N⟩,
                      unreduced_value := fun a _ => ⟨0, fun r _ _ N _ _ => s4d_unred_toy2 a r N⟩,
                      link_b2 := rfl },
          { racah_pow_two := fun a _ => ⟨1, fun r hr _ col _ => (abs_sum_qMin_eq_sixjAbs a (by omega) col).symm⟩,
            cap_overlap_antitone := n3g_toy_cap_antitone hS toyData₂ rfl,
            horoball_overlap := fun _ h => (h le_rfl).elim,
            delaunay_center_not_deep := sorry,
            dihedral_lt_pi := fun _ _ _ _ => Real.pi_pos,
            collapse_kills := toy_collapse_kills _ rfl,
            jorgensen_pair := fun _ h => (h (by
              show (1 : ℝ) ≤ 2 / Real.sqrt 3
              rw [le_div_iff₀ (by linarith [s4d_sqrt3_bounds.1])]
              linarith [s4d_sqrt3_bounds.2])).elim },
          { link_components := rfl,
            drilled_length := fun _ _ => s4d_toy_drilled,
            final_systole := fun _ _ _ => (by show lenL ≤ 1; linarith [s4d_lenL_le]),
            card_cusp := (by simp [toyData₂]),
            net_separated := sorry,
            nbr_in_cell := sorry,
            link_is_sphere := n3g_toy2_linkTris,
            cusp_link_is_torus := fun c => by
              show toyData₂.cuspLinkTris c = 2 * 6
              rw [n3g_toy2_cuspLinkTris],
            link_vertices := by decide,
            cusp_link_vertices := fun c => (s4d_toy2_card c).symm,
            one_ideal_corner := by decide,
            triangulation_minimal := rfl,
            spine_complexity := fun _ => le_rfl,
            pair_conj := fun _ _ _ => ⟨toyG, rfl⟩,
            top_count := fun c => toy_top_count_index toyData₂ c
              (by rw [s4d_toy2_waist]; exact div_pos (mul_pos (by norm_num) s4d_latA_pos) (by norm_num))
              (mul_pos (by norm_num) s4d_latA_pos) (s4d_toy2_topCount c) (by show 0 < 6; norm_num),
            nbr_pos := sorry,
            chart_isometry := sorry,
            nbr_mem := sorry,
            nbr_inj := sorry,
            nbr_pos_coord := sorry,
            horo_pos := fun _ _ => one_pos,
            chart_height := sorry,
            region_mem := sorry,
            region_decomp := sorry,
            compact_maximal := sorry,
            top_on_sphere := sorry,
            top_lattice_lift := sorry,
            nontop_height := sorry,
            para_conj := sorry,
            core_in_ball := sorry,
            deep_proj := sorry,
            core_measure := sorry,
            deep_measure := sorry,
            vol_measure := sorry,
            core_ae_disjoint := sorry,
            core_meas := sorry,
            deep_meas := sorry,
            deep_ae_disjoint := sorry,
            noncompact_cell := sorry,
            forest_fin_card := sorry,
            forest_fin_finite_tets := sorry,
            ideal_tet_selected := sorry,
            forest_lift_acyclic := sorry },
          { knot_hyperbolic := trivial } ⟩

/-! ### 第二批新定义的锚点（在玩具上算值） -/

/-- 锚点：`toyData` 的 $H_1(M_0;\mathbb Q)\cong\mathbb Q^3$，$b_1=3$。 -/
theorem b1_anchor : toyData.b1 0 = 3 :=
  (Module.finrank_fintype_fun_eq_card (R := ℚ)).trans (by simp)

/-- 锚点：`toyData₂` 的 $b_1(M_2)=3$（$H_1\cong\mathbb Q^3$）。 -/
theorem b1_anchor₂ : toyData₂.b1 2 = 3 :=
  (Module.finrank_fintype_fun_eq_card (R := ℚ)).trans (by simp)

/-- 锚点：`toyData₂` 的 $X^1$ 是提升轴螺旋元 $X$。 -/
theorem pairX_anchor : toyData₂.pairX (i := 0) () 1 = toyX :=
  pow_one toyX

/-- 锚点：`toyData₂` 的 $Y^1=\gamma X\gamma^{-1}$。 -/
theorem pairY_anchor : toyData₂.pairY (i := 0) () 1 = toyG * toyX * toyG⁻¹ :=
  pow_one _

/-- 锚点：$A=XY^{-1}$，$n=1$。 -/
theorem kerA_anchor : toyData₂.kerA (i := 0) () 1 = toyX * (toyG * toyX * toyG⁻¹)⁻¹ := by
  rw [show toyData₂.kerA (i := 0) () 1 = toyData₂.pairX () 1 * (toyData₂.pairY () 1)⁻¹ from rfl,
    pairX_anchor, pairY_anchor]
  rfl

theorem conj_inv_mul_aux {G : Type*} [Group G] (y x : G) : y⁻¹ * (x * y⁻¹) * y = y⁻¹ * x := by
  group

/-- 锚点：$Y^{-1}AY=Y^{-1}X$（群的计算）。 -/
theorem kerB_anchor : toyData₂.kerB (i := 0) () 1 = (toyG * toyX * toyG⁻¹)⁻¹ * toyX := by
  rw [show toyData₂.kerB (i := 0) () 1 =
      (toyData₂.pairY () 1)⁻¹ * toyData₂.kerA () 1 * toyData₂.pairY () 1 from rfl,
    kerA_anchor, pairY_anchor]
  exact conj_inv_mul_aux (toyG * toyX * toyG⁻¹) toyX

/-- 锚点：X 的 Z^3 分量为零，所以 X 属于有理同调映射的核。 -/
theorem kerH_anchor : toyX ∈ toyData₂.kerH 0 := by
  show toyHur toyX = 1
  exact Multiplicative.toAdd.injective (by ext k; simp [toyHur, toyX, toyPiCast])

/-- 锚点：元素 (1, e_0) 的 Z^3 分量非零，不在核里，区分核与整群。 -/
theorem kerH_anchor_not :
    (((1 : Matrix.SpecialLinearGroup (Fin 2) ℤ), Multiplicative.ofAdd (Pi.single 0 1)) : ToyΓ) ∉
      toyData₂.kerH 0 := by
  intro h
  have h' : toyHur ((1 : Matrix.SpecialLinearGroup (Fin 2) ℤ), Multiplicative.ofAdd (Pi.single 0 1)) = 1 := h
  have h0 := congrFun (congrArg Multiplicative.toAdd h') 0
  simp [toyHur, toyPiCast, Pi.single_apply] at h0

/-- 锚点：离散度量下 d(X·1, Y·1) 取 log 3，因为 X ≠ Y。它只检查 X ≠ Y，分不出求逆之误，求逆之误见 disc_dispBwd_anchor。 -/
theorem dispFwd_anchor : toyData₂.dispFwd (i := 0) () 1 = Real.log 3 := by
  unfold KnotData.dispFwd KnotData.pairX KnotData.pairY
  rw [pow_one, pow_one]
  show dist (toyX * 1) ((toyG * toyX * toyG⁻¹) * 1) = Real.log 3
  rw [mul_one, mul_one]
  exact toyDist_ne toyX_ne_toyY

/-- 锚点：离散度量下 d(X⁻¹·1, Y⁻¹·1) 取 log 3，因为 X ≠ Y。它同样分不出求逆之误，求逆之误见 disc_dispBwd_anchor。 -/
theorem dispBwd_anchor : toyData₂.dispBwd (i := 0) () 1 = Real.log 3 := by
  unfold KnotData.dispBwd KnotData.pairX KnotData.pairY
  rw [pow_one, pow_one]
  show dist (toyX⁻¹ * 1) ((toyG * toyX * toyG⁻¹)⁻¹ * 1) = Real.log 3
  rw [mul_one, mul_one]
  exact toyDist_ne (inv_injective.ne toyX_ne_toyY)

/-- 锚点：X 在共轭作用下的不动点集含 X 自身。 -/
theorem fixSet_anchor : (toyX : toyData₂.Γ 0) ∈ toyData₂.fixSet (i := 0) toyX := by
  show toyX * toyX * toyX⁻¹ = toyX
  simp

/-- 锚点：Y 不在 X 的不动点集里，因为 X 与 Y 不交换。 -/
theorem fixSet_anchor_not : (toyG * toyX * toyG⁻¹ : toyData₂.Γ 0) ∉ toyData₂.fixSet (i := 0) toyX := by
  intro h
  have h' : toyX * (toyG * toyX * toyG⁻¹) * toyX⁻¹ = toyG * toyX * toyG⁻¹ := h
  have hc : Commute toyX (toyG * toyX * toyG⁻¹) := mul_inv_eq_iff_eq_mul.1 h'
  have hn := toyX_pow_not_commute 1 le_rfl
  rw [pow_one, pow_one] at hn
  exact hn hc

/-- 锚点：`toyData₂` 的 Γ 中 Margulis 数至少为 log 3。 -/
theorem margulisSub_anchor : MargulisSub toyData₂ (⊤ : Subgroup (toyData₂.Γ 0)) (Real.log 3) :=
  toy_margulis_sub ⊤ le_rfl

/-- 锚点：位移都小于 2 log 3 的两个元素未必交换（X 与 Y）。 -/
theorem shortCommuteP_anchor : ¬ ShortCommuteP toyData₂ (2 * Real.log 3) := by
  intro h
  have hn := toyX_pow_not_commute 1 le_rfl
  rw [pow_one, pow_one] at hn
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  unfold ShortCommuteP ShortCommuteOf at h
  have h1 : dist (toyX * 1) (1 : ToyΓ) < 2 * Real.log 3 :=
    lt_of_le_of_lt (toyDist_le_log3 _ _) (by linarith)
  have h2 : dist ((toyG * toyX * toyG⁻¹) * 1) (1 : ToyΓ) < 2 * Real.log 3 :=
    lt_of_le_of_lt (toyDist_le_log3 _ _) (by linarith)
  exact hn (h toyX (toyG * toyX * toyG⁻¹) (1 : ToyΓ) h1 h2)

/-- 锚点：位移都严格小于 log 3 的两个元素交换（严格不等号与 ≤ 的区别）。 -/
theorem shortCommuteP_anchor_log3 : ShortCommuteP toyData₂ (Real.log 3) := by
  unfold ShortCommuteP ShortCommuteOf
  intro g h x hg hh
  exact toy_commute_of_dist_lt hg hh

/-- 非离散小例子：ℝ 上的等距群，X 取负，Y 取平移 2，中点取 1。离散度量分不出求逆之误。这里能分出漏取 $Y$ 的逆（及两边都漏取逆），分不出只漏取 $X$ 的逆（$X$ 是对合，$X^{-1}=X$）。 -/
noncomputable instance discAct : MulAction (ℝ ≃ᵢ ℝ) ℝ where
  smul g x := g x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

noncomputable instance discIsom : IsIsometricSMul (ℝ ≃ᵢ ℝ) ℝ := ⟨fun g => g.isometry⟩

noncomputable def discData : KnotData :=
  { toyData₂ with
    HPt := ℝ
    hptMetric := inferInstance
    Γ := fun _ => ℝ ≃ᵢ ℝ
    Γgroup := fun _ => inferInstance
    Γact := fun _ => discAct
    Γiso := fun _ => discIsom
    Bdry := ℝ
    Γbdry := fun _ => discAct
    H1 := fun _ => Unit
    h1Add := fun _ => inferInstance
    h1Mod := fun _ => inferInstance
    hur := fun _ => 1
    InfVol := fun _ _ => True
    pairG₁ := fun _ => IsometryEquiv.neg ℝ
    pairG₂ := fun _ => IsometryEquiv.addRight (2 : ℝ)
    midPt := fun _ => (1 : ℝ)
    netBase := fun _ => 0
    nbrPt := fun _ => 0
    cuspChart := fun _ _ => ((0, 0), 1)
    cuspRegion := fun _ => ∅
    horoHeight := fun _ _ => 1
    ballCoord := fun _ _ => 0
    compactLift := ∅
    transLen := fun _ => 1
    IsParabolic := fun _ => False
    OnAxis := fun _ _ => False
    cellCenter := fun _ => 0
    cellVert := fun _ => ∅
    proj := fun _ => () }

/-- 锚点（非离散）：d(X·1, Y·1) = |−1 − 3| = 4。 -/
theorem disc_dispFwd_anchor : discData.dispFwd (i := 0) () 1 = 4 := by
  unfold KnotData.dispFwd KnotData.pairX KnotData.pairY
  rw [pow_one, pow_one]
  change dist ((IsometryEquiv.neg ℝ) (1 : ℝ)) ((IsometryEquiv.addRight (2 : ℝ)) (1 : ℝ)) = 4
  simp [Real.dist_eq]
  norm_num

/-- 锚点（非离散）：d(X⁻¹·1, Y⁻¹·1) = 0。只漏取 $Y$ 的逆，或两边都漏取逆时，值为 4，能分出；只漏取 $X$ 的逆时值仍为 0（$X$ 是对合），分不出。 -/
theorem disc_dispBwd_anchor : discData.dispBwd (i := 0) () 1 = 0 := by
  have hX : (IsometryEquiv.neg ℝ)⁻¹ = IsometryEquiv.neg ℝ := by
    apply inv_eq_of_mul_eq_one_right
    ext x
    simp
  have hY : (IsometryEquiv.addRight (2 : ℝ))⁻¹ = IsometryEquiv.addRight (-2 : ℝ) := by
    apply inv_eq_of_mul_eq_one_right
    ext x
    simp
  unfold KnotData.dispBwd KnotData.pairX KnotData.pairY
  rw [pow_one, pow_one]
  show dist ((IsometryEquiv.neg ℝ)⁻¹ • (1 : ℝ)) ((IsometryEquiv.addRight (2 : ℝ))⁻¹ • (1 : ℝ)) = 0
  rw [hX, hY]
  change dist ((IsometryEquiv.neg ℝ) (1 : ℝ)) ((IsometryEquiv.addRight (-2 : ℝ)) (1 : ℝ)) = 0
  simp [Real.dist_eq]
  norm_num

/-! ### 第三批新定义的锚点（在玩具上算值） -/

theorem nbrDist_anchor : toyData.nbrDist (v := (0 : Fin 6)) (0 : Fin 4) (1 : Fin 4) = Real.log 3 :=
  s4d_toy_dist_ne 0 1 (by decide)

theorem not_netSeparated_anchor : ¬ toyData.NetSeparated := fun h =>
  absurd (h (0 : Fin 6) (1 : Fin 6) (fun h' => absurd (congrArg Fin.val h') (by norm_num)) (1 : ToyΓ))
    (not_le.mpr (by show dist (1 : ToyΓ) ((1 : ToyΓ) • (1 : ToyΓ)) < sepS; simp only [one_smul, dist_self]; exact s4d_sepS_pos))

theorem not_delaunaySmall_anchor : ¬ toyData.DelaunaySmall := fun h =>
  absurd ((h ()).1 trivial) (not_le.mpr s4d_sepS_lt_one)

end LinearVolumeBound
