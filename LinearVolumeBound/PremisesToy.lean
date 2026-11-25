module

public import LinearVolumeBound.MainShort

/-!
# 两个前提结构的相容性：玩具模型

两个前提结构的字段若互相矛盾，主定理就空成立。本文件给一组具体数据 `toyData`，断言它同时满足两个结构
（`premises_consistent`），作为主定理的见证。

玩具模型不是任何真实纽结，只用来说明字段之间没有矛盾：

- $P_N\equiv1$，$T=0$，没有辅助链环（$n_B=0$），$U_r$ 按 Detcherry–Kalfagianni–Yang 公式由 $J_{K,N}=[N]$ 定义；
  $6j$-符号的模取 `sixjAbs`。
- 不钻孔（$j=0$），$V_K=10$，一个尖点；引理 8.1 与第一步的字段都只对 $i<j$ 断言，空成立。
  Klein 群元素的类型取空类型，Margulis 数的两个字段空成立。
- 一个尖点、6 个顶层网点（$H=\frac{27}{10}a$，$n=\lfloor H/a\rfloor=2$），每点 4 个邻点，
  在 Poincaré 球里位于 $\pm\tanh s\,e_1$、$\pm\tanh s\,e_2$；两两距离都大于 $s$，没有例外边。
  混合剖分 $M=12=2b$，真顶点 $0$。所有定性命题字段取 `True`。
-/

@[expose] public section

namespace LinearVolumeBound

open Real

/-- 玩具模型的邻点坐标：$\pm\tanh s\,e_1$、$\pm\tanh s\,e_2$。 -/
noncomputable def toyPos : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![EuclideanSpace.single 0 (Real.tanh sepS), EuclideanSpace.single 0 (-Real.tanh sepS),
    EuclideanSpace.single 1 (Real.tanh sepS), EuclideanSpace.single 1 (-Real.tanh sepS)]

/-- 玩具模型的 $U_r$：按 Detcherry–Kalfagianni–Yang 公式，由 $J_{K,N}(q^2)=[N]$ 求和。 -/
noncomputable def toyU (nB a r : ℕ) : ℂ :=
  ((‖qOf a r - (qOf a r)⁻¹‖ ^ 2 / r : ℝ) : ℂ) *
    ∑ i ∈ colorBox nB ((r - 1) / 2), ((‖qBracket (qOf a r) (i 0)‖ ^ 2 : ℝ) : ℂ)

/-- 玩具模型的邻点距离：由 Poincaré 距离公式定义。 -/
noncomputable def toyDist (h₁ h₂ : Fin 4) : ℝ :=
  2 * Real.arsinh (‖toyPos h₁ - toyPos h₂‖ /
    Real.sqrt ((1 - ‖toyPos h₁‖ ^ 2) * (1 - ‖toyPos h₂‖ ^ 2)))

/-- 玩具模型。 -/
noncomputable def toyData : KnotData where
  coeffP := fun _ => Finsupp.single 0 1
  sixj := sixjAbs
  nB := 0
  T := 0
  U := toyU 0
  Jmulti := fun a r i => qBracket (qOf a r) (i 0)
  Junred := fun a r N => qBracket (qOf a r) N
  drillCount := 0
  vol := fun _ => 10
  cusps := fun i => i + 1
  len := fun _ => 1 / 10
  tube := fun _ => 1
  LiftPair := fun _ => Empty
  pairR := fun e => Empty.elim e
  pairTheta := fun e => Empty.elim e
  pairP := fun e => Empty.elim e
  dispFwd := fun e _ => Empty.elim e
  dispBwd := fun e _ => Empty.elim e
  Kl := Unit
  KlInfVol := fun _ => False
  KlB1 := fun _ => 1
  KlElt := fun _ => Empty
  KlComm := fun _ _ => True
  HPt := Unit
  KlDisp := fun g _ => Empty.elim g
  groupM := fun _ => ()
  kerGroup := fun _ _ => ()
  kerA := fun e _ => Empty.elim e
  kerB := fun e _ => Empty.elim e
  midPt := fun e => Empty.elim e
  cuspEmbeds := fun _ => True
  Cusp := Unit
  latH := fun _ => 27 / 10 * latA
  latTau := fun _ => 0
  planarCovSq := fun _ => 0
  topCount := fun _ => 6
  NetPt := Fin 6
  topCusp := fun _ => some ()
  kv := fun _ => 4
  Nbr := fun _ => Fin 4
  nbrFintype := fun _ => inferInstanceAs (Fintype (Fin 4))
  nbrPos := fun h => toyPos h
  nbrDist := fun h₁ h₂ => toyDist h₁ h₂
  chainCount := fun _ => 4
  chainSize := fun _ _ => 1
  capOverlap := fun _ => 0
  coreVol := fun _ => ∫ x in (0 : ℝ)..lenL, 4 * π * Real.sinh x ^ 2
  deepVol := fun _ => Real.sqrt 3 * (3 * latA) ^ 2 / (4 * zPlus ^ 2)
  mixedTetra := 12
  trueVerts := 0
  topSep := True
  bandCovered := True
  netCovers := True
  delaunayExists := True
  delaunaySmall := True
  irredOrient := True
  leftOrd := True
  supportBalls := True
  systoleP := True
  shortCyclic := True
  deepDisjoint := True
  hypM := fun _ => True
  netSeparated := True
  isSpine := True

/-- 锚点：玩具模型的 $V_K=10$。 -/
theorem toyData_volK : toyData.volK = 10 := by
  sorry

/-- 锚点（上方向，与 `not_LLe_neg_one` 配对）：玩具模型 $j_N\equiv1$，$L(K)\le0$。 -/
theorem toyData_LLe_zero : LLe toyData 0 := by
  sorry

/-- 两个前提结构相容：玩具模型同时满足文献定理与作者论证的全部字段。 -/
theorem premises_consistent : LiteraturePremises toyData ∧ AuthorArgumentsUnverified toyData := by
  sorry

/-- 主定理的见证：存在同时满足两个前提结构的数据。 -/
theorem exists_premises : ∃ D : KnotData, LiteraturePremises D ∧ AuthorArgumentsUnverified D := by
  sorry

/-! ### 非退化见证 `toyData₂`

`toyData` 在几个维度上退化（不钻孔、体积为常数、全是顶层点、没有例外点对、群元素类型为空）。`toyData₂` 补上这些维度：

- 钻孔 $j=2$，3 个尖点（腰长 $W=16a/5$，走 `margulis_embedding` 一支）；体积 $10,\ 10.1,\ 10.2$ 严格递增。
- 每次钻孔的测地线 $\ell=1/10$，提升轴对取 $r=2$、$\theta=\pi$、$p=\pi/2$。这时对一切 $n\ge1$ 有 $S^2\ge1/3$，
  $h_1(2)\approx0.12\le2\pi\ell$；位移取 $\cosh d=2S^2+1$ 的解（`toyDisp`）。
- 核群（下标 $n\ge1$）有三个元素：0、1 不交换，2 与一切交换且位移为 0；元素 0 在点 `false` 处位移为 0。
  这样 Margulis 字段要用到 `max`，换成 `min` 时就不成立。$\pi_1(M_i)$ 取下标 0 的群，其中元素两两交换。
- 18 个顶层网点（每尖点 6 个，$H=\frac{28}{10}a$）加 1 个非顶层网点。每点 4 个邻点，第 0、1 个邻点的距离落在 $[L,s)$，
  构成唯一的例外点对；连通分量点数为 $2,1,1$。混合剖分 $M=37$，真顶点 $0$，$T=0$。
- 辅助链环 $n_B=2$，与钻孔次数一致。 -/

/-- `toyData₂` 的提升轴对位移：$\cosh d=2S^2+1$，$S^2$ 取 $\ell=1/10$、$\theta=\pi$、$r=2$、$p=\pi/2$。 -/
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

/-- 非退化见证。 -/
noncomputable def toyData₂ : KnotData where
  coeffP := fun _ => Finsupp.single 0 1
  sixj := sixjAbs
  nB := 2
  T := 0
  U := toyU 2
  Jmulti := fun a r i => qBracket (qOf a r) (i 0)
  Junred := fun a r N => qBracket (qOf a r) N
  drillCount := 2
  vol := fun i => 10 + i / 10
  cusps := fun i => i + 1
  len := fun _ => 1 / 10
  tube := fun _ => 2
  LiftPair := fun _ => Unit
  pairR := fun _ => 2
  pairTheta := fun _ => π
  pairP := fun _ => π / 2
  dispFwd := fun _ n => toyDisp n
  dispBwd := fun _ n => toyDisp n
  Kl := ℕ
  KlInfVol := fun G => G ≠ 0
  KlB1 := fun _ => 3
  KlElt := fun _ => Fin 3
  KlComm := fun {G} g h => G = 0 ∨ g = h ∨ g = 2 ∨ h = 2
  HPt := Bool
  KlDisp := fun {G} g x => if g = 2 ∨ (g = 0 ∧ x = false) then 0 else toyDisp G
  groupM := fun _ => 0
  kerGroup := fun _ n => n
  kerA := fun _ _ => 0
  kerB := fun _ _ => 1
  midPt := fun _ => true
  cuspEmbeds := fun w => w ≤ 2 / Real.sqrt 3
  Cusp := Fin 3
  latH := fun _ => 28 / 10 * latA
  latTau := fun _ => 0
  planarCovSq := fun _ => 0
  topCount := fun _ => 6
  NetPt := Fin 19
  topCusp := fun v => if h : v.val < 18 then some ⟨v.val / 6, by omega⟩ else none
  kv := fun _ => 4
  Nbr := fun _ => Fin 4
  nbrFintype := fun _ => inferInstanceAs (Fintype (Fin 4))
  nbrPos := fun h => toyPos₂ h
  nbrDist := fun h₁ h₂ => toyDist₂ h₁ h₂
  chainCount := fun _ => 3
  chainSize := fun _ => ![2, 1, 1]
  capOverlap := fun _ => 0
  coreVol := fun _ => ∫ x in (0 : ℝ)..lenL, 4 * π * Real.sinh x ^ 2
  deepVol := fun _ => Real.sqrt 3 * (16 * latA / 5) ^ 2 / (4 * zPlus ^ 2)
  mixedTetra := 37
  trueVerts := 0
  topSep := True
  bandCovered := True
  netCovers := True
  delaunayExists := True
  delaunaySmall := True
  irredOrient := True
  leftOrd := True
  supportBalls := True
  systoleP := True
  shortCyclic := True
  deepDisjoint := True
  hypM := fun _ => True
  netSeparated := True
  isSpine := True

/-- 锚点：$V_K$ 取 $M_0$ 的体积 $10$，与 $P=M_2$ 的体积 $51/5$ 不同。 -/
theorem toyData₂_volK : toyData₂.volK = 10 ∧ toyData₂.vol toyData₂.drillCount = 51 / 5 := by
  sorry

/-- 锚点：19 个网点里 18 个在顶层。 -/
theorem toyData₂_topNum : toyData₂.topNum = 18 := by
  sorry

/-- 锚点：每个网点恰有一对例外邻点。 -/
theorem toyData₂_excEdgeCount (v : Fin 19) : toyData₂.excEdgeCount v = 1 := by
  sorry

/-- 锚点：`toyData` 的邻点 $\tanh s\,e_1$ 与 $-\tanh s\,e_1$ 夹角为 $\pi$，与 $\tanh s\,e_2$ 夹角为 $\pi/2$。 -/
theorem toyData_nbrAngle :
    toyData.nbrAngle (v := (0 : Fin 6)) (0 : Fin 4) (1 : Fin 4) = π ∧
      toyData.nbrAngle (v := (0 : Fin 6)) (0 : Fin 4) (2 : Fin 4) = π / 2 := by
  sorry

/-- 两个前提结构相容的非退化见证：`toyData₂` 同时满足全部字段。 -/
theorem premises_consistent₂ : LiteraturePremises toyData₂ ∧ AuthorArgumentsUnverified toyData₂ := by
  sorry

end LinearVolumeBound
