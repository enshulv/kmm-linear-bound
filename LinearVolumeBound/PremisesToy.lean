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
noncomputable def toyU (a r : ℕ) : ℂ :=
  ((‖qOf a r - (qOf a r)⁻¹‖ ^ 2 / r : ℝ) : ℂ) *
    ∑ i ∈ colorBox 0 ((r - 1) / 2), ((‖qBracket (qOf a r) (i 0)‖ ^ 2 : ℝ) : ℂ)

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
  U := toyU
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

end LinearVolumeBound
