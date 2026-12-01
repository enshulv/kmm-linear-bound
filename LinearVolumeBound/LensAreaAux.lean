module

public import LinearVolumeBound.PremisesToy

/-!
# 透镜面积公式的辅助论证（只为保证作者的透镜公式成立）

本文件是辅助论证，只为保证作者的透镜公式 `lensFormula`（`PremisesToy.lean`）确实成立。它不在主链上：
`LinearVolumeBound.lean` 不导入它，`PremisesToy.lean` 与见证不依赖它，见证照旧以 `LensFacts` 为条件。

## 证了什么

- `lens_antitone_fact`：与 `LensFacts.lens_antitone` 同型，无额外假设。直接对公式求导，证出它在 $[0,2\alpha]$ 上不增、
  在 $2\alpha$ 处为 $0$。
- `lens_area_fact`：与 `LensFacts.lens_area` 同型，以 `ArchimedesHatBox` 为唯一前提参数。
- `lensFacts_of_hatBox`：由上两条拼出 `LensFacts`。
- `sphereCapArea_of_hatBox`：由同一前提推出 `SphereCapArea`（Archimedes 球冠面积）。`SphereCapArea` 本身也是
  未证的前提，所以这只说明两条前提互相对得上；与 Mathlib 的归一化对照是帽盒积分在全集上等于 `sphereArea_univ`
  （$4\pi$），由对抗审查的探针实跑核过，未写进本文件。
- `lensArea_eq_lensFormula`：`Section9Packing.lensArea` 就是 `lensFormula (arcsin U) (2 arcsin(sin β))`，逐项同一式。

## 唯一的显式前提

`ArchimedesHatBox`：单位球面面积测度在柱坐标下是 $dz\,d\varphi$。对任一正交标准三元组 $(e,u,v)$ 与可测集 $A$，
$$\mathrm{sphereArea}(A)=\int_{-1}^{1}\int_0^{2\pi}\mathbf 1_A\big(ze+\sqrt{1-z^2}(\cos\varphi\,u+\sin\varphi\,v)\big)\,d\varphi\,dz.$$
它是标准事实（Archimedes 帽盒定理的测度形式）。经典出处：Archimedes《论球与圆柱》卷 I 命题 42、43（编号依版本，待查）；
测度形式（柱坐标面积元为 $dz\,d\varphi$）的教科书出处待查。它以定理参数出现，不是公理声明。本文件没有由 Mathlib 的
`Measure.toSphere` 推出它。

## 面积的证法（积分证法，不是作者的路线）

作者的路线（原稿第 744 行）用 Gauss–Bonnet 与球面等腰三角形。Mathlib 没有曲面上的 Gauss–Bonnet，也没有 Girard 定理，
本文件改走直接积分：

- 冠心角距 $\vartheta\ge2\alpha$ 时两冠不交（`sphCap_inter_eq_empty`）；$\vartheta=0$ 时两冠相同，面积由
  `sphereCapArea_of_hatBox` 给出。
- $0<\vartheta<2\alpha$ 时，柱坐标的轴取两冠心所在平面的法向 $n$，$\varphi=\pi$ 对着两冠心的角平分方向。
  高度 $z$ 处的纬圆上，落在透镜里的 $\varphi$ 是长 $2\arccos\frac{\cos\alpha}{\sqrt{1-z^2}}-\vartheta$ 的一段弧
  （负时为空），它在 $|z|\le h$、$h=\sqrt{1-\cos^2\alpha/\cos^2(\vartheta/2)}$ 时非负。
- 对 $z$ 积分：原函数
  $F(z)=2\big(z\arccos\frac{\cos\alpha}{\sqrt{1-z^2}}-\cos\alpha\arcsin\frac{z}{\sin\alpha}
  +\arcsin\frac{z\cos\alpha}{\sin\alpha\sqrt{1-z^2}}\big)-\vartheta z$，
  由微积分基本定理得 $F(h)-F(-h)$，化简后逐项等于 `lensFormula`。
-/

@[expose] public section

namespace LinearVolumeBound

open Real MeasureTheory

local notation "E3" => EuclideanSpace ℝ (Fin 3)

noncomputable def lensAuxG (α ϑ : ℝ) : ℝ :=
  2 * π - 4 * Real.cos α * Real.arccos (Real.tan (ϑ / 2) / Real.tan α) -
    4 * Real.arcsin (Real.sin (ϑ / 2) / Real.sin α)

theorem lensFormula_eq_lensAuxG {α ϑ : ℝ} (h : ϑ < 2 * α) : lensFormula α ϑ = lensAuxG α ϑ := by
  unfold lensFormula lensAuxG
  simp [h]

theorem lensFormula_eq_zero_of_le {α ϑ : ℝ} (h : 2 * α ≤ ϑ) : lensFormula α ϑ = 0 := by
  unfold lensFormula
  simp [not_lt.2 h]

theorem lensAux_tan_bounds {α u : ℝ} (hα1 : α < π / 2) (hu0 : 0 < u) (hu1 : u < α) :
    0 < Real.tan u ∧ Real.tan u < Real.tan α := by
  have hpi := Real.pi_pos
  exact ⟨Real.tan_pos_of_pos_of_lt_pi_div_two hu0 (by linarith),
    Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) hα1 hu1⟩

theorem lensAux_sin_lt {α u : ℝ} (hα1 : α < π / 2) (hu1 : u < α) (hu0 : 0 < u) :
    Real.sin u < Real.sin α := by
  have hpi := Real.pi_pos
  exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hα1.le hu1

theorem lensAux_sqrt_identity {α ϑ : ℝ} (hsα : Real.sin α ≠ 0) (hcu : 0 < Real.cos (ϑ / 2)) :
    Real.sqrt (1 - (Real.sin (ϑ / 2) / Real.sin α) ^ 2) =
      Real.cos (ϑ / 2) * Real.sqrt (1 - (Real.tan (ϑ / 2) / Real.tan α) ^ 2) := by
  have hpy : 1 - (Real.sin (ϑ / 2) / Real.sin α) ^ 2 =
      Real.cos (ϑ / 2) ^ 2 * (1 - (Real.tan (ϑ / 2) / Real.tan α) ^ 2) := by
    rw [Real.tan_eq_sin_div_cos (ϑ / 2), Real.tan_eq_sin_div_cos α, div_div_eq_mul_div]
    have hsc := Real.sin_sq_add_cos_sq (ϑ / 2)
    have hsc' := Real.sin_sq_add_cos_sq α
    have hS : Real.sin α * (Real.sin α)⁻¹ = 1 := mul_inv_cancel₀ hsα
    have hc : Real.cos (ϑ / 2) * (Real.cos (ϑ / 2))⁻¹ = 1 := mul_inv_cancel₀ hcu.ne'
    linear_combination (-1 : ℝ) * hsc + (Real.sin (ϑ / 2) ^ 2 * (Real.sin α)⁻¹ ^ 2) * hsc'
      + (-(Real.sin (ϑ / 2) ^ 2) * (1 + Real.sin α * (Real.sin α)⁻¹)) * hS
      + (Real.sin (ϑ / 2) ^ 2 * (Real.sin α)⁻¹ ^ 2 * Real.cos α ^ 2 *
          (Real.cos (ϑ / 2) * (Real.cos (ϑ / 2))⁻¹ + 1)) * hc
  rw [hpy, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcu.le]

theorem lensAuxG_hasDerivAt {α ϑ : ℝ} (hα0 : 0 < α) (hα1 : α < π / 2)
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 2 * α) :
    HasDerivAt (lensAuxG α)
      (2 * (Real.cos α ^ 2 - Real.cos (ϑ / 2) ^ 2) /
        (Real.sin α * Real.cos (ϑ / 2) ^ 2 * Real.sqrt (1 - (Real.tan (ϑ / 2) / Real.tan α) ^ 2))) ϑ := by
  have hpi := Real.pi_pos
  have hu0 : 0 < ϑ / 2 := by linarith
  have hu1 : ϑ / 2 < α := by linarith
  obtain ⟨ht0, ht1⟩ := lensAux_tan_bounds hα1 hu0 hu1
  have hcu : 0 < Real.cos (ϑ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsu : 0 < Real.sin (ϑ / 2) := Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith)
  have hsα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)
  have hcα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα1⟩
  have htα : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα0 hα1
  have hx1 : Real.tan (ϑ / 2) / Real.tan α < 1 := (div_lt_one htα).2 ht1
  have hx0 : 0 < Real.tan (ϑ / 2) / Real.tan α := div_pos ht0 htα
  have hy1 : Real.sin (ϑ / 2) / Real.sin α < 1 :=
    (div_lt_one hsα).2 (lensAux_sin_lt hα1 hu1 hu0)
  have hxm : Real.tan (ϑ / 2) / Real.tan α ≠ -1 := by intro h; linarith
  have hym : Real.sin (ϑ / 2) / Real.sin α ≠ -1 := by
    intro h
    have : 0 < Real.sin (ϑ / 2) / Real.sin α := div_pos hsu hsα
    linarith
  have hu : HasDerivAt (fun ϑ : ℝ => ϑ / 2) (1 / 2) ϑ := (hasDerivAt_id' ϑ).div_const 2
  have ht := (Real.hasDerivAt_tan hcu.ne').comp ϑ hu
  have hx := ht.div_const (Real.tan α)
  have harc := (Real.hasDerivAt_arccos hxm hx1.ne).comp ϑ hx
  have hs := hu.sin
  have hys := hs.div_const (Real.sin α)
  have harcs := (Real.hasDerivAt_arcsin hym hy1.ne).comp ϑ hys
  have hcomb := ((hasDerivAt_const ϑ (2 * π)).sub (harc.const_mul (4 * Real.cos α))).sub
    (harcs.const_mul 4)
  have ha_pos : 0 < Real.sqrt (1 - (Real.tan (ϑ / 2) / Real.tan α) ^ 2) :=
    Real.sqrt_pos.2 (by nlinarith)
  refine hcomb.congr_deriv ?_
  rw [lensAux_sqrt_identity hsα.ne' hcu]
  generalize Real.sqrt (1 - (Real.tan (ϑ / 2) / Real.tan α) ^ 2) = a at ha_pos ⊢
  rw [Real.tan_eq_sin_div_cos α]
  have hsα' := hsα.ne'
  have hcα' := hcα.ne'
  have hcu' := hcu.ne'
  have ha' := ha_pos.ne'
  field_simp
  ring

theorem lensAuxG_antitoneOn {α : ℝ} (hα0 : 0 < α) (hα1 : α < π / 2) :
    AntitoneOn (lensAuxG α) (Set.Icc 0 (2 * α)) := by
  have hcont : ContinuousOn (lensAuxG α) (Set.Icc 0 (2 * α)) := by
    have hpi := Real.pi_pos
    have hmaps : Set.MapsTo (fun ϑ : ℝ => ϑ / 2) (Set.Icc 0 (2 * α)) {x : ℝ | Real.cos x ≠ 0} := by
      intro ϑ hϑ
      exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hϑ.1], by linarith [hϑ.2]⟩).ne'
    have htan : ContinuousOn (fun ϑ : ℝ => Real.tan (ϑ / 2)) (Set.Icc 0 (2 * α)) :=
      Real.continuousOn_tan.comp (continuous_id.div_const 2).continuousOn hmaps
    have hsin : ContinuousOn (fun ϑ : ℝ => Real.sin (ϑ / 2)) (Set.Icc 0 (2 * α)) :=
      (Real.continuous_sin.comp (continuous_id.div_const 2)).continuousOn
    have harccos : ContinuousOn (fun ϑ : ℝ => Real.arccos (Real.tan (ϑ / 2) / Real.tan α))
        (Set.Icc 0 (2 * α)) :=
      Real.continuous_arccos.comp_continuousOn (htan.div_const _)
    have harcsin : ContinuousOn (fun ϑ : ℝ => Real.arcsin (Real.sin (ϑ / 2) / Real.sin α))
        (Set.Icc 0 (2 * α)) :=
      Real.continuous_arcsin.comp_continuousOn (hsin.div_const _)
    exact (continuousOn_const.sub (continuousOn_const.mul harccos)).sub
      (continuousOn_const.mul harcsin)
  have hdiff : DifferentiableOn ℝ (lensAuxG α) (interior (Set.Icc 0 (2 * α))) := by
    rw [interior_Icc]
    intro ϑ hϑ
    exact (lensAuxG_hasDerivAt hα0 hα1 hϑ.1 hϑ.2).differentiableAt.differentiableWithinAt
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (2 * α)) hcont hdiff ?_
  intro ϑ hϑ
  rw [interior_Icc] at hϑ
  rw [(lensAuxG_hasDerivAt hα0 hα1 hϑ.1 hϑ.2).deriv]
  have hsα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
  have hcα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα1⟩
  have hle : Real.cos α < Real.cos (ϑ / 2) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by linarith [hϑ.1]) hα1.le (by linarith [hϑ.2])
  apply div_nonpos_of_nonpos_of_nonneg
  · nlinarith
  · exact mul_nonneg (mul_nonneg hsα.le (sq_nonneg _)) (Real.sqrt_nonneg _)

theorem lensAuxG_two_alpha {α : ℝ} (hα0 : 0 < α) (hα1 : α < π / 2) : lensAuxG α (2 * α) = 0 := by
  have htα : Real.tan α ≠ 0 := (Real.tan_pos_of_pos_of_lt_pi_div_two hα0 hα1).ne'
  have hsα : Real.sin α ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])).ne'
  unfold lensAuxG
  rw [show 2 * α / 2 = α by ring, div_self htα, div_self hsα, Real.arccos_one, Real.arcsin_one]
  ring

theorem lensFormula_antitone {α : ℝ} (hα0 : 0 < α) (hα1 : α < π / 2) {ϑ₁ ϑ₂ : ℝ}
    (h1 : 0 ≤ ϑ₁) (h12 : ϑ₁ ≤ ϑ₂) :
    lensFormula α ϑ₂ ≤ lensFormula α ϑ₁ := by
  have hpi := Real.pi_pos
  have hanti := lensAuxG_antitoneOn hα0 hα1
  by_cases hc : ϑ₂ < 2 * α
  · have hc1 : ϑ₁ < 2 * α := lt_of_le_of_lt h12 hc
    rw [lensFormula_eq_lensAuxG hc, lensFormula_eq_lensAuxG hc1]
    exact hanti ⟨h1, hc1.le⟩ ⟨h1.trans h12, hc.le⟩ h12
  · rw [lensFormula_eq_zero_of_le (not_lt.1 hc)]
    by_cases hc1 : ϑ₁ < 2 * α
    · rw [lensFormula_eq_lensAuxG hc1]
      have h := hanti ⟨h1, hc1.le⟩ ⟨by linarith, le_rfl⟩ (by linarith)
      rw [lensAuxG_two_alpha hα0 hα1] at h
      exact h
    · exact (lensFormula_eq_zero_of_le (not_lt.1 hc1)).ge

theorem lensFormula_eq_two_sector_minus_girard {α ϑ : ℝ} (h : ϑ < 2 * α) :
    lensFormula α ϑ = 2 * (2 * Real.arccos (Real.tan (ϑ / 2) / Real.tan α) * (1 - Real.cos α) -
      (2 * Real.arccos (Real.tan (ϑ / 2) / Real.tan α) +
        2 * Real.arcsin (Real.sin (ϑ / 2) / Real.sin α) - π)) := by
  rw [lensFormula_eq_lensAuxG h]
  unfold lensAuxG
  ring

theorem lens_antitone_fact : ∀ α : ℝ, 0 < α → α < π / 2 → ∀ ϑ₁ ϑ₂ : ℝ, 0 ≤ ϑ₁ → ϑ₁ ≤ ϑ₂ → ϑ₂ ≤ π →
    lensFormula α ϑ₂ ≤ lensFormula α ϑ₁ :=
  fun _ hα0 hα1 _ _ h1 h12 _ => lensFormula_antitone hα0 hα1 h1 h12



noncomputable def hatBoxPoint (e u v : E3) (z φ : ℝ) : E3 :=
  z • e + Real.sqrt (1 - z ^ 2) • (Real.cos φ • u + Real.sin φ • v)

/-- 标准事实（Archimedes 帽盒定理）：单位球面面积测度 `sphereArea` 在以 `e` 为轴、`u v` 为赤道正交标准基的柱坐标下
是 $dz\,d\varphi$。出处待查。 -/
def ArchimedesHatBox : Prop :=
  ∀ e u v : E3, ‖e‖ = 1 → ‖u‖ = 1 → ‖v‖ = 1 →
    inner ℝ e u = 0 → inner ℝ e v = 0 → inner ℝ u v = 0 →
    ∀ A : Set E3, MeasurableSet A →
      sphereArea A = ∫⁻ z in Set.Ioo (-1 : ℝ) 1, ∫⁻ φ in Set.Ioo 0 (2 * π),
        A.indicator 1 (hatBoxPoint e u v z φ)

theorem exists_unit_orthogonal (a b : E3) : ∃ n : E3, ‖n‖ = 1 ∧ inner ℝ n a = 0 ∧ inner ℝ n b = 0 := by
  set K : Submodule ℝ E3 := Submodule.span ℝ {a, b}
  have hK : Module.finrank ℝ K ≤ 2 := by
    refine (finrank_span_le_card ({a, b} : Set E3)).trans ?_
    simpa using Finset.card_insert_le a {b}
  have hsum := K.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace, Fintype.card_fin] at hsum
  have hne : Kᗮ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hsum
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have ha : inner ℝ w a = 0 :=
    Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (by simp)) hw
  have hb : inner ℝ w b = 0 :=
    Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (by simp)) hw
  refine ⟨(‖w‖⁻¹ : ℝ) • w, norm_smul_inv_norm hw0, ?_, ?_⟩
  · rw [real_inner_smul_left, ha, mul_zero]
  · rw [real_inner_smul_left, hb, mul_zero]

theorem hatBoxPoint_norm {e u v : E3} (he : ‖e‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (heu : inner ℝ e u = 0) (hev : inner ℝ e v = 0) (huv : inner ℝ u v = 0)
    {z : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1) (φ : ℝ) : ‖hatBoxPoint e u v z φ‖ = 1 := by
  have hρ : Real.sqrt (1 - z ^ 2) ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (by nlinarith [hz.1, hz.2])
  have hsq : ‖hatBoxPoint e u v z φ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    unfold hatBoxPoint
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    simp only [real_inner_self_eq_norm_sq, he, hu, hv, heu, hev, huv, real_inner_comm e u,
      real_inner_comm e v, real_inner_comm u v]
    have := Real.sin_sq_add_cos_sq φ
    linear_combination (Real.sqrt (1 - z ^ 2) ^ 2) * this + hρ
  have h0 := norm_nonneg (hatBoxPoint e u v z φ)
  nlinarith

theorem hatBoxPoint_inner {e u v : E3} (z φ : ℝ) (w : E3) :
    inner ℝ (hatBoxPoint e u v z φ) w =
      z * inner ℝ e w + Real.sqrt (1 - z ^ 2) * (Real.cos φ * inner ℝ u w + Real.sin φ * inner ℝ v w) := by
  unfold hatBoxPoint
  simp only [inner_add_left, real_inner_smul_left]

theorem arccos_lt_iff_cos_lt {x α : ℝ} (_hx1 : -1 ≤ x) (hx2 : x ≤ 1) (hα0 : 0 ≤ α) (hαπ : α ≤ π) :
    Real.arccos x < α ↔ Real.cos α < x := by
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have := Real.arccos_le_arccos hle
    rw [Real.arccos_cos hα0 hαπ] at this
    linarith
  · intro h
    have := Real.arccos_lt_arccos (Real.neg_one_le_cos α) h hx2
    rwa [Real.arccos_cos hα0 hαπ] at this

theorem mem_sphCap_iff {e x : E3} (he : e ≠ 0) (hx : ‖x‖ = 1) {α : ℝ} (hα0 : 0 ≤ α) (hαπ : α ≤ π) :
    x ∈ sphCap e α ↔ Real.cos α < inner ℝ x ((‖e‖⁻¹ : ℝ) • e) := by
  have hne : 0 < ‖e‖ := norm_pos_iff.2 he
  have hval : inner ℝ x ((‖e‖⁻¹ : ℝ) • e) = inner ℝ x e / (‖x‖ * ‖e‖) := by
    rw [real_inner_smul_right, hx, one_mul, inv_mul_eq_div]
  have hb := abs_le.mp (abs_real_inner_div_norm_mul_norm_le_one x e)
  simp only [sphCap, Set.mem_ofPred_eq, hx, true_and]
  unfold InnerProductGeometry.angle
  rw [hval]
  exact arccos_lt_iff_cos_lt hb.1 hb.2 hα0 hαπ

theorem sphereCapArea_of_hatBox (H : ArchimedesHatBox) : SphereCapArea := by
  refine ⟨fun e he α hα0 hαπ => ?_⟩
  obtain ⟨e₀, he₀def⟩ : ∃ e₀ : E3, e₀ = (‖e‖⁻¹ : ℝ) • e := ⟨_, rfl⟩
  have he₀ : ‖e₀‖ = 1 := he₀def ▸ norm_smul_inv_norm he
  obtain ⟨u, hu, hue, -⟩ := exists_unit_orthogonal e₀ e₀
  obtain ⟨v, hv, hve₀, hvu⟩ := exists_unit_orthogonal e₀ u
  have heu : inner ℝ e₀ u = 0 := by rw [real_inner_comm]; exact hue
  have hev : inner ℝ e₀ v = 0 := by rw [real_inner_comm]; exact hve₀
  have huv : inner ℝ u v = 0 := by rw [real_inner_comm]; exact hvu
  rw [H e₀ u v he₀ hu hv heu hev huv _ (measurableSet_sphCap e α)]
  have hinner : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∫⁻ φ in Set.Ioo 0 (2 * π),
      (sphCap e α).indicator 1 (hatBoxPoint e₀ u v z φ) =
        (Set.Ioi (Real.cos α)).indicator (fun _ => ENNReal.ofReal (2 * π)) z := by
    intro z hz
    have hmem : ∀ φ, hatBoxPoint e₀ u v z φ ∈ sphCap e α ↔ Real.cos α < z := by
      intro φ
      rw [mem_sphCap_iff he (hatBoxPoint_norm he₀ hu hv heu hev huv hz φ) hα0 hαπ, ← he₀def,
        hatBoxPoint_inner, real_inner_self_eq_norm_sq, he₀, hue, hve₀]
      simp
    by_cases hc : Real.cos α < z
    · rw [Set.indicator_of_mem (show z ∈ Set.Ioi (Real.cos α) from hc)]
      rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun _ => (1 : ENNReal))
        (fun φ _ => by simp [Set.indicator_of_mem ((hmem φ).2 hc)])]
      rw [setLIntegral_const, Real.volume_Ioo, one_mul, sub_zero]
    · rw [Set.indicator_of_notMem (show z ∉ Set.Ioi (Real.cos α) from hc)]
      rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun _ => (0 : ENNReal))
        (fun φ _ => by simp [Set.indicator_of_notMem (fun h => hc ((hmem φ).1 h))])]
      simp
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner, setLIntegral_indicator measurableSet_Ioi,
    setLIntegral_const, Set.inter_comm, Set.Ioo_inter_Ioi, Real.volume_Ioo,
    max_eq_right (Real.neg_one_le_cos α), ← ENNReal.ofReal_mul (by positivity)]


noncomputable def lensSliceAngle (c z : ℝ) : ℝ := Real.arccos (c / Real.sqrt (1 - z ^ 2))

noncomputable def lensSliceLength (c ϑ z : ℝ) : ℝ := 2 * lensSliceAngle c z - ϑ

noncomputable def lensSlicePrimitive (c s ϑ z : ℝ) : ℝ :=
  2 * (z * lensSliceAngle c z - c * Real.arcsin (z / s) +
    Real.arcsin (c * z / (s * Real.sqrt (1 - z ^ 2)))) - ϑ * z

theorem lensSlicePrimitive_hasDerivAt {c s ϑ z : ℝ} (hc : 0 < c) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1)
    (hz : z ^ 2 < s ^ 2) :
    HasDerivAt (lensSlicePrimitive c s ϑ) (lensSliceLength c ϑ z) z := by
  have hs1 : s ^ 2 < 1 := by nlinarith
  have hz1 : 0 < 1 - z ^ 2 := by linarith
  have hR2 : 0 < s ^ 2 - z ^ 2 := by linarith
  set ρ := Real.sqrt (1 - z ^ 2) with hρdef
  set R := Real.sqrt (s ^ 2 - z ^ 2) with hRdef
  have hρ : 0 < ρ := Real.sqrt_pos.2 hz1
  have hR : 0 < R := Real.sqrt_pos.2 hR2
  have hρ2 : ρ ^ 2 = 1 - z ^ 2 := Real.sq_sqrt hz1.le
  have hRR : R ^ 2 = s ^ 2 - z ^ 2 := Real.sq_sqrt hR2.le
  have hy0 : 0 < c / ρ := div_pos hc hρ
  have hy1 : c / ρ < 1 := by
    rw [div_lt_one hρ]
    nlinarith
  have hzs : z / s < 1 ∧ -1 < z / s := by
    have habs : |z| < s := abs_lt_of_sq_lt_sq' hz hs.le |> fun h => abs_lt.2 ⟨h.1, h.2⟩
    constructor
    · rw [div_lt_one hs]; linarith [le_abs_self z]
    · rw [lt_div_iff₀ hs]; linarith [neg_abs_le z]
  have hp : (c * z / (s * ρ)) ^ 2 < 1 := by
    rw [div_pow, div_lt_one (by positivity), mul_pow, mul_pow, hρ2]
    nlinarith
  have hp1 : c * z / (s * ρ) < 1 := by nlinarith
  have hpm : -1 < c * z / (s * ρ) := by nlinarith
  have hsq_y : Real.sqrt (1 - (c / ρ) ^ 2) = R / ρ := by
    rw [show 1 - (c / ρ) ^ 2 = (R / ρ) ^ 2 by
      rw [div_pow, div_pow, hRR]; field_simp; linear_combination hρ2 - hcs]
    exact Real.sqrt_sq (by positivity)
  have hsq_zs : Real.sqrt (1 - (z / s) ^ 2) = R / s := by
    rw [show 1 - (z / s) ^ 2 = (R / s) ^ 2 by
      rw [div_pow, div_pow, hRR]; field_simp]
    exact Real.sqrt_sq (by positivity)
  have hsq_p : Real.sqrt (1 - (c * z / (s * ρ)) ^ 2) = R / (s * ρ) := by
    rw [show 1 - (c * z / (s * ρ)) ^ 2 = (R / (s * ρ)) ^ 2 by
      rw [div_pow, div_pow, hRR, mul_pow, mul_pow, hρ2]; field_simp; linear_combination (-z ^ 2) * hcs]
    exact Real.sqrt_sq (by positivity)
  have hdρ : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x ^ 2)) (-(2 * z) / (2 * ρ)) z := by
    have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * z)) z := by
      simpa using ((hasDerivAt_id z).pow 2).const_sub 1
    exact h1.sqrt hz1.ne'
  have hdy : HasDerivAt (fun x : ℝ => c / Real.sqrt (1 - x ^ 2))
      ((0 * ρ - c * (-(2 * z) / (2 * ρ))) / ρ ^ 2) z :=
    (hasDerivAt_const z c).div hdρ hρ.ne'
  have hdk : HasDerivAt (lensSliceAngle c)
      (-(1 / Real.sqrt (1 - (c / ρ) ^ 2)) * ((0 * ρ - c * (-(2 * z) / (2 * ρ))) / ρ ^ 2)) z :=
    (Real.hasDerivAt_arccos (by linarith) hy1.ne).comp z hdy
  have hdzs : HasDerivAt (fun x : ℝ => Real.arcsin (x / s)) (1 / Real.sqrt (1 - (z / s) ^ 2) * (1 / s)) z := by
    have h := (Real.hasDerivAt_arcsin hzs.2.ne' hzs.1.ne).comp z ((hasDerivAt_id' z).div_const s)
    exact h
  have hdpin : HasDerivAt (fun x : ℝ => c * x / (s * Real.sqrt (1 - x ^ 2)))
      ((c * 1 * (s * ρ) - c * z * (s * (-(2 * z) / (2 * ρ)))) / (s * ρ) ^ 2) z :=
    (((hasDerivAt_id' z).const_mul c)).div (hdρ.const_mul s) (by positivity)
  have hdp : HasDerivAt (fun x : ℝ => Real.arcsin (c * x / (s * Real.sqrt (1 - x ^ 2))))
      (1 / Real.sqrt (1 - (c * z / (s * ρ)) ^ 2) *
        ((c * 1 * (s * ρ) - c * z * (s * (-(2 * z) / (2 * ρ)))) / (s * ρ) ^ 2)) z := by
    have h := (Real.hasDerivAt_arcsin hpm.ne' hp1.ne).comp z hdpin
    exact h
  have hall := ((((hasDerivAt_id z).mul hdk).sub (hdzs.const_mul c)).add hdp).const_mul 2 |>.sub
    ((hasDerivAt_id z).const_mul ϑ)
  unfold lensSlicePrimitive lensSliceLength
  refine hall.congr_deriv ?_
  rw [hsq_y, hsq_zs, hsq_p]
  simp only [id]
  generalize lensSliceAngle c z = k
  field_simp
  ring


noncomputable def lensHalfWidth (α ϑ : ℝ) : ℝ := Real.sqrt (1 - (Real.cos α / Real.cos (ϑ / 2)) ^ 2)

structure LensRegime (α ϑ : ℝ) : Prop where
  ϑ_pos : 0 < ϑ
  ϑ_lt : ϑ < 2 * α
  α_lt : α < π / 2

namespace LensRegime

variable {α ϑ : ℝ} (hr : LensRegime α ϑ)
include hr

theorem α_pos : 0 < α := by linarith [hr.ϑ_pos, hr.ϑ_lt]

theorem cos_α_pos : 0 < Real.cos α :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hr.α_pos, Real.pi_pos], hr.α_lt⟩

theorem sin_α_pos : 0 < Real.sin α :=
  Real.sin_pos_of_pos_of_lt_pi hr.α_pos (by linarith [hr.α_lt, Real.pi_pos])

theorem cos_half_pos : 0 < Real.cos (ϑ / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hr.ϑ_pos, Real.pi_pos], by linarith [hr.ϑ_lt, hr.α_lt]⟩

theorem sin_half_pos : 0 < Real.sin (ϑ / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [hr.ϑ_pos]) (by linarith [hr.ϑ_lt, hr.α_lt, Real.pi_pos])

theorem cos_α_lt_cos_half : Real.cos α < Real.cos (ϑ / 2) :=
  Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by linarith [hr.ϑ_pos]) hr.α_lt.le (by linarith [hr.ϑ_lt])

theorem cos_half_lt_one : Real.cos (ϑ / 2) < 1 := by
  have h := Real.sin_sq_add_cos_sq (ϑ / 2)
  have := hr.sin_half_pos
  nlinarith [hr.cos_half_pos]

theorem ratio_sq_lt_one : (Real.cos α / Real.cos (ϑ / 2)) ^ 2 < 1 := by
  rw [div_pow, div_lt_one (by positivity [hr.cos_half_pos])]
  nlinarith [hr.cos_α_pos, hr.cos_α_lt_cos_half]

theorem halfWidth_sq : lensHalfWidth α ϑ ^ 2 = 1 - (Real.cos α / Real.cos (ϑ / 2)) ^ 2 :=
  Real.sq_sqrt (by linarith [hr.ratio_sq_lt_one])

theorem halfWidth_pos : 0 < lensHalfWidth α ϑ :=
  Real.sqrt_pos.2 (by linarith [hr.ratio_sq_lt_one])

theorem halfWidth_sq_lt : lensHalfWidth α ϑ ^ 2 < Real.sin α ^ 2 := by
  rw [hr.halfWidth_sq, div_pow]
  have hC := hr.cos_half_pos
  have hc := hr.cos_α_pos
  have hC1 := hr.cos_half_lt_one
  have hs := Real.sin_sq_add_cos_sq α
  have key : Real.cos α ^ 2 < Real.cos α ^ 2 / Real.cos (ϑ / 2) ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    have : Real.cos (ϑ / 2) ^ 2 < 1 := by nlinarith
    nlinarith [pow_pos hc 2]
  linarith

theorem sqrt_one_sub_halfWidth_sq :
    Real.sqrt (1 - lensHalfWidth α ϑ ^ 2) = Real.cos α / Real.cos (ϑ / 2) := by
  rw [hr.halfWidth_sq, sub_sub_cancel]
  exact Real.sqrt_sq (div_pos hr.cos_α_pos hr.cos_half_pos).le

theorem sliceAngle_halfWidth : lensSliceAngle (Real.cos α) (lensHalfWidth α ϑ) = ϑ / 2 := by
  unfold lensSliceAngle
  rw [hr.sqrt_one_sub_halfWidth_sq, div_div_cancel₀ hr.cos_α_pos.ne',
    Real.arccos_cos (by linarith [hr.ϑ_pos]) (by linarith [hr.ϑ_lt, hr.α_lt, Real.pi_pos])]

theorem arcsin_halfWidth_div_sin :
    Real.arcsin (lensHalfWidth α ϑ / Real.sin α) = Real.arccos (Real.tan (ϑ / 2) / Real.tan α) := by
  have hC := hr.cos_half_pos
  have hc := hr.cos_α_pos
  have hs := hr.sin_α_pos
  have hS := hr.sin_half_pos
  have ht0 : 0 ≤ Real.tan (ϑ / 2) / Real.tan α := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]; positivity
  rw [Real.arccos_eq_arcsin ht0]
  congr 1
  have hw := hr.halfWidth_sq
  have hpos := hr.halfWidth_pos
  rw [show 1 - (Real.tan (ϑ / 2) / Real.tan α) ^ 2 = (lensHalfWidth α ϑ / Real.sin α) ^ 2 by
    rw [div_pow, div_pow, hw, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    field_simp
    linear_combination (-Real.cos α ^ 2) * Real.sin_sq_add_cos_sq (ϑ / 2) +
      Real.cos (ϑ / 2) ^ 2 * Real.sin_sq_add_cos_sq α]
  exact (Real.sqrt_sq (by positivity)).symm

theorem arcsin_corner_halfWidth :
    Real.arcsin (Real.cos α * lensHalfWidth α ϑ / (Real.sin α * Real.sqrt (1 - lensHalfWidth α ϑ ^ 2))) =
      Real.arccos (Real.sin (ϑ / 2) / Real.sin α) := by
  have hC := hr.cos_half_pos
  have hc := hr.cos_α_pos
  have hs := hr.sin_α_pos
  have hS := hr.sin_half_pos
  rw [Real.arccos_eq_arcsin (by positivity), hr.sqrt_one_sub_halfWidth_sq]
  congr 1
  have hw := hr.halfWidth_sq
  have hpos := hr.halfWidth_pos
  have e1 : Real.cos α * lensHalfWidth α ϑ / (Real.sin α * (Real.cos α / Real.cos (ϑ / 2))) =
      lensHalfWidth α ϑ * Real.cos (ϑ / 2) / Real.sin α := by
    field_simp
  rw [e1, show 1 - (Real.sin (ϑ / 2) / Real.sin α) ^ 2 =
      (lensHalfWidth α ϑ * Real.cos (ϑ / 2) / Real.sin α) ^ 2 by
    rw [div_pow, div_pow, mul_pow, hw]
    field_simp
    linear_combination Real.sin_sq_add_cos_sq α - Real.sin_sq_add_cos_sq (ϑ / 2)]
  exact (Real.sqrt_sq (by positivity)).symm

theorem primitive_halfWidth_sub :
    lensSlicePrimitive (Real.cos α) (Real.sin α) ϑ (lensHalfWidth α ϑ) -
      lensSlicePrimitive (Real.cos α) (Real.sin α) ϑ (-lensHalfWidth α ϑ) = lensFormula α ϑ := by
  unfold lensFormula
  simp only [hr.ϑ_lt, ↓reduceIte]
  have hodd : lensSlicePrimitive (Real.cos α) (Real.sin α) ϑ (-lensHalfWidth α ϑ) =
      -lensSlicePrimitive (Real.cos α) (Real.sin α) ϑ (lensHalfWidth α ϑ) := by
    unfold lensSlicePrimitive lensSliceAngle
    simp only [neg_sq, neg_div, Real.arcsin_neg, mul_neg, neg_mul]
    ring
  rw [hodd]
  unfold lensSlicePrimitive
  rw [hr.sliceAngle_halfWidth, hr.arcsin_halfWidth_div_sin, hr.arcsin_corner_halfWidth,
    Real.arccos_eq_pi_div_two_sub_arcsin (Real.sin (ϑ / 2) / Real.sin α)]
  ring

theorem sliceLength_continuousOn :
    ContinuousOn (lensSliceLength (Real.cos α) ϑ) (Set.Icc (-lensHalfWidth α ϑ) (lensHalfWidth α ϑ)) := by
  have hlt := hr.halfWidth_sq_lt
  intro z hz
  have hz2 : z ^ 2 ≤ lensHalfWidth α ϑ ^ 2 := by nlinarith [hz.1, hz.2]
  have hs1 : Real.sin α ^ 2 ≤ 1 := Real.sin_sq_le_one α
  have hρ : Real.sqrt (1 - z ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by nlinarith)).ne'
  unfold lensSliceLength lensSliceAngle
  refine ContinuousAt.continuousWithinAt ?_
  have : ContinuousAt (fun x : ℝ => Real.sqrt (1 - x ^ 2)) z := by fun_prop
  exact ((Real.continuous_arccos.continuousAt.comp (continuousAt_const.div this hρ)).const_mul 2).sub
    continuousAt_const

theorem integral_sliceLength :
    ∫ z in (-lensHalfWidth α ϑ)..lensHalfWidth α ϑ, lensSliceLength (Real.cos α) ϑ z = lensFormula α ϑ := by
  have hw := hr.halfWidth_pos
  have hlt := hr.halfWidth_sq_lt
  have hcs : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := by rw [add_comm]; exact Real.sin_sq_add_cos_sq α
  have hderiv : ∀ z ∈ Set.uIcc (-lensHalfWidth α ϑ) (lensHalfWidth α ϑ),
      HasDerivAt (lensSlicePrimitive (Real.cos α) (Real.sin α) ϑ) (lensSliceLength (Real.cos α) ϑ z) z := by
    intro z hz
    rw [Set.uIcc_of_le (by linarith)] at hz
    have hz2 : z ^ 2 ≤ lensHalfWidth α ϑ ^ 2 := by nlinarith [hz.1, hz.2]
    exact lensSlicePrimitive_hasDerivAt hr.cos_α_pos hr.sin_α_pos hcs (by linarith)
  have hcont := hr.sliceLength_continuousOn
  rw [← Set.uIcc_of_le (by linarith)] at hcont
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  exact hr.primitive_halfWidth_sub

theorem sliceLength_nonneg {z : ℝ} (hz : z ∈ Set.Icc (-lensHalfWidth α ϑ) (lensHalfWidth α ϑ)) :
    0 ≤ lensSliceLength (Real.cos α) ϑ z := by
  have hC := hr.cos_half_pos
  have hc := hr.cos_α_pos
  have hw := hr.halfWidth_sq
  have hlt := hr.halfWidth_sq_lt
  have hs1 : Real.sin α ^ 2 ≤ 1 := Real.sin_sq_le_one α
  have hz2 : z ^ 2 ≤ lensHalfWidth α ϑ ^ 2 := by nlinarith [hz.1, hz.2, hr.halfWidth_pos]
  have hz1 : 0 < 1 - z ^ 2 := by nlinarith
  have hρ : 0 < Real.sqrt (1 - z ^ 2) := Real.sqrt_pos.2 hz1
  have hρ2 : Real.sqrt (1 - z ^ 2) ^ 2 = 1 - z ^ 2 := Real.sq_sqrt hz1.le
  have hsq : Real.cos α ^ 2 ≤ (Real.cos (ϑ / 2) * Real.sqrt (1 - z ^ 2)) ^ 2 := by
    rw [mul_pow, hρ2]
    rw [hw, div_pow] at hz2
    have e : Real.cos (ϑ / 2) ^ 2 * (1 - (1 - Real.cos α ^ 2 / Real.cos (ϑ / 2) ^ 2)) = Real.cos α ^ 2 := by
      field_simp
      ring
    nlinarith [pow_pos hC 2]
  have hle : Real.cos α / Real.sqrt (1 - z ^ 2) ≤ Real.cos (ϑ / 2) := by
    rw [div_le_iff₀ hρ]
    nlinarith [mul_pos hC hρ]
  have harc := Real.arccos_le_arccos hle
  rw [Real.arccos_cos (by linarith [hr.ϑ_pos]) (by linarith [hr.ϑ_lt, hr.α_lt, Real.pi_pos])] at harc
  unfold lensSliceLength lensSliceAngle
  linarith

theorem sliceLength_nonpos {z : ℝ} (hz1 : z ∈ Set.Ioo (-1 : ℝ) 1)
    (hz : z ∉ Set.Icc (-lensHalfWidth α ϑ) (lensHalfWidth α ϑ)) :
    lensSliceLength (Real.cos α) ϑ z ≤ 0 := by
  have hC := hr.cos_half_pos
  have hc := hr.cos_α_pos
  have hw := hr.halfWidth_sq
  have hpos := hr.halfWidth_pos
  have hz2 : lensHalfWidth α ϑ ^ 2 < z ^ 2 := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hz
    rcases hz with h | h <;> nlinarith
  have hzz : 0 < 1 - z ^ 2 := by nlinarith [hz1.1, hz1.2]
  have hρ : 0 < Real.sqrt (1 - z ^ 2) := Real.sqrt_pos.2 hzz
  have hρ2 : Real.sqrt (1 - z ^ 2) ^ 2 = 1 - z ^ 2 := Real.sq_sqrt hzz.le
  have hsq : (Real.cos (ϑ / 2) * Real.sqrt (1 - z ^ 2)) ^ 2 < Real.cos α ^ 2 := by
    rw [mul_pow, hρ2]
    rw [hw, div_pow] at hz2
    have e : Real.cos (ϑ / 2) ^ 2 * (1 - (1 - Real.cos α ^ 2 / Real.cos (ϑ / 2) ^ 2)) = Real.cos α ^ 2 := by
      field_simp
      ring
    nlinarith [pow_pos hC 2]
  have hle : Real.cos (ϑ / 2) ≤ Real.cos α / Real.sqrt (1 - z ^ 2) := by
    rw [le_div_iff₀ hρ]
    nlinarith [mul_pos hC hρ]
  have harc := Real.arccos_le_arccos hle
  rw [Real.arccos_cos (by linarith [hr.ϑ_pos]) (by linarith [hr.ϑ_lt, hr.α_lt, Real.pi_pos])] at harc
  unfold lensSliceLength lensSliceAngle
  linarith

theorem lintegral_sliceLength :
    ∫⁻ z in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal (lensSliceLength (Real.cos α) ϑ z) =
      ENNReal.ofReal (lensFormula α ϑ) := by
  have hpos := hr.halfWidth_pos
  have hlt := hr.halfWidth_sq_lt
  have hs1 : Real.sin α ^ 2 ≤ 1 := Real.sin_sq_le_one α
  have hw1 : lensHalfWidth α ϑ < 1 := by nlinarith
  have hind : Set.EqOn (fun z => ENNReal.ofReal (lensSliceLength (Real.cos α) ϑ z))
      ((Set.Icc (-lensHalfWidth α ϑ) (lensHalfWidth α ϑ)).indicator
        (fun z => ENNReal.ofReal (lensSliceLength (Real.cos α) ϑ z))) (Set.Ioo (-1 : ℝ) 1) := by
    intro z hz
    by_cases hz' : z ∈ Set.Icc (-lensHalfWidth α ϑ) (lensHalfWidth α ϑ)
    · rw [Set.indicator_of_mem hz']
    · rw [Set.indicator_of_notMem hz', ENNReal.ofReal_eq_zero]
      exact hr.sliceLength_nonpos hz hz'
  have hsub : Set.Icc (-lensHalfWidth α ϑ) (lensHalfWidth α ϑ) ⊆ Set.Ioo (-1 : ℝ) 1 :=
    Set.Icc_subset_Ioo (by linarith) hw1
  have hint : IntegrableOn (lensSliceLength (Real.cos α) ϑ)
      (Set.Icc (-lensHalfWidth α ϑ) (lensHalfWidth α ϑ)) :=
    hr.sliceLength_continuousOn.integrableOn_Icc
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc (-lensHalfWidth α ϑ) (lensHalfWidth α ϑ))]
      lensSliceLength (Real.cos α) ϑ :=
    ae_restrict_of_forall_mem measurableSet_Icc fun z hz => hr.sliceLength_nonneg hz
  rw [setLIntegral_congr_fun measurableSet_Ioo hind, setLIntegral_indicator measurableSet_Icc,
    Set.inter_eq_left.2 hsub, ← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), hr.integral_sliceLength]

end LensRegime

theorem cos_gt_iff_abs_lt {q x : ℝ} (hq : 0 ≤ q) (hx : |x| ≤ 3 * π / 2) :
    q < Real.cos x ↔ |x| < Real.arccos q := by
  rw [← Real.cos_abs x]
  have hy0 : 0 ≤ |x| := abs_nonneg x
  by_cases hq1 : 1 < q
  · rw [Real.arccos_eq_zero.2 hq1.le]
    constructor
    · intro h
      linarith [Real.cos_le_one |x|]
    · intro h
      linarith
  push Not at hq1
  have ha := Real.arccos_le_pi_div_two.2 hq
  have hcq := Real.cos_arccos (by linarith) hq1
  by_cases hyπ : |x| ≤ π
  · constructor
    · intro h
      by_contra hle
      push Not at hle
      have := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg q) hyπ hle
      linarith
    · intro h
      have := Real.cos_lt_cos_of_nonneg_of_le_pi hy0 (Real.arccos_le_pi q) h
      linarith
  · push Not at hyπ
    have hcos : Real.cos |x| ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith)
    constructor
    · intro h
      linarith
    · intro h
      linarith [Real.pi_pos]

noncomputable def lensMid (e₀ f₀ : E3) (ϑ : ℝ) : E3 := (2 * Real.cos (ϑ / 2))⁻¹ • (e₀ + f₀)

noncomputable def lensDiff (e₀ f₀ : E3) (ϑ : ℝ) : E3 := (2 * Real.sin (ϑ / 2))⁻¹ • (f₀ - e₀)

theorem cos_eq_two_cos_half_sq (ϑ : ℝ) : Real.cos ϑ = 2 * Real.cos (ϑ / 2) ^ 2 - 1 := by
  rw [← Real.cos_two_mul]
  ring_nf

theorem cos_eq_one_sub_two_sin_half_sq (ϑ : ℝ) : Real.cos ϑ = 1 - 2 * Real.sin (ϑ / 2) ^ 2 := by
  rw [cos_eq_two_cos_half_sq]
  linear_combination 2 * Real.sin_sq_add_cos_sq (ϑ / 2)

theorem norm_eq_one_of_inner_self {x : E3} (h : inner ℝ x x = 1) : ‖x‖ = 1 := by
  rw [real_inner_self_eq_norm_sq] at h
  have := norm_nonneg x
  nlinarith

structure LensFrame (e₀ f₀ : E3) (ϑ : ℝ) : Prop where
  norm_e : ‖e₀‖ = 1
  norm_f : ‖f₀‖ = 1
  inner_ef : inner ℝ e₀ f₀ = Real.cos ϑ

namespace LensFrame

variable {e₀ f₀ : E3} {ϑ : ℝ} (hF : LensFrame e₀ f₀ ϑ) (hC : Real.cos (ϑ / 2) ≠ 0) (hS : Real.sin (ϑ / 2) ≠ 0)
include hF

include hC in
theorem mid_inner_e : inner ℝ (lensMid e₀ f₀ ϑ) e₀ = Real.cos (ϑ / 2) := by
  unfold lensMid
  rw [real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, hF.norm_e, real_inner_comm e₀ f₀,
    hF.inner_ef, cos_eq_two_cos_half_sq ϑ]
  field_simp
  ring

include hC in
theorem mid_inner_f : inner ℝ (lensMid e₀ f₀ ϑ) f₀ = Real.cos (ϑ / 2) := by
  unfold lensMid
  rw [real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, hF.norm_f, hF.inner_ef,
    cos_eq_two_cos_half_sq ϑ]
  field_simp
  ring

include hS in
theorem diff_inner_e : inner ℝ (lensDiff e₀ f₀ ϑ) e₀ = -Real.sin (ϑ / 2) := by
  unfold lensDiff
  rw [real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, hF.norm_e, real_inner_comm e₀ f₀,
    hF.inner_ef, cos_eq_one_sub_two_sin_half_sq ϑ]
  field_simp
  ring

include hS in
theorem diff_inner_f : inner ℝ (lensDiff e₀ f₀ ϑ) f₀ = Real.sin (ϑ / 2) := by
  unfold lensDiff
  rw [real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, hF.norm_f, hF.inner_ef,
    cos_eq_one_sub_two_sin_half_sq ϑ]
  field_simp
  ring

theorem inner_fe : inner ℝ f₀ e₀ = Real.cos ϑ := by
  rw [real_inner_comm]
  exact hF.inner_ef

include hC in
theorem mid_norm : ‖lensMid e₀ f₀ ϑ‖ = 1 := by
  refine norm_eq_one_of_inner_self ?_
  unfold lensMid
  rw [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right, inner_add_right]
  simp only [real_inner_self_eq_norm_sq, hF.norm_e, hF.norm_f, hF.inner_ef, hF.inner_fe, cos_eq_two_cos_half_sq ϑ]
  field_simp
  ring

include hS in
theorem diff_norm : ‖lensDiff e₀ f₀ ϑ‖ = 1 := by
  refine norm_eq_one_of_inner_self ?_
  unfold lensDiff
  rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [real_inner_self_eq_norm_sq, hF.norm_e, hF.norm_f, hF.inner_ef, hF.inner_fe, cos_eq_one_sub_two_sin_half_sq ϑ]
  field_simp
  ring

include hC in
theorem mid_inner_diff : inner ℝ (lensMid e₀ f₀ ϑ) (lensDiff e₀ f₀ ϑ) = 0 := by
  unfold lensDiff
  rw [real_inner_smul_right, inner_sub_right, hF.mid_inner_e hC, hF.mid_inner_f hC]
  ring

omit hF in
theorem orth_mid {n : E3} (hne : inner ℝ n e₀ = 0) (hnf : inner ℝ n f₀ = 0) :
    inner ℝ n (lensMid e₀ f₀ ϑ) = 0 := by
  unfold lensMid
  rw [real_inner_smul_right, inner_add_right, hne, hnf]
  ring

omit hF in
theorem orth_diff {n : E3} (hne : inner ℝ n e₀ = 0) (hnf : inner ℝ n f₀ = 0) :
    inner ℝ n (lensDiff e₀ f₀ ϑ) = 0 := by
  unfold lensDiff
  rw [real_inner_smul_right, inner_sub_right, hne, hnf]
  ring

end LensFrame

theorem lens_slice_mem {e f n : E3} {α ϑ z φ : ℝ} (hr : LensRegime α ϑ) (he : e ≠ 0) (hf : f ≠ 0)
    (hF : LensFrame ((‖e‖⁻¹ : ℝ) • e) ((‖f‖⁻¹ : ℝ) • f) ϑ)
    (hne : inner ℝ n ((‖e‖⁻¹ : ℝ) • e) = 0) (hnf : inner ℝ n ((‖f‖⁻¹ : ℝ) • f) = 0)
    (hz : z ∈ Set.Ioo (-1 : ℝ) 1) (hφ : φ ∈ Set.Ioo 0 (2 * π))
    (hnorm : ‖hatBoxPoint n (-lensMid ((‖e‖⁻¹ : ℝ) • e) ((‖f‖⁻¹ : ℝ) • f) ϑ)
      (lensDiff ((‖e‖⁻¹ : ℝ) • e) ((‖f‖⁻¹ : ℝ) • f) ϑ) z φ‖ = 1) :
    hatBoxPoint n (-lensMid ((‖e‖⁻¹ : ℝ) • e) ((‖f‖⁻¹ : ℝ) • f) ϑ)
        (lensDiff ((‖e‖⁻¹ : ℝ) • e) ((‖f‖⁻¹ : ℝ) • f) ϑ) z φ ∈ sphCap e α ∩ sphCap f α ↔
      φ ∈ Set.Ioo (π + ϑ / 2 - lensSliceAngle (Real.cos α) z) (π - ϑ / 2 + lensSliceAngle (Real.cos α) z) := by
  have hC := hr.cos_half_pos
  have hS := hr.sin_half_pos
  have hzz : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
  have hρ : 0 < Real.sqrt (1 - z ^ 2) := Real.sqrt_pos.2 hzz
  have hα0 := hr.α_pos
  have hPe : inner ℝ (hatBoxPoint n (-lensMid ((‖e‖⁻¹ : ℝ) • e) ((‖f‖⁻¹ : ℝ) • f) ϑ)
      (lensDiff ((‖e‖⁻¹ : ℝ) • e) ((‖f‖⁻¹ : ℝ) • f) ϑ) z φ) ((‖e‖⁻¹ : ℝ) • e) =
      Real.sqrt (1 - z ^ 2) * Real.cos (φ - π - ϑ / 2) := by
    rw [hatBoxPoint_inner, inner_neg_left, hne, hF.mid_inner_e hC.ne',
      hF.diff_inner_e hS.ne', show φ - π - ϑ / 2 = (φ - ϑ / 2) - π by ring, Real.cos_sub_pi, Real.cos_sub]
    ring
  have hPf : inner ℝ (hatBoxPoint n (-lensMid ((‖e‖⁻¹ : ℝ) • e) ((‖f‖⁻¹ : ℝ) • f) ϑ)
      (lensDiff ((‖e‖⁻¹ : ℝ) • e) ((‖f‖⁻¹ : ℝ) • f) ϑ) z φ) ((‖f‖⁻¹ : ℝ) • f) =
      Real.sqrt (1 - z ^ 2) * Real.cos (φ - π + ϑ / 2) := by
    rw [hatBoxPoint_inner, inner_neg_left, hnf, hF.mid_inner_f hC.ne',
      hF.diff_inner_f hS.ne', show φ - π + ϑ / 2 = (φ + ϑ / 2) - π by ring, Real.cos_sub_pi, Real.cos_add]
    ring
  have hq : 0 ≤ Real.cos α / Real.sqrt (1 - z ^ 2) := div_nonneg hr.cos_α_pos.le hρ.le
  have hb1 : |φ - π - ϑ / 2| ≤ 3 * π / 2 := by
    rw [abs_le]; constructor <;> linarith [hφ.1, hφ.2, hr.ϑ_pos, hr.ϑ_lt, hr.α_lt]
  have hb2 : |φ - π + ϑ / 2| ≤ 3 * π / 2 := by
    rw [abs_le]; constructor <;> linarith [hφ.1, hφ.2, hr.ϑ_pos, hr.ϑ_lt, hr.α_lt]
  rw [Set.mem_inter_iff, mem_sphCap_iff he hnorm hα0.le (by linarith [hr.α_lt, Real.pi_pos]),
    mem_sphCap_iff hf hnorm hα0.le (by linarith [hr.α_lt, Real.pi_pos]), hPe, hPf,
    ← div_lt_iff₀' hρ, ← div_lt_iff₀' hρ, cos_gt_iff_abs_lt hq hb1, cos_gt_iff_abs_lt hq hb2,
    abs_lt, abs_lt, Set.mem_Ioo]
  unfold lensSliceAngle
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have := hr.ϑ_pos
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem lens_area_fact (H : ArchimedesHatBox) :
    ∀ e f : EuclideanSpace ℝ (Fin 3), e ≠ 0 → f ≠ 0 → ∀ α : ℝ, 0 < α → α < π / 2 →
      sphereArea (sphCap e α ∩ sphCap f α) = ENNReal.ofReal (lensFormula α (InnerProductGeometry.angle e f)) := by
  intro e f he hf α hα0 hα1
  have hϑ0 := InnerProductGeometry.angle_nonneg e f
  by_cases hbig : 2 * α ≤ InnerProductGeometry.angle e f
  · rw [sphCap_inter_eq_empty hbig, measure_empty, lensFormula_eq_zero_of_le hbig, ENNReal.ofReal_zero]
  push Not at hbig
  rcases hϑ0.eq_or_lt with h0 | hpos
  · obtain ⟨-, r, hr0, hfr⟩ := InnerProductGeometry.angle_eq_zero_iff.1 h0.symm
    have hcap : sphCap f α = sphCap e α := by
      ext x
      simp only [sphCap, Set.mem_ofPred_eq, hfr, InnerProductGeometry.angle_smul_right_of_pos x e hr0]
    rw [hcap, Set.inter_self, (sphereCapArea_of_hatBox H).cap_area e he α hα0.le (by linarith [Real.pi_pos]),
      ← h0]
    congr 1
    unfold lensFormula
    simp only [show (0 : ℝ) < 2 * α by linarith, ↓reduceIte, zero_div, Real.tan_zero, Real.sin_zero,
      Real.arccos_zero, Real.arcsin_zero]
    ring
  set ϑ := InnerProductGeometry.angle e f with hϑ
  have hr : LensRegime α ϑ := ⟨hpos, hbig, hα1⟩
  have hC := hr.cos_half_pos
  have hS := hr.sin_half_pos
  have hF : LensFrame ((‖e‖⁻¹ : ℝ) • e) ((‖f‖⁻¹ : ℝ) • f) ϑ := by
    refine ⟨norm_smul_inv_norm he, norm_smul_inv_norm hf, ?_⟩
    rw [hϑ, InnerProductGeometry.cos_angle, real_inner_smul_left, real_inner_smul_right]
    field_simp
  obtain ⟨n, hn, hne, hnf⟩ := exists_unit_orthogonal ((‖e‖⁻¹ : ℝ) • e) ((‖f‖⁻¹ : ℝ) • f)
  set m := lensMid ((‖e‖⁻¹ : ℝ) • e) ((‖f‖⁻¹ : ℝ) • f) ϑ with hm
  set d := lensDiff ((‖e‖⁻¹ : ℝ) • e) ((‖f‖⁻¹ : ℝ) • f) ϑ with hd
  have hmn : ‖-m‖ = 1 := by rw [norm_neg]; exact hF.mid_norm hC.ne'
  have hdn : ‖d‖ = 1 := hF.diff_norm hS.ne'
  have hnm : inner ℝ n (-m) = 0 := by rw [inner_neg_right, LensFrame.orth_mid hne hnf, neg_zero]
  have hnd : inner ℝ n d = 0 := LensFrame.orth_diff hne hnf
  have hmd : inner ℝ (-m) d = 0 := by rw [inner_neg_left, hF.mid_inner_diff hC.ne', neg_zero]
  rw [H n (-m) d hn hmn hdn hnm hnd hmd _ ((measurableSet_sphCap e α).inter (measurableSet_sphCap f α)),
    ← hr.lintegral_sliceLength]
  refine setLIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
  have hlt : lensSliceAngle (Real.cos α) z ≤ π / 2 :=
    Real.arccos_le_pi_div_two.2 (div_nonneg hr.cos_α_pos.le (Real.sqrt_nonneg _))
  have hsub : Set.Ioo (π + ϑ / 2 - lensSliceAngle (Real.cos α) z) (π - ϑ / 2 + lensSliceAngle (Real.cos α) z) ⊆
      Set.Ioo 0 (2 * π) := by
    intro φ hφ
    constructor <;> linarith [hφ.1, hφ.2, Real.pi_pos]
  rw [setLIntegral_congr_fun measurableSet_Ioo
    (g := (Set.Ioo (π + ϑ / 2 - lensSliceAngle (Real.cos α) z)
      (π - ϑ / 2 + lensSliceAngle (Real.cos α) z)).indicator 1)
    (fun φ hφ => by
      have key := lens_slice_mem hr he hf hF hne hnf hz hφ (hatBoxPoint_norm hn hmn hdn hnm hnd hmd hz φ)
      rw [← hm, ← hd] at key
      by_cases hin : φ ∈ Set.Ioo (π + ϑ / 2 - lensSliceAngle (Real.cos α) z)
          (π - ϑ / 2 + lensSliceAngle (Real.cos α) z)
      · rw [Set.indicator_of_mem hin, Set.indicator_of_mem (key.2 hin), Pi.one_apply, Pi.one_apply]
      · rw [Set.indicator_of_notMem hin, Set.indicator_of_notMem (fun h => hin (key.1 h))]),
    setLIntegral_indicator measurableSet_Ioo, Set.inter_eq_left.2 hsub]
  simp only [Pi.one_apply]
  rw [setLIntegral_one, Real.volume_Ioo]
  unfold lensSliceLength
  congr 1
  ring

theorem lensFacts_of_hatBox (H : ArchimedesHatBox) : LensFacts :=
  ⟨lens_area_fact H, lens_antitone_fact⟩

theorem lensArea_eq_lensFormula :
    lensArea = lensFormula (Real.arcsin capU) (2 * Real.arcsin capSinBeta) := by
  have hs := s4d_sepS_pos
  have hpos2 : 0 < Real.sinh (2 * sepS) := Real.sinh_pos_iff.2 (by linarith)
  have hb0 : 0 < capSinBeta := by
    unfold capSinBeta
    exact div_pos (Real.sinh_pos_iff.2 (by rw [lenL_eq_half_sepS]; linarith)) hpos2
  have hbU : capSinBeta < capU := by
    unfold capSinBeta capU
    exact div_lt_div_of_pos_right (Real.sinh_lt_sinh.2 (by rw [lenL_eq_half_sepS]; linarith)) hpos2
  have hU1 : capU < 1 := by
    have hU2 := cap_exact.1
    nlinarith
  have hβα : Real.arcsin capSinBeta < Real.arcsin capU :=
    Real.arcsin_lt_arcsin (by linarith) hbU hU1.le
  have hsinα : Real.sin (Real.arcsin capU) = capU := Real.sin_arcsin (by linarith) hU1.le
  have hsinβ : Real.sin (Real.arcsin capSinBeta) = capSinBeta := Real.sin_arcsin (by linarith) (by linarith)
  unfold lensArea lensFormula capV0 capT capC
  rw [show 2 * Real.arcsin capSinBeta / 2 = Real.arcsin capSinBeta by ring, hsinα, hsinβ]
  simp only [show 2 * Real.arcsin capSinBeta < 2 * Real.arcsin capU by linarith, ↓reduceIte]
  ring

end LinearVolumeBound
