module

public import LinearVolumeBound.Proposition41

/-!
# 第 4' 节：不借助交替抵消的统一常数 $c_{\mathrm{abs}}$（原稿第 336 至 346 行）

原文（第 338 至 344 行）：「若不借助交替抵消而直接对 Racah 和逐项取模，可得对一切八角配置统一有效的常数
$$c_{\mathrm{abs}}=8\left(\Lambda\!\left(\frac\pi4\right)+\Lambda\!\left(\frac{3\pi}{8}\right)\right)<\frac{29}{5}.$$
证明沿用匹配法：将每对角和模 $\pi$ 归约至 $w\in[0,\pi)$。若原配对和为 $w$，贡献至多 $g(w)$；若为
$w+\pi$，贡献至多 $-\Lambda(w)$，而倍角公式给出 $2\Lambda(w/2)-\Lambda(w)=2\Lambda((\pi-w)/2)\ge 0$，故
$-\Lambda(w)\le g(w)$ 恒成立。每个匹配折后的四数之和仍为 $\pi$ 的整数倍，套用第 4 节的曲率比较，所有非零
候选为 $mg(l\pi/m)$（$2\le m\le 4$，$1\le l<m$）。除第 4 节中已证小于 $41/10$ 的 $l\le 2$ 情形外，唯一新增
候选即 $4g(3\pi/4)=c_{\mathrm{abs}}$。」

第 346 行：「由交错级数前两项得 $C>4/9$，又由 $\cos(\pi/8)>\sqrt3/2$ 与 $\log\sqrt3>1/2$ 得
$\Lambda(3\pi/8)\ge(\pi/8)\log(2\cos(\pi/8))>3/16$，配合第 4 节上界即知 $41/10<c_{\mathrm{abs}}<29/5$
（八角全取 $3\pi/8$ 时等号成立）。」这两个下界与等号情形已在 `LobachevskyBounds.lean`、`Pairing.lean` 证完；
第 346 行后半（吸收误差、推出 $L(K)<34800V_K$）属于定理 1.2 的拼接，不在本文件。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Finset

/-- $c_{\mathrm{abs}}=8(\Lambda(\pi/4)+\Lambda(3\pi/8))$（原稿第 341 行）。 -/
noncomputable def cAbs : ℝ :=
  8 * (lobachevsky (π / 4) + lobachevsky (3 * π / 8))

/-- 「将每对角和模 $\pi$ 归约至 $w\in[0,\pi)$」：$x+y\in[0,2\pi)$ 折成 $[0,\pi)$。 -/
noncomputable def foldPi (w : ℝ) : ℝ :=
  if w < π then w else w - π

/-- 「倍角公式给出 $2\Lambda(w/2)-\Lambda(w)=2\Lambda((\pi-w)/2)$」。 -/
theorem two_lobachevsky_half_sub_eq (w : ℝ) :
    2 * lobachevsky (w / 2) - lobachevsky w = 2 * lobachevsky ((π - w) / 2) := by
  have h2 := lobachevsky_two_mul (w / 2)
  have e1 : 2 * (w / 2) = w := by ring
  rw [e1] at h2
  have h3 := lobachevsky_add_pi (-((π - w) / 2))
  have h4 := lobachevsky_neg ((π - w) / 2)
  have e2 : -((π - w) / 2) + π = w / 2 + π / 2 := by ring
  rw [e2, h4] at h3
  linarith

/-- 「$\ge 0$」（$0\le w\le\pi$）。与上一条合起来即「$-\Lambda(w)\le g(w)$ 恒成立」（`neg_lobachevsky_le_gFun_of_double`）。 -/
theorem two_lobachevsky_pi_sub_half_nonneg {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ π) :
    0 ≤ 2 * lobachevsky ((π - w) / 2) := by
  exact mul_nonneg (by norm_num) (lobachevsky_nonneg (by linarith) (by linarith))

/-- 「故 $-\Lambda(w)\le g(w)$ 恒成立」（原稿第 344 行），由上两条推出。 -/
theorem neg_lobachevsky_le_gFun_of_double {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ π) :
    -lobachevsky w ≤ gFun w := by
  have h2 := two_lobachevsky_half_sub_eq w
  have h3 := two_lobachevsky_pi_sub_half_nonneg h0 h1
  unfold gFun
  linarith

/-- 「若原配对和为 $w$，贡献至多 $g(w)$；若为 $w+\pi$，贡献至多 $-\Lambda(w)$……故」每个配对
$f(x,y)\le g(\bar w)$，$\bar w$ 是折后的角和。 -/
theorem pairF_le_gFun_foldPi {x y : ℝ} (hx : x ∈ Set.Ico 0 π) (hy : y ∈ Set.Ico 0 π) :
    pairF x y ≤ gFun (foldPi (x + y)) := by
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  unfold foldPi
  by_cases h : x + y < π
  · simp only [h, ↓reduceIte]
    exact pairF_le_gFun hx0 hy0 h.le
  · simp only [h, ↓reduceIte]
    have h' : π ≤ x + y := not_lt.mp h
    have ht0 : 0 ≤ x + y - π := by linarith
    have ht1 : x + y - π ≤ π := by linarith
    have hA : pairF x y ≤ -lobachevsky (x + y - π) :=
      pairF_le_neg_lobachevsky hx0 hx1.le hy0 hy1.le ht0 (by ring)
    have hB := neg_lobachevsky_le_gFun_of_double ht0 ht1
    linarith

/-- 折后的角和在 $[0,\pi)$ 内。 -/
theorem foldPi_mem {w : ℝ} (h0 : 0 ≤ w) (h1 : w < 2 * π) : foldPi w ∈ Set.Ico 0 π := by
  unfold foldPi
  split_ifs with h
  · exact ⟨h0, h⟩
  · have h' : π ≤ w := not_lt.mp h
    exact ⟨by linarith, by linarith⟩

/-- 「每个匹配折后的四数之和仍为 $\pi$ 的整数倍」：总角 $N\pi$ 时，折后四数之和为 $n\pi$，$n\le 3$。 -/
theorem exists_sum_foldPi_eq {x y : Fin 4 → ℝ} (hxy : Reduced x y) {N : ℕ}
    (hS : totalAngle x y = N * π) (k : Fin 4) :
    ∃ n : ℕ, n ≤ 3 ∧ ∑ i, foldPi (pairSum x y k i) = n * π := by
  obtain ⟨hx, hy⟩ := hxy
  have hpi := Real.pi_pos
  have hrange : ∀ i, 0 ≤ pairSum x y k i ∧ pairSum x y k i < 2 * π := by
    intro i
    obtain ⟨hx0, hx1⟩ := hx i
    obtain ⟨hy0, hy1⟩ := hy (i + k)
    unfold pairSum
    constructor <;> linarith
  obtain ⟨c, hc⟩ : ∃ c : Fin 4 → ℕ, ∀ i, c i = if π ≤ pairSum x y k i then 1 else 0 :=
    ⟨fun i => if π ≤ pairSum x y k i then 1 else 0, fun i => rfl⟩
  have hfold : ∀ i, foldPi (pairSum x y k i) = pairSum x y k i - π * (c i : ℝ) := by
    intro i
    rw [hc i]
    unfold foldPi
    by_cases h : pairSum x y k i < π
    · have h' : ¬ π ≤ pairSum x y k i := not_le.mpr h
      simp [h, h']
    · have h' : π ≤ pairSum x y k i := not_lt.mp h
      simp [h, h']
  have hsum_pair : ∑ i, pairSum x y k i = (N : ℝ) * π := by
    rw [← hS]
    exact matching_angle_sum x y k
  have hsumc : ∑ i, foldPi (pairSum x y k i) = ((N : ℝ) - ((∑ i, c i : ℕ) : ℝ)) * π := by
    simp only [hfold]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_pair]
    push_cast
    ring
  have hnn : 0 ≤ ∑ i, foldPi (pairSum x y k i) :=
    Finset.sum_nonneg (fun i _ => (foldPi_mem (hrange i).1 (hrange i).2).1)
  have hlt4 : ∑ i, foldPi (pairSum x y k i) < 4 * π := by
    calc ∑ i, foldPi (pairSum x y k i) < ∑ _i : Fin 4, π :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
            (fun i _ => (foldPi_mem (hrange i).1 (hrange i).2).2)
      _ = 4 * π := by simp
  rw [hsumc] at hnn hlt4
  have hR0 : (0 : ℝ) ≤ (N : ℝ) - ((∑ i, c i : ℕ) : ℝ) := by
    by_contra hneg
    have hneg' := not_le.mp hneg
    have := mul_neg_of_neg_of_pos hneg' hpi
    linarith
  have hR4 : (N : ℝ) - ((∑ i, c i : ℕ) : ℝ) < 4 := by
    by_contra hneg
    have hneg' := not_lt.mp hneg
    have := mul_le_mul_of_nonneg_right hneg' hpi.le
    linarith
  have hEN : ∑ i, c i ≤ N := by
    have : ((∑ i, c i : ℕ) : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨N - ∑ i, c i, ?_, ?_⟩
  · have h4 : ((N - ∑ i, c i : ℕ) : ℝ) < 4 := by
      rw [Nat.cast_sub hEN]
      linarith
    have h4' : N - ∑ i, c i < 4 := by exact_mod_cast h4
    omega
  · rw [hsumc, Nat.cast_sub hEN]

/-- 「唯一新增候选即 $4g(3\pi/4)=c_{\mathrm{abs}}$」。 -/
theorem four_gFun_three_pi_div_four : 4 * gFun (3 * π / 4) = cAbs := by
  rw [gFun_three_pi_div_four]
  unfold cAbs
  ring

/-- 「$41/10<c_{\mathrm{abs}}<29/5$」（第 346 行）。 -/
theorem cAbs_bounds : 41 / 10 < cAbs ∧ cAbs < 29 / 5 := by
  have h1 := four_ninths_lt_lobachevsky_pi_div_four
  have h2 := three_sixteenths_lt_lobachevsky_three_pi_div_eight
  have h3 := lobachevsky_pi_div_four_lt
  have h4 := lobachevsky_three_pi_div_eight_lt
  unfold cAbs
  constructor <;> linarith

/-- 「所有非零候选为 $mg(l\pi/m)$（$2\le m\le 4$，$1\le l<m$）。除……$l\le 2$ 情形外，唯一新增候选即
$4g(3\pi/4)$」：总和 $n\pi$（$n\le 3$）的每个候选值都不超过 $c_{\mathrm{abs}}$。候选值 $m\,g(l\pi/m)$ 在 $m=0$ 时，Lean 中 `l * π / m` 按约定为 $0$，
乘以 $m=0$ 后候选值仍为 $0$，结论不受影响。 -/
theorem candidate_le_cAbs {n m l : ℕ} (hn : n ≤ 3) (h : IsCandidate n m l) :
    (m : ℝ) * gFun (l * π / m) ≤ cAbs := by
  have hC := cAbs_bounds
  rcases h with rfl | ⟨hm2, hm4, hl1, hlm, _⟩
  · simp only [Nat.cast_zero, zero_mul]
    linarith [hC.1]
  · by_cases hl2 : l ≤ 2
    · have hc2 : IsCandidate 2 m l := by
        unfold IsCandidate
        exact Or.inr ⟨hm2, hm4, hl1, hlm, hl2⟩
      have hlt := candidate_lt (le_refl 2) hc2
      linarith [hC.1]
    · have hl3 : l = 3 := by omega
      have hm4' : m = 4 := by omega
      subst hl3
      subst hm4'
      have e : ((3 : ℕ) : ℝ) * π / ((4 : ℕ) : ℝ) = 3 * π / 4 := by norm_num
      rw [e, ← four_gFun_three_pi_div_four]
      norm_num

/-- 单个匹配：匹配和不超过 $c_{\mathrm{abs}}$。 -/
theorem matchingSum_le_cAbs {x y : Fin 4 → ℝ} (hxy : Reduced x y) {N : ℕ}
    (hS : totalAngle x y = N * π) (k : Fin 4) :
    matchingSum x y k ≤ cAbs := by
  obtain ⟨n, hn3, hsum⟩ := exists_sum_foldPi_eq hxy hS k
  have hmem : (fun i => foldPi (pairSum x y k i)) ∈ gSlice (n * π) := by
    simp only [gSlice, Set.mem_ofPred_eq]
    refine ⟨fun i => ?_, hsum⟩
    obtain ⟨hx0, hx1⟩ := hxy.1 i
    obtain ⟨hy0, hy1⟩ := hxy.2 (i + k)
    have hpi := Real.pi_pos
    have hp0 : 0 ≤ pairSum x y k i := by unfold pairSum; linarith
    have hp1 : pairSum x y k i < 2 * π := by unfold pairSum; linarith
    exact Set.Ico_subset_Icc_self (foldPi_mem hp0 hp1)
  obtain ⟨m, l, hc, hle⟩ := gSum_le_candidate hmem
  have hpair : matchingSum x y k ≤ gSum (fun i => foldPi (pairSum x y k i)) := by
    unfold matchingSum gSum
    exact Finset.sum_le_sum (fun i _ => pairF_le_gFun_foldPi (hxy.1 i) (hxy.2 (i + k)))
  exact hpair.trans (hle.trans (candidate_le_cAbs hn3 hc))

/-- 第 4' 节：「对一切八角配置统一有效的常数」，$\Phi\le c_{\mathrm{abs}}$（八角全取 $3\pi/8$ 时等号成立，
见 `octaPhi_const_three_pi_div_eight`）。 -/
theorem octaPhi_le_cAbs {x y : Fin 4 → ℝ} (hxy : Reduced x y) {N : ℕ}
    (hS : totalAngle x y = N * π) :
    octaPhi x y ≤ cAbs := by
  exact octaPhi_le_of_matchingSum_le x y cAbs (fun k => matchingSum_le_cAbs hxy hS k)

/-- 见证：`octaPhi_le_cAbs` 的前提可满足（八角全为 $3\pi/8$，总角 $3\pi$）。 -/
theorem octaPhi_le_cAbs_witness :
    Reduced (fun _ => 3 * π / 8) (fun _ => 3 * π / 8) ∧
      totalAngle (fun _ => 3 * π / 8) (fun _ => 3 * π / 8) = (3 : ℕ) * π := by
  have hpi := Real.pi_pos
  refine ⟨⟨fun _ => ⟨show (0 : ℝ) ≤ 3 * π / 8 by linarith, show 3 * π / 8 < π by linarith⟩,
    fun _ => ⟨show (0 : ℝ) ≤ 3 * π / 8 by linarith, show 3 * π / 8 < π by linarith⟩⟩, ?_⟩
  simp only [totalAngle, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end LinearVolumeBound
