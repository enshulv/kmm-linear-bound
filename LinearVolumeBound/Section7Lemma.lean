module

public import LinearVolumeBound.Section7Poly

/-!
# 第 7 节（二）：两个驻点的表、Taylor 余项、四条边界与引理 7.1（原稿第 545 至 571 行）

接 `Section7Poly.lean`。次序照原稿：

1. 第 545 行：由 $Q=0$ 解出 $b_\pm$，代回 $P$ 剔除增根，余弦定理定位驻角。
2. 第 547 至 552 行：表（两行）与八项截断 $S_8$ 的误差。
3. 第 554 至 561 行：第二行各分量的区间；第一行的一阶误差估计。
4. 第 563 至 569 行：第二行的二阶 Taylor 余项。
5. 第 571 行：四条边界与四个角点。
6. 引理 7.1 的组装：最大点在边界上，或是内部驻点。

表的每一行照第 5 节的写法拆成「定位」（驻点前提推出驻角所在的区间）与「求值」（区间内 $F$ 的界）两步，另配见证引理
说明驻点前提可满足。证明全部留 `sorry`。

## Lean 的约定值

- `Real.sqrt` 对负数取 $0$：`bPlus`、`bMinus` 里是 $\sqrt{w^2-4\rho\delta/w}$，用到它们的陈述都带 $w^3\ge3/16$
  或 $w$ 落在 $(0.923,0.924)$、$(1.323,1.324)$ 内，被开方数非负。余弦定理里是 $\sqrt{Vw}$、$\sqrt{Uw}$，$U,V,w>0$。
- 除以 $0$ 得 $0$：`bPlus`、`bMinus` 在 $w=0$ 时取 $\sqrt{0}/(3/2)$ 之类的值，陈述都在 $w>0$ 下；余弦定理的分母为正。
- `Real.arcsin` 在 $[-1,1]$ 外截断：边界驻点的自变量 $\frac12\sqrt{(\rho+\sqrt{\rho^2+4\delta})/2}\approx0.4543$ 在 $[0,1]$ 内。
- `Real.cot` 在 $\sin=0$ 处取 $0$：第二行的矩形里 $\sin t$、$\sin(s+t)$ 不为零。
- `Real.log 0 = 0`：边界函数的导数陈述带 $\sin t\ne0$。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Set

/-! ### 定义（第 545、552 行） -/

/-- $b_+=(w+\sqrt{w^2-4\rho\delta/w})/(2\rho)$，$\rho=3/4$、$\delta=1/16$（第 545 行）。 -/
noncomputable def bPlus (w : ℝ) : ℝ := (w + Real.sqrt (w ^ 2 - 4 * (3 / 4) * (1 / 16) / w)) / (2 * (3 / 4))

/-- $b_-=(w-\sqrt{w^2-4\rho\delta/w})/(2\rho)$（第 545 行）。 -/
noncomputable def bMinus (w : ℝ) : ℝ := (w - Real.sqrt (w ^ 2 - 4 * (3 / 4) * (1 / 16) / w)) / (2 * (3 / 4))

/-- 八项截断 $S_8(x)=\frac12\sum_{j=1}^8\rho^j\sin(2jx)/j^2$，$\rho=3/4$（第 552 行）。求和下标从 $0$ 起，第 $j$ 项对应原稿的
$j+1$。 -/
noncomputable def sEight (x : ℝ) : ℝ :=
  1 / 2 * ∑ j ∈ Finset.range 8, (3 / 4 : ℝ) ^ (j + 1) * Real.sin (2 * ((j : ℝ) + 1) * x) / ((j : ℝ) + 1) ^ 2

/-! ### 定义的锚点 -/

/-- 由 $lo^2<x<hi^2$（$lo\ge0$、$hi>0$）得 $lo<\sqrt x<hi$。 -/
theorem s7b_sqrt_mem {x lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : 0 < hi) (h1 : lo ^ 2 < x) (h2 : x < hi ^ 2) :
    lo < Real.sqrt x ∧ Real.sqrt x < hi :=
  ⟨(Real.lt_sqrt hlo).2 h1, (Real.sqrt_lt' hhi).2 h2⟩

/-- 锚点：$b_+(1)=(1+\sqrt{13/16})/(3/2)\approx1.267592$。 -/
theorem bPlus_one : 1267 / 1000 < bPlus 1 ∧ bPlus 1 < 1268 / 1000 := by
  have h := s7b_sqrt_mem (x := 1 ^ 2 - 4 * (3 / 4) * (1 / 16) / 1) (lo := 90138 / 100000) (hi := 90139 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold bPlus
  exact ⟨by rw [lt_div_iff₀ (by norm_num)]; linarith [h.1], by rw [div_lt_iff₀ (by norm_num)]; linarith [h.2]⟩

/-- 锚点：$b_-(1)=(1-\sqrt{13/16})/(3/2)\approx0.065741$。 -/
theorem bMinus_one : 657 / 10000 < bMinus 1 ∧ bMinus 1 < 658 / 10000 := by
  have h := s7b_sqrt_mem (x := 1 ^ 2 - 4 * (3 / 4) * (1 / 16) / 1) (lo := 90138 / 100000) (hi := 90139 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold bMinus
  exact ⟨by rw [lt_div_iff₀ (by norm_num)]; linarith [h.2], by rw [div_lt_iff₀ (by norm_num)]; linarith [h.1]⟩

/-- 锚点：$b_+(1.323)\approx1.727539$。排除 $\sqrt{\cdot}$ 内的 $4\rho\delta/w$ 写成乘以 $w$（乘以 $w$ 时值约 $1.699113$）。 -/
theorem bPlus_1323 : 1727537 / 1000000 < bPlus (1323 / 1000) ∧ bPlus (1323 / 1000) < 1727541 / 1000000 := by
  have h := s7b_sqrt_mem (x := (1323 / 1000) ^ 2 - 4 * (3 / 4) * (1 / 16) / (1323 / 1000))
    (lo := 126830815 / 100000000) (hi := 126830822 / 100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold bPlus
  exact ⟨by rw [lt_div_iff₀ (by norm_num)]; linarith [h.1], by rw [div_lt_iff₀ (by norm_num)]; linarith [h.2]⟩

/-- 锚点：$b_-(1.323)\approx0.036461$。排除 $\sqrt{\cdot}$ 内的 $4\rho\delta/w$ 写成乘以 $w$（乘以 $w$ 时值约 $0.064887$）。 -/
theorem bMinus_1323 : 3646117 / 100000000 < bMinus (1323 / 1000) ∧ bMinus (1323 / 1000) < 3646125 / 100000000 := by
  have h := s7b_sqrt_mem (x := (1323 / 1000) ^ 2 - 4 * (3 / 4) * (1 / 16) / (1323 / 1000))
    (lo := 126830815 / 100000000) (hi := 126830822 / 100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold bMinus
  exact ⟨by rw [lt_div_iff₀ (by norm_num)]; linarith [h.2], by rw [div_lt_iff₀ (by norm_num)]; linarith [h.1]⟩

/-- 锚点：$S_8(\pi/4)=\frac12(\rho-\rho^3/9+\rho^5/25-\rho^7/49)\approx0.354947$。 -/
theorem sEight_pi_div_four : 354 / 1000 < sEight (π / 4) ∧ sEight (π / 4) < 356 / 1000 := by
  have hterm : ∀ n : ℕ, Real.sin (2 * ((n : ℝ) + 1) * (π / 4)) =
      [0, 1, 0, -1].getD ((n + 1) % 4) 0 := by
    intro n
    rw [← s7a_sin_nat_mul_pi_div_two]
    congr 1
    push_cast
    ring
  unfold sEight
  simp only [hterm, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

/-- 锚点：$S_8(\pi/6)\approx0.374836$。 -/
theorem sEight_pi_div_six : 374 / 1000 < sEight (π / 6) ∧ sEight (π / 6) < 376 / 1000 := by
  have hterm : ∀ n : ℕ, Real.sin (2 * ((n : ℝ) + 1) * (π / 6)) =
      [0, √3 / 2, √3 / 2, 0, -(√3 / 2), -(√3 / 2)].getD ((n + 1) % 6) 0 := by
    intro n
    rw [← s7a_sin_nat_mul_pi_div_three]
    congr 1
    push_cast
    ring
  unfold sEight
  simp only [hterm, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  have h3lo : (1.7320508 : ℝ) < √3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h3hi : √3 < 1.7320509 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor <;> linarith

/-- 锚点：$S_8(0.849)\approx0.339258$（第二行的有理中心 $s_c=0.849$ 处）。排除截成 7 项或 9 项：7 项约 $0.338592$，
9 项约 $0.339449$，都在区间外。 -/
theorem sEight_849 : 3392573 / 10000000 < sEight (849 / 1000) ∧ sEight (849 / 1000) < 3392581 / 10000000 := by
  have ha := s5a_pi_gt
  have hb := s5a_pi_lt
  unfold sEight
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 := s7a_sin_approx (a := 2 * (((0 : ℕ) : ℝ) + 1) * (849 / 1000)) (u0 := (50881469 / 400000000 : ℝ))
      (d := (1 / 400000000 : ℝ)) 1 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h1 := s7a_sin_approx (a := 2 * (((1 : ℕ) : ℝ) + 1) * (849 / 1000)) (u0 := (50881469 / 200000000 : ℝ))
      (d := (1 / 200000000 : ℝ)) 2 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h2 := s7a_sin_approx (a := 2 * (((2 : ℕ) : ℝ) + 1) * (849 / 1000)) (u0 := (152644407 / 400000000 : ℝ))
      (d := (3 / 400000000 : ℝ)) 3 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h3 := s7a_sin_approx (a := 2 * (((3 : ℕ) : ℝ) + 1) * (849 / 1000)) (u0 := (50881469 / 100000000 : ℝ))
      (d := (1 / 100000000 : ℝ)) 4 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h4 := s7a_sin_approx (a := 2 * (((4 : ℕ) : ℝ) + 1) * (849 / 1000)) (u0 := (50881469 / 80000000 : ℝ))
      (d := (1 / 80000000 : ℝ)) 5 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h5 := s7a_sin_approx (a := 2 * (((5 : ℕ) : ℝ) + 1) * (849 / 1000)) (u0 := (152644407 / 200000000 : ℝ))
      (d := (3 / 200000000 : ℝ)) 6 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h6 := s7a_sin_approx (a := 2 * (((6 : ℕ) : ℝ) + 1) * (849 / 1000)) (u0 := (-34018531 / 50000000 : ℝ))
      (d := (1 / 50000000 : ℝ)) 8 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h7 := s7a_sin_approx (a := 2 * (((7 : ℕ) : ℝ) + 1) * (849 / 1000)) (u0 := (-221266779 / 400000000 : ℝ))
      (d := (9 / 400000000 : ℝ)) 9 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  rw [abs_le] at h0 h1 h2 h3 h4 h5 h6 h7
  constructor <;> linarith

/-! ### 第 545 行：两支 $b_\pm$、剔除增根、余弦定理

原文：「由 $Q=0$ 解得 $b_\pm=(w\pm\sqrt{w^2-4\rho\delta/w})/(2\rho)$。将两支分别代回 $P$ 剔除增根，并对保留分支由余弦定理
$\cos s=(V+w-U)/(2\sqrt{Vw})$、$\cos t=(U+w-V)/(2\sqrt{Uw})$ 定位驻角」。 -/

/-- 第 545 行：$w>0$、$w^3\ge3/16$ 时，$Q(w,b)=0$ 当且仅当 $b=b_+$ 或 $b=b_-$。 -/
theorem quadQ_eq_zero_iff {w b : ℝ} (hw : 0 < w) (h3 : 3 / 16 ≤ w ^ 3) :
    quadQ w b = 0 ↔ b = bPlus w ∨ b = bMinus w := by
  have hD : 0 ≤ w ^ 2 - 4 * (3 / 4) * (1 / 16) / w := by
    rw [sub_nonneg, div_le_iff₀ hw]
    nlinarith
  have hS := Real.sq_sqrt hD
  have hS' : w * Real.sqrt (w ^ 2 - 4 * (3 / 4) * (1 / 16) / w) ^ 2 = w ^ 3 - 3 / 16 := by
    rw [hS]
    field_simp
  have key : quadQ w b = 3 / 4 * w * (b - bPlus w) * (b - bMinus w) := by
    unfold quadQ bPlus bMinus
    linear_combination (1 / 3) * hS'
  rw [key]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h (by positivity)
      · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (h | h) <;> simp [h]

/-- 第 545 行的余弦定理：$s,t>0$、$s+t<\pi$ 时
$\cos s=(V+w-U)/(2\sqrt{Vw})$、$\cos t=(U+w-V)/(2\sqrt{Uw})$，$U=4\sin^2s$、$V=4\sin^2t$、$w=4\sin^2(s+t)$。 -/
theorem cos_eq_law_of_cosines {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t < π) :
    Real.cos s = (4 * Real.sin t ^ 2 + wSt s t - 4 * Real.sin s ^ 2) /
        (2 * Real.sqrt (4 * Real.sin t ^ 2 * wSt s t)) ∧
      Real.cos t = (4 * Real.sin s ^ 2 + wSt s t - 4 * Real.sin t ^ 2) /
        (2 * Real.sqrt (4 * Real.sin s ^ 2 * wSt s t)) := by
  have h1 : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs (by linarith)
  have h2 : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht (by linarith)
  have h3 : 0 < Real.sin (s + t) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hst
  have e1 : Real.sqrt (4 * Real.sin t ^ 2 * wSt s t) = 4 * (Real.sin t * Real.sin (s + t)) := by
    unfold wSt
    rw [show 4 * Real.sin t ^ 2 * (4 * Real.sin (s + t) ^ 2) = (4 * (Real.sin t * Real.sin (s + t))) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have e2 : Real.sqrt (4 * Real.sin s ^ 2 * wSt s t) = 4 * (Real.sin s * Real.sin (s + t)) := by
    unfold wSt
    rw [show 4 * Real.sin s ^ 2 * (4 * Real.sin (s + t) ^ 2) = (4 * (Real.sin s * Real.sin (s + t))) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [e1, e2]
  unfold wSt
  constructor
  · rw [eq_div_iff (by positivity)]
    linear_combination 4 * s5b_law_cos_s s t
  · rw [eq_div_iff (by positivity)]
    linear_combination 4 * s5b_law_cos_t s t

/-- 表第一行「剔除分支的 $P$ 值区间 $(2,3)$」：$w\in(0.923,0.924)$ 时把 $b_+$ 代回 $P$ 得 $2<P<3$（真值约 $2.133$ 至
$2.139$）。 -/
theorem heronP_bPlus_row_one {w : ℝ} (hw : w ∈ Ioo (923 / 1000 : ℝ) (924 / 1000)) :
    heronP ((w ^ 2 - 1 / 16) / (3 / 4)) (w * bPlus w ^ 2) w ∈ Ioo (2 : ℝ) 3 := by
  sorry

/-- 表第二行「剔除分支的 $P$ 值区间 $(-1,-0.7)$」：$w\in(1.323,1.324)$ 时把 $b_-$ 代回 $P$（真值约 $-0.858$ 至 $-0.852$）。 -/
theorem heronP_bMinus_row_two {w : ℝ} (hw : w ∈ Ioo (1323 / 1000 : ℝ) (1324 / 1000)) :
    heronP ((w ^ 2 - 1 / 16) / (3 / 4)) (w * bMinus w ^ 2) w ∈ Ioo (-1 : ℝ) (-7 / 10) := by
  sorry

/-- 表第一行「保留分支 $b_-$」：$s+t<\pi$ 的驻点若 $w\in(0.923,0.924)$，则 $b=b_-(w)$。 -/
theorem stationary_row_one_branch {s t : ℝ} (h : IsInteriorStationaryF s t) (hlt : s + t < π)
    (hw : wSt s t ∈ Ioo (923 / 1000 : ℝ) (924 / 1000)) : bSt s t = bMinus (wSt s t) := by
  sorry

/-- 表第二行「保留分支 $b_+$」。 -/
theorem stationary_row_two_branch {s t : ℝ} (h : IsInteriorStationaryF s t) (hlt : s + t < π)
    (hw : wSt s t ∈ Ioo (1323 / 1000 : ℝ) (1324 / 1000)) : bSt s t = bPlus (wSt s t) := by
  sorry

/-- 第 552 行表第一行「把根夹窄」所需的数值：$R(0.92314)>0>R(0.92316)$，$R$ 在两端点之间有根。原稿没有写这一步的计算过程。 -/
theorem rFn_bracket_row_one : 0 < rFn (92314 / 100000) ∧ rFn (92316 / 100000) < 0 := by
  simp only [s7a_rFn_eq]
  norm_num

/-- 表第一行的定位：驻角与有理中心 $(2.603,0.038)$ 在各坐标上相差不到 $3/1000$（第 552 行）。真驻角约
$(2.602843,0.037636)$。

注：只用 $w\in(0.923,0.924)$ 定位不够，$w$ 走过这个区间时余弦定理给出的 $s$ 从约 $2.5996$ 变到 $2.6221$；证明要用驻点
处 $R(w)=0$ 把 $w$ 夹得更窄。 -/
theorem stationary_row_one_loc {s t : ℝ} (h : IsInteriorStationaryF s t) (hlt : s + t < π)
    (hw : wSt s t ∈ Ioo (923 / 1000 : ℝ) (924 / 1000)) :
    |s - 2603 / 1000| < 3 / 1000 ∧ |t - 38 / 1000| < 3 / 1000 := by
  sorry

/-- 表第二行的定位：「第二行满足 $0.848<s<0.850$、$1.678<t<1.683$」（第 552 行）。真驻角约 $(0.848551,1.680192)$。 -/
theorem stationary_row_two_loc {s t : ℝ} (h : IsInteriorStationaryF s t) (hlt : s + t < π)
    (hw : wSt s t ∈ Ioo (1323 / 1000 : ℝ) (1324 / 1000)) :
    s ∈ Ioo (848 / 1000 : ℝ) (850 / 1000) ∧ t ∈ Ioo (1678 / 1000 : ℝ) (1683 / 1000) := by
  sorry

/-- 见证：表第一行的驻点存在（定位陈述的前提可满足）。 -/
theorem exists_stationary_row_one :
    ∃ s t, IsInteriorStationaryF s t ∧ s + t < π ∧ wSt s t ∈ Ioo (923 / 1000 : ℝ) (924 / 1000) := by
  sorry

/-- 见证：表第二行的驻点存在。 -/
theorem exists_stationary_row_two :
    ∃ s t, IsInteriorStationaryF s t ∧ s + t < π ∧ wSt s t ∈ Ioo (1323 / 1000 : ℝ) (1324 / 1000) := by
  sorry

/-- 第 543 至 547 行合起来：$s+t<\pi$ 的内部驻点的 $w$ 落在表的两个窄区间之一。 -/
theorem stationary_wSt_cases {s t : ℝ} (h : IsInteriorStationaryF s t) (hlt : s + t < π) :
    wSt s t ∈ Ioo (923 / 1000 : ℝ) (924 / 1000) ∨ wSt s t ∈ Ioo (1323 / 1000 : ℝ) (1324 / 1000) := by
  have hm := stationary_wSt_mem h
  exact rFn_root_mem ⟨hm.1.le, hm.2⟩ (stationary_rFn_eq_zero h hlt)

/-! ### 第 552 行：八项截断的误差

原文：「上表末列以八项截断 $S_8(x)$ 替代 $\Lambda_\rho(x)$，其绝对截断误差满足 $|S_8(x)-\Lambda_\rho(x)|\le\rho^9/[162(1-\rho)]<1/500$。」 -/

/-- 第 552 行：$\lvert S_8(x)-\Lambda_{3/4}(x)\rvert\le\rho^9/[162(1-\rho)]$（尾项 $\frac12\sum_{j\ge9}\rho^j/j^2\le\frac{1}{2\cdot81}\rho^9/(1-\rho)$）。 -/
theorem abs_sEight_sub_le (x : ℝ) :
    |sEight x - lobachevskyRho (3 / 4) x| ≤ (3 / 4 : ℝ) ^ 9 / (162 * (1 - 3 / 4)) := by
  have h := s7a_abs_lobachevskyRho_sub_partial_le (ρ := 3 / 4) (by norm_num) (by norm_num) 8 x
  rw [abs_sub_comm]
  unfold sEight
  convert h using 1
  norm_num

/-- 第 552 行：$\rho^9/[162(1-\rho)]<1/500$（约 $0.001854$）。 -/
theorem trunc_bound_lt : (3 / 4 : ℝ) ^ 9 / (162 * (1 - 3 / 4)) < 1 / 500 := by
  norm_num

/-! ### 第 547 至 561 行：表的数值 -/

/-- $S_8(2.603)$ 的窄区间（真值约 $-0.3763057$）。 -/
theorem s7b_sEight_2603 :
    (-3763157 / 10000000 : ℝ) < sEight (2603 / 1000) ∧ sEight (2603 / 1000) < -3762957 / 10000000 := by
  have ha := s5a_pi_gt
  have hb := s5a_pi_lt
  unfold sEight
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 := s7a_sin_approx (a := 2 * (((0 : ℕ) : ℝ) + 1) * (2603 / 1000)) (u0 := (197444407 / 400000000 : ℝ))
      (d := (3 / 400000000 : ℝ)) 3 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h1 := s7a_sin_approx (a := 2 * (((1 : ℕ) : ℝ) + 1) * (2603 / 1000)) (u0 := (-233429717 / 400000000 : ℝ))
      (d := (7 / 400000000 : ℝ)) 7 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h2 := s7a_sin_approx (a := 2 * (((2 : ℕ) : ℝ) + 1) * (2603 / 1000)) (u0 := (-3598531 / 40000000 : ℝ))
      (d := (1 / 40000000 : ℝ)) 10 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h3 := s7a_sin_approx (a := 2 * (((3 : ℕ) : ℝ) + 1) * (2603 / 1000)) (u0 := (161459097 / 400000000 : ℝ))
      (d := (13 / 400000000 : ℝ)) 13 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h4 := s7a_sin_approx (a := 2 * (((4 : ℕ) : ℝ) + 1) * (2603 / 1000)) (u0 := (-269415027 / 400000000 : ℝ))
      (d := (17 / 400000000 : ℝ)) 17 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h5 := s7a_sin_approx (a := 2 * (((5 : ℕ) : ℝ) + 1) * (2603 / 1000)) (u0 := (-3598531 / 20000000 : ℝ))
      (d := (1 / 20000000 : ℝ)) 20 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h6 := s7a_sin_approx (a := 2 * (((6 : ℕ) : ℝ) + 1) * (2603 / 1000)) (u0 := (125473787 / 400000000 : ℝ))
      (d := (23 / 400000000 : ℝ)) 23 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h7 := s7a_sin_approx (a := 2 * (((7 : ℕ) : ℝ) + 1) * (2603 / 1000)) (u0 := (-305400337 / 400000000 : ℝ))
      (d := (27 / 400000000 : ℝ)) 27 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  rw [abs_le] at h0 h1 h2 h3 h4 h5 h6 h7
  constructor <;> linarith

/-- $S_8(0.038)$ 的窄区间（真值约 $0.0513630$）。 -/
theorem s7b_sEight_0038 :
    (513529 / 10000000 : ℝ) < sEight (38 / 1000) ∧ sEight (38 / 1000) < 513729 / 10000000 := by
  have ha := s5a_pi_gt
  have hb := s5a_pi_lt
  unfold sEight
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 := s7a_sin_approx (a := 2 * (((0 : ℕ) : ℝ) + 1) * (38 / 1000)) (u0 := (19 / 250 : ℝ))
      (d := (0 / 1 : ℝ)) 0 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h1 := s7a_sin_approx (a := 2 * (((1 : ℕ) : ℝ) + 1) * (38 / 1000)) (u0 := (19 / 125 : ℝ))
      (d := (0 / 1 : ℝ)) 0 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h2 := s7a_sin_approx (a := 2 * (((2 : ℕ) : ℝ) + 1) * (38 / 1000)) (u0 := (57 / 250 : ℝ))
      (d := (0 / 1 : ℝ)) 0 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h3 := s7a_sin_approx (a := 2 * (((3 : ℕ) : ℝ) + 1) * (38 / 1000)) (u0 := (38 / 125 : ℝ))
      (d := (0 / 1 : ℝ)) 0 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h4 := s7a_sin_approx (a := 2 * (((4 : ℕ) : ℝ) + 1) * (38 / 1000)) (u0 := (19 / 50 : ℝ))
      (d := (0 / 1 : ℝ)) 0 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h5 := s7a_sin_approx (a := 2 * (((5 : ℕ) : ℝ) + 1) * (38 / 1000)) (u0 := (57 / 125 : ℝ))
      (d := (0 / 1 : ℝ)) 0 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h6 := s7a_sin_approx (a := 2 * (((6 : ℕ) : ℝ) + 1) * (38 / 1000)) (u0 := (133 / 250 : ℝ))
      (d := (0 / 1 : ℝ)) 0 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h7 := s7a_sin_approx (a := 2 * (((7 : ℕ) : ℝ) + 1) * (38 / 1000)) (u0 := (76 / 125 : ℝ))
      (d := (0 / 1 : ℝ)) 0 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  rw [abs_le] at h0 h1 h2 h3 h4 h5 h6 h7
  constructor <;> linarith

/-- $\Lambda(\pi-2.641)$ 的区间（真值约 $0.507004$）；$\pi-2.641$ 落在 $\Lambda$ 的递增区间 $[0,\pi/6]$ 内。 -/
theorem s7b_lobachevsky_pi_sub_2641 :
    (5069 / 10000 : ℝ) < lobachevsky (π - 2641 / 1000) ∧
      lobachevsky (π - 2641 / 1000) < 5071 / 10000 := by
  have ha := s5a_pi_gt
  have hb := s5a_pi_lt
  have hmem : ∀ x : ℝ, 5005926 / 10000000 ≤ x → x ≤ 5005927 / 10000000 →
      x ∈ Set.Icc 0 (π / 6) := fun x hx1 hx2 => ⟨by linarith, by linarith⟩
  have hp := hmem (5005926 / 10000000) le_rfl (by norm_num)
  have hq := hmem (5005927 / 10000000) (by norm_num) le_rfl
  have hx := hmem (π - 2641 / 1000) (by linarith) (by linarith)
  have hle1 := lobachevsky_monotoneOn hp hx (by linarith)
  have hle2 := lobachevsky_monotoneOn hx hq (by linarith)
  have hlow := lobPartial_le_lobachevsky 9 (θ := 5005926 / 10000000) (by norm_num) (by linarith)
  have hup := lobachevsky_le_lobPartial_add 9 (θ := 5005927 / 10000000) (by norm_num)
    (by linarith)
  have hR := s5c_rem_le 9 (θ := 5005927 / 10000000) (by norm_num)
  rw [s5c_lobPartial_nine] at hlow hup
  have h1 := s5a_log_le_series (y := (2 * (5005926 / 10000000) : ℝ)) 4 (by norm_num [abs_lt])
  have h2 := s5a_series_le_log (y := (2 * (5005927 / 10000000) : ℝ)) 4 (by norm_num [abs_lt])
  rw [abs_of_neg (by norm_num)] at h1 h2
  norm_num [Finset.sum_range_succ] at h1 h2
  norm_num at hR hlow hup hle1 hle2 ⊢
  constructor <;> linarith

/-- $\Lambda(0.038)$ 的区间（真值约 $0.135930$）；$\log0.076=\log1.216-4\log2$。 -/
theorem s7b_lobachevsky_0038 :
    (1358 / 10000 : ℝ) < lobachevsky (38 / 1000) ∧ lobachevsky (38 / 1000) < 1361 / 10000 := by
  have ha := s5a_pi_gt
  have hθ0 : (0 : ℝ) < 38 / 1000 := by norm_num
  have hlow := lobPartial_le_lobachevsky 9 hθ0 (by linarith)
  have hup := lobachevsky_le_lobPartial_add 9 hθ0 (by linarith)
  have hR := s5c_rem_le 9 hθ0.le
  have hsplit : Real.log (2 * (38 / 1000)) = Real.log (1216 / 1000) - 4 * Real.log 2 := by
    rw [show (2 * (38 / 1000) : ℝ) = (1216 / 1000) / 2 ^ 4 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  rw [s5c_lobPartial_nine, hsplit] at hlow hup
  have h1 := s5a_series_le_log (y := (1216 / 1000 : ℝ)) 10 (by norm_num [abs_lt])
  have h2 := s5a_log_le_series (y := (1216 / 1000 : ℝ)) 10 (by norm_num [abs_lt])
  rw [abs_of_neg (by norm_num)] at h1 h2
  norm_num [Finset.sum_range_succ] at h1 h2
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  norm_num at hR hlow hup ⊢
  constructor <;> nlinarith

/-- 表第一行「中心截断和区间 $(1.84,1.86)$」：$3S_8(s_c)+4S_8(t_c)-6\Lambda(s_c+t_c)-2\Lambda(t_c)$，
$(s_c,t_c)=(2.603,0.038)$（真值约 $1.846700$）。 -/
theorem row_one_centre_sum :
    3 * sEight (2603 / 1000) + 4 * sEight (38 / 1000) - 6 * lobachevsky (2603 / 1000 + 38 / 1000) -
        2 * lobachevsky (38 / 1000) ∈ Ioo (184 / 100 : ℝ) (186 / 100) := by
  have h1 := s7b_sEight_2603
  have h2 := s7b_sEight_0038
  have h3 := s7b_lobachevsky_pi_sub_2641
  have h4 := s7b_lobachevsky_0038
  rw [lobachevsky_pi_sub_neg] at h3
  rw [show (2603 / 1000 + 38 / 1000 : ℝ) = 2641 / 1000 by norm_num]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- $S_8(1.68)$ 的窄区间（真值约 $-0.0606226$）。 -/
theorem s7b_sEight_1680 :
    (-606235 / 10000000 : ℝ) < sEight (1680 / 1000) ∧ sEight (1680 / 1000) < -606215 / 10000000 := by
  have ha := s5a_pi_gt
  have hb := s5a_pi_lt
  unfold sEight
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 := s7a_sin_approx (a := 2 * (((0 : ℕ) : ℝ) + 1) * (1680 / 1000)) (u0 := (43681469 / 200000000 : ℝ))
      (d := (1 / 200000000 : ℝ)) 2 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h1 := s7a_sin_approx (a := 2 * (((1 : ℕ) : ℝ) + 1) * (1680 / 1000)) (u0 := (43681469 / 100000000 : ℝ))
      (d := (1 / 100000000 : ℝ)) 4 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h2 := s7a_sin_approx (a := 2 * (((2 : ℕ) : ℝ) + 1) * (1680 / 1000)) (u0 := (131044407 / 200000000 : ℝ))
      (d := (3 / 200000000 : ℝ)) 6 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h3 := s7a_sin_approx (a := 2 * (((3 : ℕ) : ℝ) + 1) * (1680 / 1000)) (u0 := (-278866779 / 400000000 : ℝ))
      (d := (9 / 400000000 : ℝ)) 9 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h4 := s7a_sin_approx (a := 2 * (((4 : ℕ) : ℝ) + 1) * (1680 / 1000)) (u0 := (-191503841 / 400000000 : ℝ))
      (d := (11 / 400000000 : ℝ)) 11 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h5 := s7a_sin_approx (a := 2 * (((5 : ℕ) : ℝ) + 1) * (1680 / 1000)) (u0 := (-104140903 / 400000000 : ℝ))
      (d := (13 / 400000000 : ℝ)) 13 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h6 := s7a_sin_approx (a := 2 * (((6 : ℕ) : ℝ) + 1) * (1680 / 1000)) (u0 := (-3355593 / 80000000 : ℝ))
      (d := (3 / 80000000 : ℝ)) 15 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h7 := s7a_sin_approx (a := 2 * (((7 : ℕ) : ℝ) + 1) * (1680 / 1000)) (u0 := (70584973 / 400000000 : ℝ))
      (d := (17 / 400000000 : ℝ)) 17 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  rw [abs_le] at h0 h1 h2 h3 h4 h5 h6 h7
  constructor <;> linarith

/-- $\Lambda(\pi-2.529)$ 的窄区间（真值约 $0.501049$）；$\pi-2.529$ 落在 $\Lambda$ 的递减区间 $[\pi/6,5\pi/6]$ 内。 -/
theorem s7b_lobachevsky_pi_sub_2529 :
    (501045 / 1000000 : ℝ) < lobachevsky (π - 2529 / 1000) ∧
      lobachevsky (π - 2529 / 1000) < 501053 / 1000000 := by
  have ha := s5a_pi_gt
  have hb := s5a_pi_lt
  have hmem : ∀ x : ℝ, 6125926 / 10000000 ≤ x → x ≤ 6125927 / 10000000 →
      x ∈ Set.Icc (π / 6) (5 * π / 6) := fun x hx1 hx2 => ⟨by linarith, by linarith⟩
  have hp := hmem (6125926 / 10000000) le_rfl (by norm_num)
  have hq := hmem (6125927 / 10000000) (by norm_num) le_rfl
  have hx := hmem (π - 2529 / 1000) (by linarith) (by linarith)
  have hle1 := lobachevsky_antitoneOn hp hx (by linarith)
  have hle2 := lobachevsky_antitoneOn hx hq (by linarith)
  have hlow := lobPartial_le_lobachevsky 9 (θ := 6125927 / 10000000) (by norm_num) (by linarith)
  have hup := lobachevsky_le_lobPartial_add 9 (θ := 6125926 / 10000000) (by norm_num)
    (by linarith)
  have hR := s5c_rem_le 9 (θ := 6125926 / 10000000) (by norm_num)
  rw [s5c_lobPartial_nine] at hlow hup
  have h1 := s5a_log_le_series (y := (2 * (6125927 / 10000000) : ℝ)) 12 (by norm_num [abs_lt])
  have h2 := s5a_series_le_log (y := (2 * (6125926 / 10000000) : ℝ)) 12 (by norm_num [abs_lt])
  rw [abs_of_neg (by norm_num)] at h1 h2
  norm_num [Finset.sum_range_succ] at h1 h2
  norm_num at hR hlow hup hle1 hle2 ⊢
  constructor <;> linarith

/-- $\Lambda(\pi-1.68)$ 的窄区间（真值约 $0.0754769$）；$\pi-1.68$ 落在 $\Lambda$ 的递减区间 $[\pi/6,5\pi/6]$ 内。 -/
theorem s7b_lobachevsky_pi_sub_1680 :
    (754765 / 10000000 : ℝ) < lobachevsky (π - 1680 / 1000) ∧
      lobachevsky (π - 1680 / 1000) < 754775 / 10000000 := by
  have ha := s5a_pi_gt
  have hb := s5a_pi_lt
  have hmem : ∀ x : ℝ, 14615926 / 10000000 ≤ x → x ≤ 14615927 / 10000000 →
      x ∈ Set.Icc (π / 6) (5 * π / 6) := fun x hx1 hx2 => ⟨by linarith, by linarith⟩
  have hp := hmem (14615926 / 10000000) le_rfl (by norm_num)
  have hq := hmem (14615927 / 10000000) (by norm_num) le_rfl
  have hx := hmem (π - 1680 / 1000) (by linarith) (by linarith)
  have hle1 := lobachevsky_antitoneOn hp hx (by linarith)
  have hle2 := lobachevsky_antitoneOn hx hq (by linarith)
  have hlow := lobPartial_le_lobachevsky 9 (θ := 14615927 / 10000000) (by norm_num) (by linarith)
  have hup := lobachevsky_le_lobPartial_add 9 (θ := 14615926 / 10000000) (by norm_num)
    (by linarith)
  have hR := s5c_rem_le 9 (θ := 14615926 / 10000000) (by norm_num)
  rw [s5c_lobPartial_nine, s5c_log_two_mul_eq (by norm_num)] at hlow hup
  have h1 := s5a_log_le_series (y := ((14615927 / 10000000 : ℝ) ^ 2 / 2)) 6 (by norm_num [abs_lt])
  have h2 := s5a_series_le_log (y := ((14615926 / 10000000 : ℝ) ^ 2 / 2)) 6 (by norm_num [abs_lt])
  rw [abs_of_neg (by norm_num)] at h1 h2
  norm_num [Finset.sum_range_succ] at h1 h2
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  norm_num at hR hlow hup hle1 hle2 ⊢
  constructor <;> linarith

/-- 第 554 至 559 行：第二行各分量的区间，$(s_c,t_c)=(0.849,1.680)$。真值约 $0.339258$、$-0.060623$、$-0.501049$、
$-0.075477$。原稿第 561 行：$\Lambda$ 值由标准级数展开配余项界求得，$S_8$ 中的正弦归约到 $[-\pi/2,\pi/2]$ 后用十五次
Taylor 多项式计算。 -/
theorem row_two_components :
    sEight (849 / 1000) ∈ Ioo (3392 / 10000 : ℝ) (3394 / 10000) ∧
      sEight (1680 / 1000) ∈ Ioo (-607 / 10000 : ℝ) (-605 / 10000) ∧
      lobachevsky (849 / 1000 + 1680 / 1000) ∈ Ioo (-5011 / 10000 : ℝ) (-5009 / 10000) ∧
      lobachevsky (1680 / 1000) ∈ Ioo (-756 / 10000 : ℝ) (-754 / 10000) := by
  have h1 := sEight_849
  have h2 := s7b_sEight_1680
  have h3 := s7b_lobachevsky_pi_sub_2529
  have h4 := s7b_lobachevsky_pi_sub_1680
  rw [lobachevsky_pi_sub_neg] at h3 h4
  rw [show (849 / 1000 + 1680 / 1000 : ℝ) = 2529 / 1000 by norm_num]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩⟩

/-- 表第二行「中心截断和区间 $(3.930,3.934)$」（真值约 $3.932530$），由上面四个分量的区间相加。 -/
theorem row_two_centre_sum :
    3 * sEight (849 / 1000) + 4 * sEight (1680 / 1000) - 6 * lobachevsky (849 / 1000 + 1680 / 1000) -
        2 * lobachevsky (1680 / 1000) ∈ Ioo (3930 / 1000 : ℝ) (3934 / 1000) := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := row_two_components
  constructor <;> linarith

/-! ### 第 561 行：第一行的一阶误差

原文：「在驻点与有理中心所张矩形内，由 $|\Lambda_\rho'|\le\log 4<7/5$、$|\log(2|\sin(s+t)|)|<1$、$|\log(2\sin t)|<3$ 得
$|F_s|<11$、$|F_t|<18$，一阶总误差连同七份截断误差不超过 $7/500+87/1000$，足以排除第一行。」 -/

/-- 第 561 行：$\lvert\Lambda_{3/4}'\rvert\le\log4$（$\delta+4\rho\sin^2x\in[1/16,49/16]$）。 -/
theorem abs_deriv_lobachevskyRho_le (x : ℝ) :
    |-(1 / 2) * Real.log ((1 - 3 / 4) ^ 2 + 4 * (3 / 4) * Real.sin x ^ 2)| ≤ Real.log 4 := by
  have hs := Real.sin_sq_le_one x
  have hpos : 0 < (1 - 3 / 4 : ℝ) ^ 2 + 4 * (3 / 4) * Real.sin x ^ 2 := by positivity
  have hlo : Real.log (1 / 16) ≤ Real.log ((1 - 3 / 4 : ℝ) ^ 2 + 4 * (3 / 4) * Real.sin x ^ 2) :=
    Real.log_le_log (by norm_num) (by nlinarith [sq_nonneg (Real.sin x)])
  have hhi : Real.log ((1 - 3 / 4 : ℝ) ^ 2 + 4 * (3 / 4) * Real.sin x ^ 2) ≤ Real.log 16 :=
    Real.log_le_log hpos (by nlinarith)
  have e1 : Real.log (1 / 16 : ℝ) = -(2 * Real.log 4) := by
    rw [one_div, Real.log_inv, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have e2 : Real.log (16 : ℝ) = 2 * Real.log 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  rw [abs_le]
  constructor <;> linarith

/-- 第 561 行：$\log4<7/5$。 -/
theorem log_four_lt : Real.log 4 < 7 / 5 := by
  have h := Real.log_two_lt_d9
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  linarith

/-- 第 561 行：第一行矩形内 $\lvert\log(2\lvert\sin(s+t)\rvert)\rvert<1$、$\lvert\log(2\sin t)\rvert<3$。 -/
theorem row_one_rect_logs {s t : ℝ} (hs : |s - 2603 / 1000| < 3 / 1000) (ht : |t - 38 / 1000| < 3 / 1000) :
    abs (Real.log |2 * Real.sin (s + t)|) < 1 ∧ abs (Real.log |2 * Real.sin t|) < 3 := by
  have ha := s5a_pi_gt
  have hb := s5a_pi_lt
  rw [abs_lt] at hs ht
  have he := Real.exp_one_gt_d9
  have hen1 : Real.exp (-1) < 2 / 5 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  have hen3 : Real.exp (-3) < 1 / 19 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 3) (by norm_num)]
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have hep3 : 1 < Real.exp 3 := by linarith [Real.add_one_lt_exp (by norm_num : (3 : ℝ) ≠ 0)]
  constructor
  · -- $\pi-(s+t)\in(0.494,0.507)$
    set y := π - (s + t) with hy
    have hy1 : 494 / 1000 < y := by linarith
    have hy2 : y < 507 / 1000 := by linarith
    have hsy : Real.sin (s + t) = Real.sin y := by rw [hy, Real.sin_pi_sub]
    have hlo := Real.sin_gt_sub_cube (x := y) (by linarith)
    have hy3 : y ^ 3 < (507 / 1000) ^ 3 := pow_lt_pow_left₀ hy2 (by linarith) (by norm_num)
    have hhi := Real.sin_lt (x := y) (by linarith)
    have hpos : 0 < 2 * Real.sin y := by nlinarith
    rw [hsy, abs_of_pos hpos, abs_lt]
    constructor
    · rw [Real.lt_log_iff_exp_lt hpos]
      nlinarith
    · rw [Real.log_lt_iff_lt_exp hpos]
      nlinarith
  · have hlo := Real.sin_gt_sub_cube (x := t) (by linarith)
    have ht3 : t ^ 3 < (41 / 1000) ^ 3 := pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
    have hhi := Real.sin_lt (x := t) (by linarith)
    have hpos : 0 < 2 * Real.sin t := by nlinarith
    rw [abs_of_pos hpos, abs_lt]
    constructor
    · rw [Real.lt_log_iff_exp_lt hpos]
      nlinarith
    · rw [Real.log_lt_iff_lt_exp hpos]
      nlinarith

/-- 第 561 行：第一行矩形内 $\lvert F_s\rvert<11$、$\lvert F_t\rvert<18$（偏导取 `hasDerivAt_fRho_fst`、`_snd` 的值）。 -/
theorem row_one_partials_lt {s t : ℝ} (hs : |s - 2603 / 1000| < 3 / 1000) (ht : |t - 38 / 1000| < 3 / 1000) :
    abs (-(3 / 2) * Real.log ((1 - 3 / 4) ^ 2 + 4 * (3 / 4) * Real.sin s ^ 2) +
        6 * Real.log |2 * Real.sin (s + t)|) < 11 ∧
      abs (-2 * Real.log ((1 - 3 / 4) ^ 2 + 4 * (3 / 4) * Real.sin t ^ 2) +
        6 * Real.log |2 * Real.sin (s + t)| + 2 * Real.log |2 * Real.sin t|) < 18 := by
  obtain ⟨hL1, hL2⟩ := row_one_rect_logs hs ht
  have hd1 := abs_deriv_lobachevskyRho_le s
  have hd2 := abs_deriv_lobachevskyRho_le t
  have h4 := log_four_lt
  rw [abs_le] at hd1 hd2
  rw [abs_lt] at hL1 hL2 ⊢
  rw [abs_lt]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- 第 561 行：第一行矩形内 $F_{3/4}$ 落在中心截断和区间外扩「七份截断误差 $7/500$」与「一阶误差 $(11+18)\cdot3/1000=87/1000$」
的区间里。 -/
theorem row_one_value {s t : ℝ} (hs : |s - 2603 / 1000| < 3 / 1000) (ht : |t - 38 / 1000| < 3 / 1000) :
    184 / 100 - 7 / 500 - 87 / 1000 < fRho (3 / 4) s t ∧
      fRho (3 / 4) s t < 186 / 100 + 7 / 500 + 87 / 1000 := by
  have ha := s5a_pi_gt
  have hb := s5a_pi_lt
  have hs' := abs_lt.1 hs
  have ht' := abs_lt.1 ht
  -- 矩形内 $\sin t\ne0$、$\sin(s+t)\ne0$
  have hsin : ∀ x y : ℝ, |x - 2603 / 1000| < 3 / 1000 → |y - 38 / 1000| < 3 / 1000 →
      Real.sin y ≠ 0 ∧ Real.sin (x + y) ≠ 0 := by
    intro x y hx hy
    rw [abs_lt] at hx hy
    exact ⟨(Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne',
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'⟩
  have hmem : ∀ {a b c : ℝ}, |a - c| < 3 / 1000 → |b - c| < 3 / 1000 → ∀ x ∈ uIcc a b, |x - c| < 3 / 1000 := by
    intro a b c ha hb x hx
    rw [abs_lt] at ha hb ⊢
    rw [Set.mem_uIcc] at hx
    rcases hx with hx | hx <;> constructor <;> linarith [hx.1, hx.2]
  have hc0 : |(2603 / 1000 : ℝ) - 2603 / 1000| < 3 / 1000 := by norm_num
  have hc1 : |(38 / 1000 : ℝ) - 38 / 1000| < 3 / 1000 := by norm_num
  -- 第一步：固定 $t$，沿 $s$ 方向
  have m1 := s5n2_abs_sub_le (g := fun x => fRho (3 / 4) x t)
    (g' := fun x => -(3 / 2) * Real.log ((1 - 3 / 4) ^ 2 + 4 * (3 / 4) * Real.sin x ^ 2) +
        6 * Real.log |2 * Real.sin (x + t)|) (x₀ := 2603 / 1000) (x₁ := s) (K := 11)
    (fun x hx => hasDerivAt_fRho_fst (by norm_num) (by norm_num) (hsin x t (hmem hc0 hs x hx) ht).2)
    (fun x hx => (row_one_partials_lt (hmem hc0 hs x hx) ht).1.le)
  -- 第二步：固定 $s=2.603$，沿 $t$ 方向
  have m2 := s5n2_abs_sub_le (g := fun y => fRho (3 / 4) (2603 / 1000) y)
    (g' := fun y => -2 * Real.log ((1 - 3 / 4) ^ 2 + 4 * (3 / 4) * Real.sin y ^ 2) +
        6 * Real.log |2 * Real.sin (2603 / 1000 + y)| + 2 * Real.log |2 * Real.sin y|)
    (x₀ := 38 / 1000) (x₁ := t) (K := 18)
    (fun y hy => hasDerivAt_fRho_snd (by norm_num) (by norm_num) (hsin _ y hc0 (hmem hc1 ht y hy)).1
      (hsin _ y hc0 (hmem hc1 ht y hy)).2)
    (fun y hy => (row_one_partials_lt hc0 (hmem hc1 ht y hy)).2.le)
  have hsum := row_one_centre_sum
  have e1 := abs_sEight_sub_le (2603 / 1000)
  have e2 := abs_sEight_sub_le (38 / 1000)
  have htr := trunc_bound_lt
  rw [abs_le] at e1 e2 m1 m2
  have hsd : |s - 2603 / 1000| ≤ 3 / 1000 := hs.le
  have htd : |t - 38 / 1000| ≤ 3 / 1000 := ht.le
  obtain ⟨hs1, hs2⟩ := hsum
  have hF : fRho (3 / 4) (2603 / 1000) (38 / 1000) = 3 * lobachevskyRho (3 / 4) (2603 / 1000) +
      4 * lobachevskyRho (3 / 4) (38 / 1000) - 6 * lobachevsky (2603 / 1000 + 38 / 1000) -
      2 * lobachevsky (38 / 1000) := rfl
  constructor <;> nlinarith [abs_nonneg (s - 2603 / 1000), abs_nonneg (t - 38 / 1000)]

/-- 第 561 行「足以排除第一行」：第一行矩形内 $\lvert F_{3/4}\rvert<79/20$。 -/
theorem row_one_abs_lt {s t : ℝ} (hs : |s - 2603 / 1000| < 3 / 1000) (ht : |t - 38 / 1000| < 3 / 1000) :
    |fRho (3 / 4) s t| < 79 / 20 := by
  obtain ⟨h1, h2⟩ := row_one_value hs ht
  rw [abs_lt]
  constructor <;> linarith

/-! ### 第 563 至 569 行：第二行的二阶 Taylor 余项

原文：「对第二行利用驻点一阶导数为零：矩形内 $|\Lambda_\rho''|\le 2\rho/(1-\rho)^2=24$，且 $|\cot t|,|\cot(s+t)|<3$，二阶 Taylor
余项模长不超过 $\frac12[3\cdot 24+4\cdot 24+6\cdot 3(1+1)^2+2\cdot 3](3/1000)^2<1/800$。计入七份 Fourier 尾项误差，第二行上界为
$3.934+1/800+7/500<79/20$。」 -/

/-- 第 563 行：$\Lambda_\rho''(x)=-2\rho\sin2x/((1-\rho)^2+4\rho\sin^2x)$，$0\le\rho<1$（`hasDerivAt_lobachevskyRho` 的导数再求导）。 -/
theorem hasDerivAt_deriv_lobachevskyRho {ρ x : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    HasDerivAt (fun y => -(1 / 2) * Real.log ((1 - ρ) ^ 2 + 4 * ρ * Real.sin y ^ 2))
      (-(2 * ρ * Real.sin (2 * x)) / ((1 - ρ) ^ 2 + 4 * ρ * Real.sin x ^ 2)) x := by
  have hpos : 0 < (1 - ρ) ^ 2 + 4 * ρ * Real.sin x ^ 2 := by
    have : 0 < (1 - ρ) ^ 2 := by nlinarith
    positivity
  have h2 : HasDerivAt (fun y => Real.sin y ^ 2) (2 * Real.sin x * Real.cos x) x := by
    convert (hasDerivAt_sin x).fun_pow' 2 using 1
    simp [Finset.sum_range_succ]
    ring
  have h := (h2.const_mul (4 * ρ)).const_add ((1 - ρ) ^ 2)
  have hl := (h.log hpos.ne').const_mul (-(1 / 2))
  convert hl using 1
  rw [Real.sin_two_mul]
  field_simp
  ring

/-- 第 563 行：$\lvert\Lambda_{3/4}''\rvert\le2\rho/(1-\rho)^2=24$。 -/
theorem abs_second_deriv_lobachevskyRho_le (x : ℝ) :
    |-(2 * (3 / 4) * Real.sin (2 * x)) / ((1 - 3 / 4) ^ 2 + 4 * (3 / 4) * Real.sin x ^ 2)| ≤
      2 * (3 / 4) / (1 - 3 / 4) ^ 2 := by
  have hpos : 0 < (1 - 3 / 4 : ℝ) ^ 2 + 4 * (3 / 4) * Real.sin x ^ 2 := by positivity
  have hs := Real.abs_sin_le_one (2 * x)
  rw [abs_div, abs_of_pos hpos, div_le_div_iff₀ hpos (by norm_num), abs_neg, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2 * (3 / 4))]
  nlinarith [sq_nonneg (Real.sin x)]

/-- $\pi/6<x<5\pi/6$ 时 $\sin x>1/2$。 -/
theorem s7b_sin_gt_half {x : ℝ} (h1 : π / 6 < x) (h2 : x < 5 * π / 6) : 1 / 2 < Real.sin x := by
  rw [← Real.sin_pi_div_six]
  rcases le_or_gt x (π / 2) with hle | hgt
  · exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hle h1
  · rw [← Real.sin_pi_sub x]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)

/-- $\pi/6<x<5\pi/6$ 时 $\lvert\cot x\rvert<3$（$\sin x>1/3$ 给出 $\cot^2x<8$）。 -/
theorem s7b_abs_cot_lt_three {x : ℝ} (h1 : π / 6 < x) (h2 : x < 5 * π / 6) : |Real.cot x| < 3 := by
  have h := s5n4_cot_sq_lt (x := x) (by linarith [s7b_sin_gt_half h1 h2])
  rw [← sq_lt_sq₀ (abs_nonneg _) (by norm_num), sq_abs]
  linarith

/-- 第 563 行：第二行矩形（驻点与有理中心所张，含于 $(0.848,0.850)\times(1.678,1.683)$）内
$\lvert\cot t\rvert<3$、$\lvert\cot(s+t)\rvert<3$。 -/
theorem row_two_rect_cot {s t : ℝ} (hs : s ∈ Ioo (848 / 1000 : ℝ) (850 / 1000))
    (ht : t ∈ Ioo (1678 / 1000 : ℝ) (1683 / 1000)) :
    |Real.cot t| < 3 ∧ |Real.cot (s + t)| < 3 := by
  have ha := s5a_pi_gt
  have hb := s5a_pi_lt
  obtain ⟨hs1, hs2⟩ := hs
  obtain ⟨ht1, ht2⟩ := ht
  exact ⟨s7b_abs_cot_lt_three (by linarith) (by linarith), s7b_abs_cot_lt_three (by linarith) (by linarith)⟩

/-- 两端点都在开区间里时，连接它们的线段上的点也在。 -/
theorem s7b_mem_Ioo_segment {a b lo hi l : ℝ} (ha : a ∈ Ioo lo hi) (hb : b ∈ Ioo lo hi) (hl : l ∈ Icc (0 : ℝ) 1) :
    a + l * (b - a) ∈ Ioo lo hi := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨hl1, hl2⟩ := hl
  rcases le_total a b with hab | hab
  · have e1 : 0 ≤ l * (b - a) := mul_nonneg hl1 (by linarith)
    have e2 : l * (b - a) ≤ b - a := by nlinarith
    constructor <;> linarith
  · have e1 : l * (b - a) ≤ 0 := by nlinarith
    have e2 : b - a ≤ l * (b - a) := by nlinarith
    constructor <;> linarith

/-- 第 566 行：从驻点 $(s,t)$ 到有理中心 $(0.849,1.680)$ 作二阶 Taylor 展开，一阶项为零，余项不超过
$\frac12[3\cdot24+4\cdot24+6\cdot3(1+1)^2+2\cdot3](3/1000)^2$。 -/
theorem row_two_taylor {s t : ℝ} (h : IsInteriorStationaryF s t) (hs : s ∈ Ioo (848 / 1000 : ℝ) (850 / 1000))
    (ht : t ∈ Ioo (1678 / 1000 : ℝ) (1683 / 1000)) :
    |fRho (3 / 4) s t - fRho (3 / 4) (849 / 1000) (1680 / 1000)| ≤
      1 / 2 * (3 * 24 + 4 * 24 + 6 * 3 * (1 + 1) ^ 2 + 2 * 3) * (3 / 1000) ^ 2 := by
  obtain ⟨-, -, -, hFs, hFt⟩ := h
  have ha := s5a_pi_gt
  have hb := s5a_pi_lt
  set ds := 849 / 1000 - s with hds
  set dt := 1680 / 1000 - t with hdt
  clear_value ds dt
  have hds1 : |ds| ≤ 3 / 1000 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
  have hdt1 : |dt| ≤ 3 / 1000 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  -- 线段上的点留在矩形里
  have hσ : ∀ l ∈ Icc (0 : ℝ) 1, s + l * ds ∈ Ioo (848 / 1000 : ℝ) (850 / 1000) := fun l hl => by
    have := s7b_mem_Ioo_segment (b := 849 / 1000) hs ⟨by norm_num, by norm_num⟩ hl
    rwa [← hds] at this
  have hθ : ∀ l ∈ Icc (0 : ℝ) 1, t + l * dt ∈ Ioo (1678 / 1000 : ℝ) (1683 / 1000) := fun l hl => by
    have := s7b_mem_Ioo_segment (b := 1680 / 1000) ht ⟨by norm_num, by norm_num⟩ hl
    rwa [← hdt] at this
  have hsinθ : ∀ l ∈ Icc (0 : ℝ) 1, Real.sin (t + l * dt) ≠ 0 := fun l hl =>
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [(hθ l hl).1]) (by linarith [(hθ l hl).2])).ne'
  have hsinσθ : ∀ l ∈ Icc (0 : ℝ) 1, Real.sin (s + l * ds + (t + l * dt)) ≠ 0 := fun l hl =>
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [(hσ l hl).1, (hθ l hl).1])
      (by linarith [(hσ l hl).2, (hθ l hl).2])).ne'
  have hlin : ∀ (a d l : ℝ), HasDerivAt (fun l : ℝ => a + l * d) d l := fun a d l =>
    (((hasDerivAt_id l).mul_const d).const_add a).congr_deriv (by simp)
  have hlin2 : ∀ l : ℝ, HasDerivAt (fun l : ℝ => s + l * ds + (t + l * dt)) (ds + dt) l := fun l =>
    (hlin s ds l).add (hlin t dt l)
  -- $\psi(l)=F(s+l\,ds,\,t+l\,dt)$ 与它的一、二阶导数
  set A : ℝ → ℝ := fun x => -(1 / 2) * Real.log ((1 - 3 / 4) ^ 2 + 4 * (3 / 4) * Real.sin x ^ 2) with hA
  set A2 : ℝ → ℝ := fun x => -(2 * (3 / 4) * Real.sin (2 * x)) / ((1 - 3 / 4) ^ 2 + 4 * (3 / 4) * Real.sin x ^ 2)
    with hA2
  set L : ℝ → ℝ := fun x => Real.log |2 * Real.sin x| with hL
  have hψ' : ∀ l ∈ Icc (0 : ℝ) 1, HasDerivAt (fun l => fRho (3 / 4) (s + l * ds) (t + l * dt))
      ((3 * A (s + l * ds) + 6 * L (s + l * ds + (t + l * dt))) * ds +
        (4 * A (t + l * dt) + 6 * L (s + l * ds + (t + l * dt)) + 2 * L (t + l * dt)) * dt) l := by
    intro l hl
    have h1 := HasDerivAt.comp (h₂ := lobachevskyRho (3 / 4)) (h := fun l : ℝ => s + l * ds) l
      (hasDerivAt_lobachevskyRho (ρ := 3 / 4) (x := s + l * ds) (by norm_num) (by norm_num)) (hlin s ds l)
    have h2 := HasDerivAt.comp (h₂ := lobachevskyRho (3 / 4)) (h := fun l : ℝ => t + l * dt) l
      (hasDerivAt_lobachevskyRho (ρ := 3 / 4) (x := t + l * dt) (by norm_num) (by norm_num)) (hlin t dt l)
    have h3 := HasDerivAt.comp (h₂ := lobachevsky) (h := fun l : ℝ => s + l * ds + (t + l * dt)) l
      (hasDerivAt_lobachevsky (hsinσθ l hl)) (hlin2 l)
    have h4 := HasDerivAt.comp (h₂ := lobachevsky) (h := fun l : ℝ => t + l * dt) l
      (hasDerivAt_lobachevsky (hsinθ l hl)) (hlin t dt l)
    have h := (((h1.const_mul 3).add (h2.const_mul 4)).sub (h3.const_mul 6)).sub (h4.const_mul 2)
    exact h.congr_deriv (by simp only [hA, hL]; ring)
  have hψ'' : ∀ l ∈ Icc (0 : ℝ) 1, HasDerivAt (fun l =>
      (3 * A (s + l * ds) + 6 * L (s + l * ds + (t + l * dt))) * ds +
        (4 * A (t + l * dt) + 6 * L (s + l * ds + (t + l * dt)) + 2 * L (t + l * dt)) * dt)
      (3 * A2 (s + l * ds) * ds ^ 2 + 4 * A2 (t + l * dt) * dt ^ 2 +
        6 * Real.cot (s + l * ds + (t + l * dt)) * (ds + dt) ^ 2 + 2 * Real.cot (t + l * dt) * dt ^ 2) l := by
    intro l hl
    have h1 := HasDerivAt.comp (h₂ := A) (h := fun l : ℝ => s + l * ds) l
      (hasDerivAt_deriv_lobachevskyRho (ρ := 3 / 4) (x := s + l * ds) (by norm_num) (by norm_num)) (hlin s ds l)
    have h2 := HasDerivAt.comp (h₂ := A) (h := fun l : ℝ => t + l * dt) l
      (hasDerivAt_deriv_lobachevskyRho (ρ := 3 / 4) (x := t + l * dt) (by norm_num) (by norm_num)) (hlin t dt l)
    have h3 := HasDerivAt.comp (h₂ := fun y => Real.log |2 * Real.sin y|)
      (h := fun l : ℝ => s + l * ds + (t + l * dt)) l (s5b_hasDerivAt_log_abs_two_sin (hsinσθ l hl)) (hlin2 l)
    have h4 := HasDerivAt.comp (h₂ := fun y => Real.log |2 * Real.sin y|) (h := fun l : ℝ => t + l * dt) l
      (s5b_hasDerivAt_log_abs_two_sin (hsinθ l hl)) (hlin t dt l)
    have h := ((((h1.const_mul 3).add (h3.const_mul 6)).mul_const ds).add
      ((((h2.const_mul 4).add (h3.const_mul 6)).add (h4.const_mul 2)).mul_const dt))
    exact h.congr_deriv (by simp only [hA2]; ring)
  have hK : ∀ l ∈ Icc (0 : ℝ) 1, |3 * A2 (s + l * ds) * ds ^ 2 + 4 * A2 (t + l * dt) * dt ^ 2 +
        6 * Real.cot (s + l * ds + (t + l * dt)) * (ds + dt) ^ 2 + 2 * Real.cot (t + l * dt) * dt ^ 2| ≤
      (3 * 24 + 4 * 24 + 6 * 3 * (1 + 1) ^ 2 + 2 * 3) * (3 / 1000) ^ 2 := by
    intro l hl
    have e1 := abs_second_deriv_lobachevskyRho_le (s + l * ds)
    have e2 := abs_second_deriv_lobachevskyRho_le (t + l * dt)
    obtain ⟨c1, c2⟩ := row_two_rect_cot (hσ l hl) (hθ l hl)
    norm_num at e1 e2
    have q1 : ds ^ 2 ≤ (3 / 1000) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hds1 2
    have q2 : dt ^ 2 ≤ (3 / 1000) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdt1 2
    have q3 : (ds + dt) ^ 2 ≤ (1 + 1) ^ 2 * (3 / 1000) ^ 2 := by
      have : |ds + dt| ≤ (1 + 1) * (3 / 1000) := by
        calc |ds + dt| ≤ |ds| + |dt| := abs_add_le _ _
          _ ≤ (1 + 1) * (3 / 1000) := by linarith
      rw [← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have t1 : |3 * A2 (s + l * ds) * ds ^ 2| ≤ 3 * 24 * (3 / 1000) ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ds), abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have : |A2 (s + l * ds)| ≤ 24 := by simp only [hA2]; norm_num; linarith
      nlinarith [abs_nonneg (A2 (s + l * ds)), sq_nonneg ds]
    have t2 : |4 * A2 (t + l * dt) * dt ^ 2| ≤ 4 * 24 * (3 / 1000) ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg dt), abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have : |A2 (t + l * dt)| ≤ 24 := by simp only [hA2]; norm_num; linarith
      nlinarith [abs_nonneg (A2 (t + l * dt)), sq_nonneg dt]
    have t3 : |6 * Real.cot (s + l * ds + (t + l * dt)) * (ds + dt) ^ 2| ≤ 6 * 3 * (1 + 1) ^ 2 * (3 / 1000) ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (ds + dt)), abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      nlinarith [abs_nonneg (Real.cot (s + l * ds + (t + l * dt))), sq_nonneg (ds + dt)]
    have t4 : |2 * Real.cot (t + l * dt) * dt ^ 2| ≤ 2 * 3 * (3 / 1000) ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg dt), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [abs_nonneg (Real.cot (t + l * dt)), sq_nonneg dt]
    calc _ ≤ |3 * A2 (s + l * ds) * ds ^ 2| + |4 * A2 (t + l * dt) * dt ^ 2| +
          |6 * Real.cot (s + l * ds + (t + l * dt)) * (ds + dt) ^ 2| + |2 * Real.cot (t + l * dt) * dt ^ 2| := by
          refine (abs_add_le _ _).trans ?_
          gcongr
          refine (abs_add_le _ _).trans ?_
          gcongr
          exact abs_add_le _ _
      _ ≤ _ := by linarith
  have hT := s5n2_taylor_unit hψ' hψ'' hK
  simp only [zero_mul, add_zero, one_mul] at hT
  -- 驻点处一阶导数为零
  have hzero : (3 * A s + 6 * L (s + t)) * ds + (4 * A t + 6 * L (s + t) + 2 * L t) * dt = 0 := by
    simp only [hA, hL]
    have e1 : 3 * (-(1 / 2) * Real.log ((1 - 3 / 4) ^ 2 + 4 * (3 / 4) * Real.sin s ^ 2)) +
        6 * Real.log |2 * Real.sin (s + t)| = 0 := by linarith
    have e2 : 4 * (-(1 / 2) * Real.log ((1 - 3 / 4) ^ 2 + 4 * (3 / 4) * Real.sin t ^ 2)) +
        6 * Real.log |2 * Real.sin (s + t)| + 2 * Real.log |2 * Real.sin t| = 0 := by linarith
    rw [e1, e2]
    ring
  rw [hzero, sub_zero, hds, hdt, show s + (849 / 1000 - s) = 849 / 1000 by ring,
    show t + (1680 / 1000 - t) = 1680 / 1000 by ring] at hT
  rw [abs_sub_comm]
  linarith

/-- 第 566 行：余项常数 $\frac12\cdot246\cdot9\cdot10^{-6}=0.001107<1/800$。 -/
theorem taylor_const_lt : 1 / 2 * (3 * 24 + 4 * 24 + 6 * 3 * (1 + 1) ^ 2 + 2 * 3 : ℝ) * (3 / 1000) ^ 2 < 1 / 800 := by
  norm_num

/-- 第 569 行：$3.934+1/800+7/500<79/20$（$3.94925<3.95$）。 -/
theorem row_two_final_num : (3934 / 1000 : ℝ) + 1 / 800 + 7 / 500 < 79 / 20 := by
  norm_num

/-- 第 569 行「第二行上界为 $3.934+1/800+7/500<79/20$」：第二行驻点处 $\lvert F_{3/4}\rvert<79/20$（真值约 $3.931335$）。 -/
theorem row_two_abs_lt {s t : ℝ} (h : IsInteriorStationaryF s t) (hs : s ∈ Ioo (848 / 1000 : ℝ) (850 / 1000))
    (ht : t ∈ Ioo (1678 / 1000 : ℝ) (1683 / 1000)) :
    |fRho (3 / 4) s t| < 79 / 20 := by
  have hT := row_two_taylor h hs ht
  have hC := taylor_const_lt
  have hsum := row_two_centre_sum
  have e1 := abs_sEight_sub_le (849 / 1000)
  have e2 := abs_sEight_sub_le (1680 / 1000)
  have htr := trunc_bound_lt
  have hfin := row_two_final_num
  unfold fRho at hT ⊢
  rw [abs_le] at e1 e2
  rw [abs_le] at hT
  obtain ⟨hs1, hs2⟩ := hsum
  rw [abs_lt]
  constructor <;> nlinarith

/-! ### 第 571 行：四条边界

原文：「在 $s=0,\pi$ 上 $F_\rho=4(\Lambda_\rho(t)-2\Lambda(t))$；在 $t=0,\pi$ 上为同一函数的 $3/4$ 倍。令 $y=2\sin t$，内部驻点满足
$y^4=\delta+\rho y^2$，锐角解 $t=\arcsin(\frac12\sqrt{(\rho+\sqrt{\rho^2+4\delta})/2})$ 与 $0.472$ 相差不到 $1/1000$，且
$4(S_8(0.472)-2\Lambda(0.472))\in(-2.59,-2.56)$；邻域内一阶导数绝对值小于 $16$，连同截断误差得两类边界上 $|F_\rho|<27/10$。
四角点取值为 $0$。」 -/

/-- $\Lambda_\rho(0)=0$（每项含 $\sin0$）。 -/
theorem s7b_lobachevskyRho_zero (ρ : ℝ) : lobachevskyRho ρ 0 = 0 := by
  unfold lobachevskyRho
  simp

/-- $\Lambda_\rho(\pi)=0$（由 `lobachevskyRho_pi_sub` 取 $x=0$）。 -/
theorem s7b_lobachevskyRho_pi (ρ : ℝ) : lobachevskyRho ρ π = 0 := by
  have h := lobachevskyRho_pi_sub ρ 0
  rw [sub_zero, s7b_lobachevskyRho_zero, neg_zero] at h
  exact h

/-- 第 571 行：四条边上 $F_\rho$ 的表达式（$\Lambda_\rho(0)=\Lambda_\rho(\pi)=0$，$\Lambda(t+\pi)=\Lambda(t)$）。 -/
theorem fRho_edges (ρ x : ℝ) :
    fRho ρ 0 x = 4 * (lobachevskyRho ρ x - 2 * lobachevsky x) ∧
      fRho ρ π x = 4 * (lobachevskyRho ρ x - 2 * lobachevsky x) ∧
      fRho ρ x 0 = 3 / 4 * (4 * (lobachevskyRho ρ x - 2 * lobachevsky x)) ∧
      fRho ρ x π = 3 / 4 * (4 * (lobachevskyRho ρ x - 2 * lobachevsky x)) := by
  unfold fRho
  rw [zero_add, add_zero, add_comm π x, lobachevsky_add_pi, s7b_lobachevskyRho_zero, s7b_lobachevskyRho_pi,
    lobachevsky_zero, lobachevsky_pi]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- 第 571 行「四角点取值为 $0$」。 -/
theorem fRho_corners (ρ : ℝ) :
    fRho ρ 0 0 = 0 ∧ fRho ρ 0 π = 0 ∧ fRho ρ π 0 = 0 ∧ fRho ρ π π = 0 := by
  obtain ⟨h1, h2, -, -⟩ := fRho_edges ρ 0
  obtain ⟨h3, h4, -, -⟩ := fRho_edges ρ π
  rw [s7b_lobachevskyRho_zero, lobachevsky_zero] at h1 h2
  rw [s7b_lobachevskyRho_pi, lobachevsky_pi] at h3 h4
  refine ⟨by rw [h1]; ring, by rw [h3]; ring, by rw [h2]; ring, by rw [h4]; ring⟩

/-- 边界函数 $4(\Lambda_{3/4}(t)-2\Lambda(t))$ 的导数，前提 $\sin t\ne0$。 -/
theorem hasDerivAt_edge {t : ℝ} (ht : Real.sin t ≠ 0) :
    HasDerivAt (fun x => 4 * (lobachevskyRho (3 / 4) x - 2 * lobachevsky x))
      (4 * (-(1 / 2) * Real.log ((1 - 3 / 4) ^ 2 + 4 * (3 / 4) * Real.sin t ^ 2) +
        2 * Real.log |2 * Real.sin t|)) t := by
  have hR := hasDerivAt_lobachevskyRho (ρ := 3 / 4) (x := t) (by norm_num) (by norm_num)
  have hL := hasDerivAt_lobachevsky ht
  exact ((hR.sub (hL.const_mul 2)).const_mul 4).congr_deriv (by ring)

/-- 第 571 行：边界函数的内部驻点满足 $y^4=\delta+\rho y^2$，$y=2\sin t$。 -/
theorem edge_stationary_eq {t : ℝ} (ht : t ∈ Ioo 0 π)
    (h0 : -(1 / 2) * Real.log ((1 - 3 / 4) ^ 2 + 4 * (3 / 4) * Real.sin t ^ 2) +
      2 * Real.log |2 * Real.sin t| = 0) :
    (2 * Real.sin t) ^ 4 = (1 - 3 / 4) ^ 2 + 3 / 4 * (2 * Real.sin t) ^ 2 := by
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hA : 0 < (1 - 3 / 4 : ℝ) ^ 2 + 4 * (3 / 4) * Real.sin t ^ 2 := by positivity
  have hlog : Real.log ((1 - 3 / 4 : ℝ) ^ 2 + 4 * (3 / 4) * Real.sin t ^ 2) =
      Real.log (|2 * Real.sin t| ^ 4) := by
    rw [Real.log_pow]
    push_cast
    linarith
  have heq := Real.log_injOn_pos (Set.mem_Ioi.2 hA) (Set.mem_Ioi.2 (by positivity)) hlog
  rw [abs_of_pos (by positivity)] at heq
  linear_combination -heq

/-- 第 571 行：$(0,\pi)$ 内满足 $y^4=\delta+\rho y^2$ 的 $t$ 只有锐角解
$t_0=\arcsin(\frac12\sqrt{(\rho+\sqrt{\rho^2+4\delta})/2})$ 与它的补角。 -/
theorem edge_stationary_cases {t : ℝ} (ht : t ∈ Ioo 0 π)
    (h : (2 * Real.sin t) ^ 4 = (1 - 3 / 4) ^ 2 + 3 / 4 * (2 * Real.sin t) ^ 2) :
    t = Real.arcsin (1 / 2 * Real.sqrt ((3 / 4 + Real.sqrt ((3 / 4) ^ 2 + 4 * (1 - 3 / 4) ^ 2)) / 2)) ∨
      t = π - Real.arcsin (1 / 2 * Real.sqrt ((3 / 4 + Real.sqrt ((3 / 4) ^ 2 + 4 * (1 - 3 / 4) ^ 2)) / 2)) := by
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  set q := Real.sqrt ((3 / 4 : ℝ) ^ 2 + 4 * (1 - 3 / 4) ^ 2) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = (3 / 4) ^ 2 + 4 * (1 - 3 / 4) ^ 2 := Real.sq_sqrt (by positivity)
  -- $y^2$ 是 $z^2-\frac34z-\frac1{16}$ 的正根
  have hy2 : (2 * Real.sin t) ^ 2 = (3 / 4 + q) / 2 := by
    have hfac : ((2 * Real.sin t) ^ 2 - (3 / 4 + q) / 2) * ((2 * Real.sin t) ^ 2 - (3 / 4 - q) / 2) = 0 := by
      linear_combination h - (1 / 4) * hq2
    rcases mul_eq_zero.1 hfac with h1 | h1
    · linarith
    · nlinarith [sq_nonneg (2 * Real.sin t)]
  have hsin : Real.sin t = 1 / 2 * Real.sqrt ((3 / 4 + q) / 2) := by
    rw [← hy2, Real.sqrt_sq (by positivity)]
    ring
  rw [← hsin]
  rcases le_or_gt t (π / 2) with hle | hgt
  · left
    rw [Real.arcsin_sin (by linarith [ht.1, Real.pi_pos]) hle]
  · right
    rw [← Real.sin_pi_sub, Real.arcsin_sin (by linarith [ht.2]) (by linarith)]
    ring

/-- 边界锐角驻点的正弦值 $\frac12\sqrt{(\rho+\sqrt{\rho^2+4\delta})/2}\approx0.4543385$ 的区间。 -/
theorem s7b_edge_const_bounds :
    45433 / 100000 < 1 / 2 * Real.sqrt ((3 / 4 + Real.sqrt ((3 / 4) ^ 2 + 4 * (1 - 3 / 4) ^ 2)) / 2) ∧
      1 / 2 * Real.sqrt ((3 / 4 + Real.sqrt ((3 / 4) ^ 2 + 4 * (1 - 3 / 4) ^ 2)) / 2) < 45434 / 100000 := by
  have hq := s7b_sqrt_mem (x := (3 / 4) ^ 2 + 4 * (1 - 3 / 4) ^ 2) (lo := 9013878 / 10000000)
    (hi := 9013879 / 10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  set q := Real.sqrt ((3 / 4 : ℝ) ^ 2 + 4 * (1 - 3 / 4) ^ 2) with hqdef
  obtain ⟨hq1, hq2⟩ := hq
  have hr := s7b_sqrt_mem (x := (3 / 4 + q) / 2)
    (lo := 90866 / 100000) (hi := 90868 / 100000) (by norm_num) (by norm_num)
    (by norm_num; linarith) (by norm_num; linarith)
  constructor <;> linarith [hr.1, hr.2]

/-- 第 571 行：锐角解与 $0.472$ 相差不到 $1/1000$（真值约 $0.471630$）。 -/
theorem edge_acute_close :
    |Real.arcsin (1 / 2 * Real.sqrt ((3 / 4 + Real.sqrt ((3 / 4) ^ 2 + 4 * (1 - 3 / 4) ^ 2)) / 2)) - 472 / 1000| <
      1 / 1000 := by
  obtain ⟨hc1, hc2⟩ := s7b_edge_const_bounds
  set c := 1 / 2 * Real.sqrt ((3 / 4 + Real.sqrt ((3 / 4) ^ 2 + 4 * (1 - 3 / 4) ^ 2)) / 2) with hc
  have h1 := (s7a_sin_cos_taylor (q := 471 / 1000) (by rw [abs_le]; norm_num)).1
  have h2 := (s7a_sin_cos_taylor (q := 473 / 1000) (by rw [abs_le]; norm_num)).1
  rw [abs_le] at h1 h2
  norm_num at h1 h2
  have hlo : Real.sin (471 / 1000) < c := by linarith [h1.2]
  have hhi : c < Real.sin (473 / 1000) := by linarith [h2.1]
  have hpi := s5a_pi_gt
  have a1 := Real.arcsin_lt_arcsin (by linarith [Real.neg_one_le_sin (471 / 1000)]) hlo (by linarith)
  have a2 := Real.arcsin_lt_arcsin (by linarith) hhi (Real.sin_le_one _)
  rw [Real.arcsin_sin (by linarith) (by linarith)] at a1 a2
  rw [abs_lt]
  constructor <;> linarith

/-- 见证：锐角解满足驻点方程 $y^4=\delta+\rho y^2$（`edge_stationary_cases` 的前提可满足）。 -/
theorem edge_acute_stationary :
    (2 * Real.sin (Real.arcsin (1 / 2 * Real.sqrt ((3 / 4 + Real.sqrt ((3 / 4) ^ 2 + 4 * (1 - 3 / 4) ^ 2)) / 2)))) ^ 4 =
      (1 - 3 / 4) ^ 2 + 3 / 4 *
        (2 * Real.sin (Real.arcsin (1 / 2 * Real.sqrt ((3 / 4 + Real.sqrt ((3 / 4) ^ 2 + 4 * (1 - 3 / 4) ^ 2)) / 2)))) ^ 2 := by
  obtain ⟨hc1, hc2⟩ := s7b_edge_const_bounds
  rw [Real.sin_arcsin (by linarith) (by linarith)]
  set q := Real.sqrt ((3 / 4 : ℝ) ^ 2 + 4 * (1 - 3 / 4) ^ 2) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = (3 / 4) ^ 2 + 4 * (1 - 3 / 4) ^ 2 := Real.sq_sqrt (by positivity)
  have hr : Real.sqrt ((3 / 4 + q) / 2) ^ 2 = (3 / 4 + q) / 2 := Real.sq_sqrt (by positivity)
  have e : (2 * (1 / 2 * Real.sqrt ((3 / 4 + q) / 2))) ^ 2 = (3 / 4 + q) / 2 := by
    rw [show (2 * (1 / 2 * Real.sqrt ((3 / 4 + q) / 2))) ^ 2 = Real.sqrt ((3 / 4 + q) / 2) ^ 2 by ring, hr]
  rw [show (2 * (1 / 2 * Real.sqrt ((3 / 4 + q) / 2))) ^ 4 =
    ((2 * (1 / 2 * Real.sqrt ((3 / 4 + q) / 2))) ^ 2) ^ 2 by ring, e]
  linear_combination (1 / 4) * hq2

/-- $S_8(0.472)$ 的窄区间（真值约 $0.3668024$）。 -/
theorem s7b_sEight_0472 :
    (3667923 / 10000000 : ℝ) < sEight (472 / 1000) ∧ sEight (472 / 1000) < 3668123 / 10000000 := by
  have ha := s5a_pi_gt
  have hb := s5a_pi_lt
  unfold sEight
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 := s7a_sin_approx (a := 2 * (((0 : ℕ) : ℝ) + 1) * (472 / 1000)) (u0 := (-250718531 / 400000000 : ℝ))
      (d := (1 / 400000000 : ℝ)) 1 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h1 := s7a_sin_approx (a := 2 * (((1 : ℕ) : ℝ) + 1) * (472 / 1000)) (u0 := (126881469 / 400000000 : ℝ))
      (d := (1 / 400000000 : ℝ)) 1 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h2 := s7a_sin_approx (a := 2 * (((2 : ℕ) : ℝ) + 1) * (472 / 1000)) (u0 := (-61918531 / 200000000 : ℝ))
      (d := (1 / 200000000 : ℝ)) 2 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h3 := s7a_sin_approx (a := 2 * (((3 : ℕ) : ℝ) + 1) * (472 / 1000)) (u0 := (126881469 / 200000000 : ℝ))
      (d := (1 / 200000000 : ℝ)) 2 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h4 := s7a_sin_approx (a := 2 * (((4 : ℕ) : ℝ) + 1) * (472 / 1000)) (u0 := (3044407 / 400000000 : ℝ))
      (d := (3 / 400000000 : ℝ)) 3 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h5 := s7a_sin_approx (a := 2 * (((5 : ℕ) : ℝ) + 1) * (472 / 1000)) (u0 := (-61918531 / 100000000 : ℝ))
      (d := (1 / 100000000 : ℝ)) 4 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h6 := s7a_sin_approx (a := 2 * (((6 : ℕ) : ℝ) + 1) * (472 / 1000)) (u0 := (32481469 / 100000000 : ℝ))
      (d := (1 / 100000000 : ℝ)) 4 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h7 := s7a_sin_approx (a := 2 * (((7 : ℕ) : ℝ) + 1) * (472 / 1000)) (u0 := (-24158531 / 80000000 : ℝ))
      (d := (1 / 80000000 : ℝ)) 5 (by rw [abs_le]; norm_num)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  rw [abs_le] at h0 h1 h2 h3 h4 h5 h6 h7
  constructor <;> linarith

/-- $\Lambda(0.472)$ 的区间（真值约 $0.505069$）。 -/
theorem s7b_lobachevsky_0472 :
    (5050 / 10000 : ℝ) < lobachevsky (472 / 1000) ∧ lobachevsky (472 / 1000) < 5052 / 10000 := by
  have ha := s5a_pi_gt
  have hθ0 : (0 : ℝ) < 472 / 1000 := by norm_num
  have hlow := lobPartial_le_lobachevsky 9 hθ0 (by linarith)
  have hup := lobachevsky_le_lobPartial_add 9 hθ0 (by linarith)
  have hR := s5c_rem_le 9 hθ0.le
  rw [s5c_lobPartial_nine] at hlow hup
  have h1 := s5a_series_le_log (y := (2 * (472 / 1000) : ℝ)) 6 (by norm_num [abs_lt])
  have h2 := s5a_log_le_series (y := (2 * (472 / 1000) : ℝ)) 6 (by norm_num [abs_lt])
  rw [abs_of_pos (by norm_num)] at h1 h2
  norm_num [Finset.sum_range_succ] at h1 h2
  norm_num at hR hlow hup ⊢
  constructor <;> linarith

/-- 第 571 行：$4(S_8(0.472)-2\Lambda(0.472))\in(-2.59,-2.56)$（真值约 $-2.573344$）。 -/
theorem edge_value_at_rational : 4 * (sEight (472 / 1000) - 2 * lobachevsky (472 / 1000)) ∈ Ioo (-259 / 100 : ℝ) (-256 / 100) := by
  have h1 := s7b_sEight_0472
  have h2 := s7b_lobachevsky_0472
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- 第 571 行「邻域内一阶导数绝对值小于 $16$」：$\lvert t-0.472\rvert<1/1000$ 时边界函数的导数绝对值小于 $16$。 -/
theorem edge_deriv_lt {t : ℝ} (ht : |t - 472 / 1000| < 1 / 1000) :
    abs (4 * (-(1 / 2) * Real.log ((1 - 3 / 4) ^ 2 + 4 * (3 / 4) * Real.sin t ^ 2) +
        2 * Real.log |2 * Real.sin t|)) < 16 := by
  rw [abs_lt] at ht
  have hd := abs_deriv_lobachevskyRho_le t
  have h4 := log_four_lt
  have hlo := Real.sin_gt_sub_cube (x := t) (by linarith)
  have hhi := Real.sin_lt (x := t) (by linarith)
  have ht3 : t ^ 3 < (473 / 1000) ^ 3 := pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
  have hpos : 0 < 2 * Real.sin t := by nlinarith
  have he := Real.exp_one_gt_d9
  have hen1 : Real.exp (-1) < 2 / 5 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  have hL1 : Real.log |2 * Real.sin t| < 0 := by
    rw [abs_of_pos hpos]
    exact Real.log_neg hpos (by linarith)
  have hL2 : -1 < Real.log |2 * Real.sin t| := by
    rw [abs_of_pos hpos, Real.lt_log_iff_exp_lt hpos]
    nlinarith
  rw [abs_le] at hd
  rw [abs_lt]
  constructor <;> linarith

/-- 第 571 行：锐角驻点处边界函数的绝对值小于 $27/10$（$2.59+16/1000+4/500<2.7$）。 -/
theorem edge_value_lt {t : ℝ} (ht : |t - 472 / 1000| < 1 / 1000) :
    |4 * (lobachevskyRho (3 / 4) t - 2 * lobachevsky t)| < 27 / 10 := by
  have hmem : ∀ x ∈ uIcc (472 / 1000 : ℝ) t, |x - 472 / 1000| < 1 / 1000 := by
    intro x hx
    rw [abs_lt] at ht ⊢
    rw [Set.mem_uIcc] at hx
    rcases hx with hx | hx <;> constructor <;> linarith [hx.1, hx.2]
  have m := s5n2_abs_sub_le (g := fun x => 4 * (lobachevskyRho (3 / 4) x - 2 * lobachevsky x))
    (g' := fun x => 4 * (-(1 / 2) * Real.log ((1 - 3 / 4) ^ 2 + 4 * (3 / 4) * Real.sin x ^ 2) +
        2 * Real.log |2 * Real.sin x|)) (x₀ := 472 / 1000) (x₁ := t) (K := 16)
    (fun x hx => hasDerivAt_edge (by
      have h := hmem x hx
      rw [abs_lt] at h
      exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [s5a_pi_gt])).ne'))
    (fun x hx => (edge_deriv_lt (hmem x hx)).le)
  have hv := edge_value_at_rational
  have e := abs_sEight_sub_le (472 / 1000)
  have htr := trunc_bound_lt
  rw [abs_le] at e m
  have htd : |t - 472 / 1000| ≤ 1 / 1000 := ht.le
  obtain ⟨hv1, hv2⟩ := hv
  rw [abs_lt]
  constructor <;> nlinarith [abs_nonneg (t - 472 / 1000)]

/-- 第 571 行「两类边界上 $|F_\rho|<27/10$」（真值最大约 $2.5727$）。 -/
theorem fRho_edges_lt {x : ℝ} (hx : x ∈ Icc 0 π) :
    |fRho (3 / 4) 0 x| < 27 / 10 ∧ |fRho (3 / 4) π x| < 27 / 10 ∧
      |fRho (3 / 4) x 0| < 27 / 10 ∧ |fRho (3 / 4) x π| < 27 / 10 := by
  sorry

/-! ### 引理 7.1 的组装 -/

/-- 常规补全：$F_{3/4}$ 在紧集 $[0,\pi]^2$ 上取到最大值。 -/
theorem exists_isMaxOn_fRho :
    ∃ s ∈ Icc 0 π, ∃ t ∈ Icc 0 π, ∀ s' ∈ Icc 0 π, ∀ t' ∈ Icc 0 π, fRho (3 / 4) s' t' ≤ fRho (3 / 4) s t := by
  sorry

/-- 引理 7.1 证明的骨架：最大点在边界上，或是内部驻点（直线 $s+t=\pi$ 由 `not_isLocalMax_fRho` 排除）。 -/
theorem isMaxOn_fRho_cases {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π)
    (hmax : ∀ s' ∈ Icc 0 π, ∀ t' ∈ Icc 0 π, fRho (3 / 4) s' t' ≤ fRho (3 / 4) s t) :
    s = 0 ∨ s = π ∨ t = 0 ∨ t = π ∨ IsInteriorStationaryF s t := by
  sorry

/-- 内部驻点处 $\lvert F_{3/4}\rvert<79/20$：$s+t<\pi$ 时由表的两行，$s+t>\pi$ 时由补角对称归到前者。 -/
theorem stationary_abs_fRho_lt {s t : ℝ} (h : IsInteriorStationaryF s t) : |fRho (3 / 4) s t| < 79 / 20 := by
  sorry

/-- **引理 7.1**（第 518 行）：$\rho=3/4$ 时，对所有 $s,t\in[0,\pi]$ 有 $\lvert F_\rho(s,t)\rvert<79/20$。
数值上最大约 $3.931335$，在 $(0.8486,1.6802)$ 处取得。 -/
theorem lemma_7_1 {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π) : |fRho (3 / 4) s t| < 79 / 20 := by
  sorry

end LinearVolumeBound
