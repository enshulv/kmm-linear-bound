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
说明驻点前提可满足。

求值方法：$S_8$ 的正弦先减去 $\pi$ 的整数倍归约到 $[-\pi/2,\pi/2]$，再用十五次正弦 Taylor 多项式（`s7a_sin_reduce_taylor15`，
原稿第 561 行）；定位驻角时的余弦用 `s7a_sin_approx` 与 `s7a_sin_cos_taylor`；第 571 行定位边界锐角解用九次正弦 Taylor（`s7a_sin_cos_taylor` 的正弦部分）；$\Lambda$ 用
`LobachevskyEval.lean` 的展开式的部分和与余项界。定位时先由 $R(w)=0$ 与根的唯一性把 $w$ 夹窄（第一行用
`rFn_bracket_row_one`，第二行夹到 $(1.3234,1.3235)$），再对余弦定理的化简式做区间运算。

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
  have h0 := s7a_sin_reduce_taylor15 (a := 2 * (((0 : ℕ) : ℝ) + 1) * (849 / 1000))
      (u0 := (-288718531 / 200000000 : ℝ)) (d := (1 / 200000000 : ℝ)) 1
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h1 := s7a_sin_reduce_taylor15 (a := 2 * (((1 : ℕ) : ℝ) + 1) * (849 / 1000))
      (u0 := (50881469 / 200000000 : ℝ)) (d := (1 / 200000000 : ℝ)) 1
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h2 := s7a_sin_reduce_taylor15 (a := 2 * (((2 : ℕ) : ℝ) + 1) * (849 / 1000))
      (u0 := (-118918531 / 100000000 : ℝ)) (d := (1 / 100000000 : ℝ)) 2
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h3 := s7a_sin_reduce_taylor15 (a := 2 * (((3 : ℕ) : ℝ) + 1) * (849 / 1000))
      (u0 := (50881469 / 100000000 : ℝ)) (d := (1 / 100000000 : ℝ)) 2
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h4 := s7a_sin_reduce_taylor15 (a := 2 * (((4 : ℕ) : ℝ) + 1) * (849 / 1000))
      (u0 := (-186955593 / 200000000 : ℝ)) (d := (3 / 200000000 : ℝ)) 3
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h5 := s7a_sin_reduce_taylor15 (a := 2 * (((5 : ℕ) : ℝ) + 1) * (849 / 1000))
      (u0 := (152644407 / 200000000 : ℝ)) (d := (3 / 200000000 : ℝ)) 3
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h6 := s7a_sin_reduce_taylor15 (a := 2 * (((6 : ℕ) : ℝ) + 1) * (849 / 1000))
      (u0 := (-34018531 / 50000000 : ℝ)) (d := (1 / 50000000 : ℝ)) 4
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h7 := s7a_sin_reduce_taylor15 (a := 2 * (((7 : ℕ) : ℝ) + 1) * (849 / 1000))
      (u0 := (50881469 / 50000000 : ℝ)) (d := (1 / 50000000 : ℝ)) 4
      (by rw [abs_le]; constructor <;> linarith)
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

/-- `bPlus`、`bMinus` 里的 $\sqrt{w^2-4\rho\delta/w}$ 在 $w\in(w_l,w_h)$ 时的区间（被开方数随 $w$ 递增）。 -/
theorem s7b_sqrt_disc_mem {w wl wh Sl Sh : ℝ} (hl : 0 < wl) (h1 : wl < w) (h2 : w < wh) (hSl : 0 ≤ Sl)
    (hSh : 0 < Sh) (e1 : Sl ^ 2 ≤ wl ^ 2 - 4 * (3 / 4) * (1 / 16) / wl)
    (e2 : wh ^ 2 - 4 * (3 / 4) * (1 / 16) / wh ≤ Sh ^ 2) :
    Sl < Real.sqrt (w ^ 2 - 4 * (3 / 4) * (1 / 16) / w) ∧ Real.sqrt (w ^ 2 - 4 * (3 / 4) * (1 / 16) / w) < Sh := by
  have hw : 0 < w := by linarith
  have q1 : wl ^ 2 < w ^ 2 := by nlinarith
  have q2 : w ^ 2 < wh ^ 2 := by nlinarith
  have q3 : 4 * (3 / 4) * (1 / 16) / w < 4 * (3 / 4) * (1 / 16) / wl := div_lt_div_of_pos_left (by norm_num) hl h1
  have q4 : 4 * (3 / 4) * (1 / 16) / wh < 4 * (3 / 4) * (1 / 16) / w := div_lt_div_of_pos_left (by norm_num) hw h2
  exact s7b_sqrt_mem hSl hSh (by linarith) (by linarith)

/-- `bPlus` 写成乘法形式。 -/
theorem s7b_bPlus_eq (w : ℝ) : bPlus w = 2 / 3 * (w + Real.sqrt (w ^ 2 - 4 * (3 / 4) * (1 / 16) / w)) := by
  unfold bPlus
  ring

/-- `bMinus` 写成乘法形式。 -/
theorem s7b_bMinus_eq (w : ℝ) : bMinus w = 2 / 3 * (w - Real.sqrt (w ^ 2 - 4 * (3 / 4) * (1 / 16) / w)) := by
  unfold bMinus
  ring

/-- $w>0.9$ 时 $w^3\ge3/16$。 -/
theorem s7b_cube_ge {w : ℝ} (hw : 9 / 10 < w) : 3 / 16 ≤ w ^ 3 := by
  have : (9 / 10 : ℝ) ^ 3 ≤ w ^ 3 := pow_le_pow_left₀ (by norm_num) hw.le 3
  linarith [show (3 / 16 : ℝ) ≤ (9 / 10) ^ 3 by norm_num]

/-- 表第一行「剔除分支的 $P$ 值区间 $(2,3)$」：$w\in(0.923,0.924)$ 时把 $b_+$ 代回 $P$ 得 $2<P<3$（真值约 $2.133$ 至
$2.139$）。 -/
theorem heronP_bPlus_row_one {w : ℝ} (hw : w ∈ Ioo (923 / 1000 : ℝ) (924 / 1000)) :
    heronP ((w ^ 2 - 1 / 16) / (3 / 4)) (w * bPlus w ^ 2) w ∈ Ioo (2 : ℝ) 3 := by
  obtain ⟨hw1, hw2⟩ := hw
  have hw0 : 0 < w := by linarith
  have hQ : quadQ w (bPlus w) = 0 := (quadQ_eq_zero_iff hw0 (s7b_cube_ge (by linarith))).2 (Or.inl rfl)
  rw [heronP_reduce, hQ, mul_zero, zero_add]
  obtain ⟨hS1, hS2⟩ := s7b_sqrt_disc_mem (Sl := 805473 / 1000000) (Sh := 201689 / 250000) (by norm_num) hw1 hw2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb := s7b_bPlus_eq w
  have hb1 : 11523 / 10000 < bPlus w := by linarith
  have hb2 : bPlus w < 11539 / 10000 := by linarith
  have h3 : (923 / 1000 : ℝ) ^ 3 < w ^ 3 := pow_lt_pow_left₀ hw1 (by norm_num) (by norm_num)
  have h3' : w ^ 3 < (924 / 1000 : ℝ) ^ 3 := pow_lt_pow_left₀ hw2 (by linarith) (by norm_num)
  have h4 : (923 / 1000 : ℝ) ^ 4 < w ^ 4 := pow_lt_pow_left₀ hw1 (by norm_num) (by norm_num)
  have h4' : w ^ 4 < (924 / 1000 : ℝ) ^ 4 := pow_lt_pow_left₀ hw2 (by linarith) (by norm_num)
  have h5 : (923 / 1000 : ℝ) ^ 5 < w ^ 5 := pow_lt_pow_left₀ hw1 (by norm_num) (by norm_num)
  have h5' : w ^ 5 < (924 / 1000 : ℝ) ^ 5 := pow_lt_pow_left₀ hw2 (by linarith) (by norm_num)
  have h2 : (923 / 1000 : ℝ) ^ 2 < w ^ 2 := pow_lt_pow_left₀ hw1 (by norm_num) (by norm_num)
  have h2' : w ^ 2 < (924 / 1000 : ℝ) ^ 2 := pow_lt_pow_left₀ hw2 (by linarith) (by norm_num)
  have hp1 : 197 / 100 < p1Fn w ∧ p1Fn w < 201 / 100 := by
    unfold p1Fn
    norm_num at h3 h3' h4 h4' h5 h5'
    constructor <;> linarith
  have hp0 : -164 / 1000 < p0Fn w ∧ p0Fn w < -148 / 1000 := by
    unfold p0Fn
    norm_num at h2 h2' h3 h3' h4 h4'
    constructor <;> linarith
  obtain ⟨hp1l, hp1h⟩ := hp1
  obtain ⟨hp0l, hp0h⟩ := hp0
  constructor <;> nlinarith [mul_lt_mul'' hp1l hb1 (by norm_num) (by norm_num),
    mul_lt_mul'' hp1h hb2 (by linarith) (by linarith)]

/-- 表第二行「剔除分支的 $P$ 值区间 $(-1,-0.7)$」：$w\in(1.323,1.324)$ 时把 $b_-$ 代回 $P$（真值约 $-0.858$ 至 $-0.852$）。 -/
theorem heronP_bMinus_row_two {w : ℝ} (hw : w ∈ Ioo (1323 / 1000 : ℝ) (1324 / 1000)) :
    heronP ((w ^ 2 - 1 / 16) / (3 / 4)) (w * bMinus w ^ 2) w ∈ Ioo (-1 : ℝ) (-7 / 10) := by
  obtain ⟨hw1, hw2⟩ := hw
  have hw0 : 0 < w := by linarith
  have hQ : quadQ w (bMinus w) = 0 := (quadQ_eq_zero_iff hw0 (s7b_cube_ge (by linarith))).2 (Or.inr rfl)
  rw [heronP_reduce, hQ, mul_zero, zero_add]
  obtain ⟨hS1, hS2⟩ := s7b_sqrt_disc_mem (Sl := 317077 / 250000) (Sh := 634697 / 500000) (by norm_num) hw1 hw2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb := s7b_bMinus_eq w
  have hb1 : 357 / 10000 < bMinus w := by linarith
  have hb2 : bMinus w < 372 / 10000 := by linarith
  have h3 : (1323 / 1000 : ℝ) ^ 3 < w ^ 3 := pow_lt_pow_left₀ hw1 (by norm_num) (by norm_num)
  have h3' : w ^ 3 < (1324 / 1000 : ℝ) ^ 3 := pow_lt_pow_left₀ hw2 (by linarith) (by norm_num)
  have h4 : (1323 / 1000 : ℝ) ^ 4 < w ^ 4 := pow_lt_pow_left₀ hw1 (by norm_num) (by norm_num)
  have h4' : w ^ 4 < (1324 / 1000 : ℝ) ^ 4 := pow_lt_pow_left₀ hw2 (by linarith) (by norm_num)
  have h5 : (1323 / 1000 : ℝ) ^ 5 < w ^ 5 := pow_lt_pow_left₀ hw1 (by norm_num) (by norm_num)
  have h5' : w ^ 5 < (1324 / 1000 : ℝ) ^ 5 := pow_lt_pow_left₀ hw2 (by linarith) (by norm_num)
  have h2 : (1323 / 1000 : ℝ) ^ 2 < w ^ 2 := pow_lt_pow_left₀ hw1 (by norm_num) (by norm_num)
  have h2' : w ^ 2 < (1324 / 1000 : ℝ) ^ 2 := pow_lt_pow_left₀ hw2 (by linarith) (by norm_num)
  have hp1 : 44 / 100 < p1Fn w ∧ p1Fn w < 57 / 100 := by
    unfold p1Fn
    norm_num at h3 h3' h4 h4' h5 h5'
    constructor <;> linarith
  have hp0 : -90 / 100 < p0Fn w ∧ p0Fn w < -85 / 100 := by
    unfold p0Fn
    norm_num at h2 h2' h3 h3' h4 h4'
    constructor <;> linarith
  obtain ⟨hp1l, hp1h⟩ := hp1
  obtain ⟨hp0l, hp0h⟩ := hp0
  constructor <;> nlinarith [mul_lt_mul'' hp1l hb1 (by norm_num) (by norm_num),
    mul_lt_mul'' hp1h hb2 (by linarith) (by linarith)]

/-- 表第一行「保留分支 $b_-$」：$s+t<\pi$ 的驻点若 $w\in(0.923,0.924)$，则 $b=b_-(w)$。 -/
theorem stationary_row_one_branch {s t : ℝ} (h : IsInteriorStationaryF s t) (hlt : s + t < π)
    (hw : wSt s t ∈ Ioo (923 / 1000 : ℝ) (924 / 1000)) : bSt s t = bMinus (wSt s t) := by
  have hsin := s7a_sin_add_ne_zero h
  have hU := stationary_U_eq h
  have hQ := stationary_quadQ h
  have hV := four_sin_sq_eq_wSt_mul_bSt_sq hsin
  have hw0 : 0 < wSt s t := by linarith [hw.1]
  rcases (quadQ_eq_zero_iff hw0 (s7b_cube_ge (by linarith [hw.1]))).1 hQ with hb | hb
  · -- 增根 $b_+$：代回 $P$ 得 $P\in(2,3)$，与 Heron 式 $P=0$ 矛盾
    obtain ⟨hs, ht, -, -, -⟩ := h
    have hP := heronP_sin_eq_zero hs.1 ht.1 hlt
    rw [hU, hV, hb] at hP
    have hbad := heronP_bPlus_row_one hw
    rw [hP] at hbad
    norm_num at hbad
  · exact hb

/-- 表第二行「保留分支 $b_+$」。 -/
theorem stationary_row_two_branch {s t : ℝ} (h : IsInteriorStationaryF s t) (hlt : s + t < π)
    (hw : wSt s t ∈ Ioo (1323 / 1000 : ℝ) (1324 / 1000)) : bSt s t = bPlus (wSt s t) := by
  have hsin := s7a_sin_add_ne_zero h
  have hU := stationary_U_eq h
  have hQ := stationary_quadQ h
  have hV := four_sin_sq_eq_wSt_mul_bSt_sq hsin
  have hw0 : 0 < wSt s t := by linarith [hw.1]
  rcases (quadQ_eq_zero_iff hw0 (s7b_cube_ge (by linarith [hw.1]))).1 hQ with hb | hb
  · exact hb
  · -- 增根 $b_-$：代回 $P$ 得 $P\in(-1,-0.7)$，与 Heron 式 $P=0$ 矛盾
    obtain ⟨hs, ht, -, -, -⟩ := h
    have hP := heronP_sin_eq_zero hs.1 ht.1 hlt
    rw [hU, hV, hb] at hP
    have hbad := heronP_bMinus_row_two hw
    rw [hP] at hbad
    norm_num at hbad

/-- 第 552 行表第一行「把根夹窄」所需的数值：$R(0.92314)>0>R(0.92316)$，$R$ 在两端点之间有根。原稿没有写这一步的计算过程。 -/
theorem rFn_bracket_row_one : 0 < rFn (92314 / 100000) ∧ rFn (92316 / 100000) < 0 := by
  simp only [s7a_rFn_eq]
  norm_num

/-- 第 545 行余弦定理在驻点处的化简：代入 $U=(w^2-\delta)/\rho$、$V=wb^2$、$Q=0$ 后
$2b\cos s=\frac43w(b-1)+1$，$2\sqrt{Uw}\cos t=w(\frac43w(1-b)+1)$。 -/
theorem s7b_cos_identities {s t : ℝ} (h : IsInteriorStationaryF s t) (hlt : s + t < π) :
    Real.cos s * (2 * bSt s t) = 4 / 3 * wSt s t * (bSt s t - 1) + 1 ∧
      Real.cos t * (2 * Real.sqrt ((wSt s t ^ 2 - 1 / 16) / (3 / 4) * wSt s t)) =
        wSt s t * (4 / 3 * wSt s t * (1 - bSt s t) + 1) := by
  have hsin := s7a_sin_add_ne_zero h
  have hU := stationary_U_eq h
  have hQ := stationary_quadQ h
  have hV := four_sin_sq_eq_wSt_mul_bSt_sq hsin
  obtain ⟨hs, ht, -, -, -⟩ := h
  have hss : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2
  have hst : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hw : 0 < wSt s t := by
    unfold wSt
    positivity
  have hb : 0 < bSt s t := by
    unfold bSt
    exact div_pos (by positivity) (Real.sqrt_pos.2 hw)
  have hUpos : 0 < (wSt s t ^ 2 - 1 / 16) / (3 / 4) := by
    rw [← hU]
    positivity
  obtain ⟨hc1, hc2⟩ := cos_eq_law_of_cosines hs.1 ht.1 hlt
  rw [hU, hV] at hc1 hc2
  unfold quadQ at hQ
  have hsq : Real.sqrt (wSt s t * bSt s t ^ 2 * wSt s t) = wSt s t * bSt s t := by
    rw [show wSt s t * bSt s t ^ 2 * wSt s t = (wSt s t * bSt s t) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  rw [hsq] at hc1
  have hr : 0 < Real.sqrt ((wSt s t ^ 2 - 1 / 16) / (3 / 4) * wSt s t) := Real.sqrt_pos.2 (by positivity)
  constructor
  · have e : Real.cos s * (2 * (wSt s t * bSt s t)) =
        wSt s t * bSt s t ^ 2 + wSt s t - (wSt s t ^ 2 - 1 / 16) / (3 / 4) := by
      rw [hc1, div_mul_cancel₀ _ (by positivity)]
    refine mul_left_cancel₀ hw.ne' ?_
    linear_combination e + (4 / 3) * hQ
  · have e : Real.cos t * (2 * Real.sqrt ((wSt s t ^ 2 - 1 / 16) / (3 / 4) * wSt s t)) =
        (wSt s t ^ 2 - 1 / 16) / (3 / 4) + wSt s t - wSt s t * bSt s t ^ 2 := by
      rw [hc2, div_mul_cancel₀ _ (by positivity)]
    linear_combination e - (4 / 3) * hQ

/-- 由 $\cos$ 在 $[0,\pi]$ 上严格递减，从余弦值的大小比较角的大小。 -/
theorem s7b_lt_of_cos_lt {x a : ℝ} (hx : x ∈ Icc 0 π) (ha : a ∈ Icc 0 π) (h : Real.cos x < Real.cos a) :
    a < x := by
  by_contra hle
  exact absurd h (not_lt.2 (Real.cos_le_cos_of_nonneg_of_le_pi hx.1 ha.2 (not_lt.1 hle)))

/-- 表第一行定位用到的四个余弦值：$\cos2.600>-0.856895$、$\cos2.606<-0.85996$、$\cos0.035>0.999387$、
$\cos0.041<0.99916$。 -/
theorem s7b_cos_row_one :
    -856895 / 1000000 < Real.cos (2600 / 1000) ∧ Real.cos (2606 / 1000) < -85996 / 100000 ∧
      999387 / 1000000 < Real.cos (35 / 1000) ∧ Real.cos (41 / 1000) < 99916 / 100000 := by
  have ha := s5a_pi_gt
  have hb := s5a_pi_lt
  have c1 := s7a_sin_approx (a := 2600 / 1000 + π / 2) (u0 := (-108318531 / 200000000 : ℝ))
    (d := (1 / 100000000 : ℝ)) 3 (by rw [abs_le]; norm_num)
    (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have c2 := s7a_sin_approx (a := 2606 / 1000 + π / 2) (u0 := (-107118531 / 200000000 : ℝ))
    (d := (1 / 100000000 : ℝ)) 3 (by rw [abs_le]; norm_num)
    (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have c3 := (s7a_sin_cos_taylor (q := 35 / 1000) (by rw [abs_le]; norm_num)).2
  have c4 := (s7a_sin_cos_taylor (q := 41 / 1000) (by rw [abs_le]; norm_num)).2
  rw [Real.sin_add_pi_div_two] at c1 c2
  norm_num at c1 c2 c3 c4 ⊢
  rw [abs_le] at c1 c2 c3 c4
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- 表第一行的区间运算：$w\in(0.92314,0.92316)$、$b\in(0.078307,0.078339)$、$r\in(0.985894,0.98593)$ 时，满足
$2bX=\frac43w(b-1)+1$、$2rY=w(\frac43w(1-b)+1)$ 的 $X,Y$ 落在 $(-0.85996,-0.856895)$、$(0.99916,0.999387)$ 内。 -/
theorem s7b_row_one_interval {w b r X Y : ℝ} (hw1 : 92314 / 100000 < w) (hw2 : w < 92316 / 100000)
    (hb1 : 78307 / 1000000 < b) (hb2 : b < 78339 / 1000000) (hr1 : 985894 / 1000000 < r) (hr2 : r < 985930 / 1000000)
    (hX : X * (2 * b) = 4 / 3 * w * (b - 1) + 1) (hY : Y * (2 * r) = w * (4 / 3 * w * (1 - b) + 1)) :
    X < -856895 / 1000000 ∧ -85996 / 100000 < X ∧ Y < 999387 / 1000000 ∧ 99916 / 100000 < Y := by
  have hw0 : 0 < w := by linarith
  have q2 : (92314 / 100000 : ℝ) ^ 2 < w ^ 2 := pow_lt_pow_left₀ hw1 (by norm_num) (by norm_num)
  have q2' : w ^ 2 < (92316 / 100000 : ℝ) ^ 2 := pow_lt_pow_left₀ hw2 hw0.le (by norm_num)
  have m1 : 92314 / 100000 * (1 - 78339 / 1000000) < w * (1 - b) :=
    mul_lt_mul'' hw1 (by linarith) (by norm_num) (by norm_num)
  have m2 : w * (1 - b) < 92316 / 100000 * (1 - 78307 / 1000000) :=
    mul_lt_mul'' hw2 (by linarith) hw0.le (by linarith)
  have m3 : (92314 / 100000) ^ 2 * (1 - 78339 / 1000000) < w ^ 2 * (1 - b) :=
    mul_lt_mul'' q2 (by linarith) (by norm_num) (by norm_num)
  have m4 : w ^ 2 * (1 - b) < (92316 / 100000) ^ 2 * (1 - 78307 / 1000000) :=
    mul_lt_mul'' q2' (by linarith) (by positivity) (by linarith)
  have hX' : X * (2 * b) = 1 - 4 / 3 * (w * (1 - b)) := by rw [hX]; ring
  have hY' : Y * (2 * r) = w + 4 / 3 * (w ^ 2 * (1 - b)) := by rw [hY]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have key : X * (2 * b) < -856895 / 1000000 * (2 * b) := by rw [hX']; nlinarith
    exact lt_of_mul_lt_mul_right key (by linarith)
  · have key : -85996 / 100000 * (2 * b) < X * (2 * b) := by rw [hX']; nlinarith
    exact lt_of_mul_lt_mul_right key (by linarith)
  · have key : Y * (2 * r) < 999387 / 1000000 * (2 * r) := by rw [hY']; nlinarith
    exact lt_of_mul_lt_mul_right key (by linarith)
  · have key : 99916 / 100000 * (2 * r) < Y * (2 * r) := by rw [hY']; nlinarith
    exact lt_of_mul_lt_mul_right key (by linarith)

/-- 表第一行的定位：驻角与有理中心 $(2.603,0.038)$ 在各坐标上相差不到 $3/1000$（第 552 行）。真驻角约
$(2.602843,0.037636)$。

注：只用 $w\in(0.923,0.924)$ 定位不够，$w$ 走过这个区间时余弦定理给出的 $s$ 从约 $2.5996$ 变到 $2.6221$；证明要用驻点
处 $R(w)=0$ 把 $w$ 夹得更窄。 -/
theorem stationary_row_one_loc {s t : ℝ} (h : IsInteriorStationaryF s t) (hlt : s + t < π)
    (hw : wSt s t ∈ Ioo (923 / 1000 : ℝ) (924 / 1000)) :
    |s - 2603 / 1000| < 3 / 1000 ∧ |t - 38 / 1000| < 3 / 1000 := by
  have ha := s5a_pi_gt
  -- 根 $w$ 由 `rFn_bracket_row_one` 夹到 $(0.92314,0.92316)$
  obtain ⟨w0, hw0, hr0⟩ : (0 : ℝ) ∈ rFn '' Ioo (92314 / 100000) (92316 / 100000) :=
    intermediate_value_Ioo' (by norm_num) s7a_continuous_rFn.continuousOn
      ⟨rFn_bracket_row_one.2, rFn_bracket_row_one.1⟩
  have hweq := rFn_root_unique_low.unique
    ⟨⟨by linarith [hw.1], by linarith [hw.2]⟩, stationary_rFn_eq_zero h hlt⟩
    ⟨⟨by linarith [hw0.1], by linarith [hw0.2]⟩, hr0⟩
  have hw1 : 92314 / 100000 < wSt s t := by rw [hweq]; exact hw0.1
  have hw2 : wSt s t < 92316 / 100000 := by rw [hweq]; exact hw0.2
  -- 保留分支 $b_-$
  have hbr := stationary_row_one_branch h hlt hw
  obtain ⟨hS1, hS2⟩ := s7b_sqrt_disc_mem (Sl := 40282637 / 50000000) (Sh := 80567839 / 100000000)
    (by norm_num) hw1 hw2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbe := s7b_bMinus_eq (wSt s t)
  have hb1 : 78307 / 1000000 < bSt s t := by rw [hbr]; linarith
  have hb2 : bSt s t < 78339 / 1000000 := by rw [hbr]; linarith
  obtain ⟨hcs, hct⟩ := s7b_cos_identities h hlt
  -- $\sqrt{Uw}$ 的区间，$Uw=\frac43(w^3-w/16)$
  have q3 : (92314 / 100000 : ℝ) ^ 3 < wSt s t ^ 3 := pow_lt_pow_left₀ hw1 (by norm_num) (by norm_num)
  have q3' : wSt s t ^ 3 < (92316 / 100000 : ℝ) ^ 3 := pow_lt_pow_left₀ hw2 (by linarith) (by norm_num)
  have hUw : (wSt s t ^ 2 - 1 / 16) / (3 / 4) * wSt s t = 4 / 3 * (wSt s t ^ 3 - wSt s t / 16) := by ring
  obtain ⟨hr1, hr2⟩ := s7b_sqrt_mem (x := (wSt s t ^ 2 - 1 / 16) / (3 / 4) * wSt s t) (lo := 985894 / 1000000)
    (hi := 985930 / 1000000) (by norm_num) (by norm_num) (by rw [hUw]; norm_num at q3 ⊢; linarith)
    (by rw [hUw]; norm_num at q3' ⊢; linarith)
  obtain ⟨x1, x2, y1, y2⟩ := s7b_row_one_interval hw1 hw2 hb1 hb2 hr1 hr2 hcs hct
  obtain ⟨c1, c2, c3, c4⟩ := s7b_cos_row_one
  obtain ⟨hs, ht, -, -, -⟩ := h
  have hpi : ∀ x : ℝ, 0 ≤ x → x ≤ 3 → x ∈ Icc 0 π := fun x h0 h1 => ⟨h0, by linarith⟩
  have hs1 := s7b_lt_of_cos_lt ⟨hs.1.le, hs.2.le⟩ (hpi (2600 / 1000) (by norm_num) (by norm_num)) (by linarith)
  have hs2 := s7b_lt_of_cos_lt (hpi (2606 / 1000) (by norm_num) (by norm_num)) ⟨hs.1.le, hs.2.le⟩ (by linarith)
  have ht1 := s7b_lt_of_cos_lt ⟨ht.1.le, ht.2.le⟩ (hpi (35 / 1000) (by norm_num) (by norm_num)) (by linarith)
  have ht2 := s7b_lt_of_cos_lt (hpi (41 / 1000) (by norm_num) (by norm_num)) ⟨ht.1.le, ht.2.le⟩ (by linarith)
  rw [abs_lt, abs_lt]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- 表第二行定位用到的四个余弦值：$\cos0.848>0.66148$、$\cos0.850<0.65999$、$\cos1.678>-0.107$、
$\cos1.683<-0.11196$。 -/
theorem s7b_cos_row_two :
    66148 / 100000 < Real.cos (848 / 1000) ∧ Real.cos (850 / 1000) < 65999 / 100000 ∧
      -107 / 1000 < Real.cos (1678 / 1000) ∧ Real.cos (1683 / 1000) < -11196 / 100000 := by
  have ha := s5a_pi_gt
  have hb := s5a_pi_lt
  have c1 := (s7a_sin_cos_taylor (q := 848 / 1000) (by rw [abs_le]; norm_num)).2
  have c2 := (s7a_sin_cos_taylor (q := 850 / 1000) (by rw [abs_le]; norm_num)).2
  have c3 := s7a_sin_approx (a := 1678 / 1000 - π / 2) (u0 := (42881469 / 400000000 : ℝ))
    (d := (1 / 400000000 : ℝ)) 0 (by rw [abs_le]; norm_num)
    (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have c4 := s7a_sin_approx (a := 1683 / 1000 - π / 2) (u0 := (44881469 / 400000000 : ℝ))
    (d := (1 / 400000000 : ℝ)) 0 (by rw [abs_le]; norm_num)
    (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  rw [Real.sin_sub_pi_div_two] at c3 c4
  norm_num at c1 c2 c3 c4 ⊢
  rw [abs_le] at c1 c2 c3 c4
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- 表第二行的区间运算：$w\in(1.3234,1.3235)$、$b\in(1.728,1.7283)$、$r\in(1.72629,1.7265)$ 时，满足
$2bX=\frac43w(b-1)+1$、$2rY=w(\frac43w(1-b)+1)$ 的 $X,Y$ 落在 $(0.65999,0.66148)$、$(-0.11196,-0.107)$ 内。不在 `main_theorem` 的依赖链上。 -/
theorem s7b_row_two_interval {w b r X Y : ℝ} (hw1 : 13234 / 10000 < w) (hw2 : w < 13235 / 10000)
    (hb1 : 17280 / 10000 < b) (hb2 : b < 17283 / 10000) (hr1 : 172629 / 100000 < r) (hr2 : r < 172650 / 100000)
    (hX : X * (2 * b) = 4 / 3 * w * (b - 1) + 1) (hY : Y * (2 * r) = w * (4 / 3 * w * (1 - b) + 1)) :
    X < 66148 / 100000 ∧ 65999 / 100000 < X ∧ Y < -107 / 1000 ∧ -11196 / 100000 < Y := by
  have hw0 : 0 < w := by linarith
  have q2 : (13234 / 10000 : ℝ) ^ 2 < w ^ 2 := pow_lt_pow_left₀ hw1 (by norm_num) (by norm_num)
  have q2' : w ^ 2 < (13235 / 10000 : ℝ) ^ 2 := pow_lt_pow_left₀ hw2 hw0.le (by norm_num)
  have m1 : 13234 / 10000 * (17280 / 10000 - 1) < w * (b - 1) :=
    mul_lt_mul'' hw1 (by linarith) (by norm_num) (by norm_num)
  have m2 : w * (b - 1) < 13235 / 10000 * (17283 / 10000 - 1) :=
    mul_lt_mul'' hw2 (by linarith) hw0.le (by linarith)
  have m3 : (13234 / 10000) ^ 2 * (17280 / 10000 - 1) < w ^ 2 * (b - 1) :=
    mul_lt_mul'' q2 (by linarith) (by norm_num) (by norm_num)
  have m4 : w ^ 2 * (b - 1) < (13235 / 10000) ^ 2 * (17283 / 10000 - 1) :=
    mul_lt_mul'' q2' (by linarith) (by positivity) (by linarith)
  have hX' : X * (2 * b) = 4 / 3 * (w * (b - 1)) + 1 := by rw [hX]; ring
  have hY' : Y * (2 * r) = w - 4 / 3 * (w ^ 2 * (b - 1)) := by rw [hY]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have key : X * (2 * b) < 66148 / 100000 * (2 * b) := by rw [hX']; nlinarith
    exact lt_of_mul_lt_mul_right key (by linarith)
  · have key : 65999 / 100000 * (2 * b) < X * (2 * b) := by rw [hX']; nlinarith
    exact lt_of_mul_lt_mul_right key (by linarith)
  · have key : Y * (2 * r) < -107 / 1000 * (2 * r) := by rw [hY']; nlinarith
    exact lt_of_mul_lt_mul_right key (by linarith)
  · have key : -11196 / 100000 * (2 * r) < Y * (2 * r) := by rw [hY']; nlinarith
    exact lt_of_mul_lt_mul_right key (by linarith)

/-- 表第二行的区间运算，覆盖整段 $w\in(1.323,1.324)$：$b\in(1.7275,1.7292)$、$r\in(1.7249,1.7283)$ 时，满足
$2bX=\frac43w(b-1)+1$、$2rY=w(\frac43w(1-b)+1)$ 的 $X,Y$ 落在 $(0.65999,0.66148)$、$(-0.11196,-0.107)$ 内。 -/
theorem s7b_row_two_interval_wide {w b r X Y : ℝ} (hw1 : 1323 / 1000 < w) (hw2 : w < 1324 / 1000)
    (hb1 : 17275 / 10000 < b) (hb2 : b < 17292 / 10000) (hr1 : 17249 / 10000 < r)
    (hr2 : r < 17283 / 10000)
    (hX : X * (2 * b) = 4 / 3 * w * (b - 1) + 1) (hY : Y * (2 * r) = w * (4 / 3 * w * (1 - b) + 1)) :
    X < 66148 / 100000 ∧ 65999 / 100000 < X ∧ Y < -107 / 1000 ∧ -11196 / 100000 < Y := by
  have hb1' : 0 ≤ b - 1 := by linarith
  have hwb1 : 0 ≤ (1324 / 1000 - w) * (b - 1) := mul_nonneg (by linarith) hb1'
  have hwb2 : 0 ≤ (w - 1323 / 1000) * (b - 1) := mul_nonneg (by linarith) hb1'
  have hsq1 : (1323 / 1000 : ℝ) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (by norm_num) hw1.le 2
  have hsq2 : w ^ 2 ≤ (1324 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hw2.le 2
  have hwb3 : 0 ≤ (w ^ 2 - (1323 / 1000) ^ 2) * (b - 1) := mul_nonneg (sub_nonneg.2 hsq1) hb1'
  have hwb4 : 0 ≤ ((1324 / 1000) ^ 2 - w ^ 2) * (b - 1) := mul_nonneg (sub_nonneg.2 hsq2) hb1'
  have hX' : X * (2 * b) = 4 / 3 * (w * (b - 1)) + 1 := by rw [hX]; ring
  have hY' : Y * (2 * r) = w - 4 / 3 * (w ^ 2 * (b - 1)) := by rw [hY]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have key : X * (2 * b) < 66148 / 100000 * (2 * b) := by rw [hX']; nlinarith
    exact lt_of_mul_lt_mul_right key (by linarith)
  · have key : 65999 / 100000 * (2 * b) < X * (2 * b) := by rw [hX']; nlinarith
    exact lt_of_mul_lt_mul_right key (by linarith)
  · have key : Y * (2 * r) < -107 / 1000 * (2 * r) := by rw [hY']; nlinarith
    exact lt_of_mul_lt_mul_right key (by linarith)
  · have key : -11196 / 100000 * (2 * r) < Y * (2 * r) := by rw [hY']; nlinarith
    exact lt_of_mul_lt_mul_right key (by linarith)

/-- 表第二行的定位：「第二行满足 $0.848<s<0.850$、$1.678<t<1.683$」（第 552 行）。真驻角约 $(0.848551,1.680192)$。 -/
theorem stationary_row_two_loc {s t : ℝ} (h : IsInteriorStationaryF s t) (hlt : s + t < π)
    (hw : wSt s t ∈ Ioo (1323 / 1000 : ℝ) (1324 / 1000)) :
    s ∈ Ioo (848 / 1000 : ℝ) (850 / 1000) ∧ t ∈ Ioo (1678 / 1000 : ℝ) (1683 / 1000) := by
  have ha := s5a_pi_gt
  have hw1 : 1323 / 1000 < wSt s t := hw.1
  have hw2 : wSt s t < 1324 / 1000 := hw.2
  -- 分支 $b=b_+(w)$
  have hbr := stationary_row_two_branch h hlt hw
  -- $\sqrt{w^2-\delta/w}$ 在 $w\in(1.323,1.324)$ 上单调：由两端点夹住
  obtain ⟨hS1, hS2⟩ := s7b_sqrt_disc_mem (wl := 1323 / 1000) (wh := 1324 / 1000)
    (Sl := 12683 / 10000) (Sh := 12695 / 10000) (by norm_num) hw1 hw2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hbe := s7b_bPlus_eq (wSt s t)
  have hb1 : 17275 / 10000 < bSt s t := by rw [hbr, hbe]; linarith
  have hb2 : bSt s t < 17292 / 10000 := by rw [hbr, hbe]; linarith
  obtain ⟨hcs, hct⟩ := s7b_cos_identities h hlt
  -- $\sqrt{Uw}$，$Uw=\frac43(w^3-w/16)$，在 $w\in(1.323,1.324)$ 上由端点夹住
  have q3 : (1323 / 1000 : ℝ) ^ 3 < wSt s t ^ 3 := pow_lt_pow_left₀ hw1 (by norm_num) (by norm_num)
  have q3' : wSt s t ^ 3 < (1324 / 1000 : ℝ) ^ 3 := pow_lt_pow_left₀ hw2 (by linarith) (by norm_num)
  have hUw : (wSt s t ^ 2 - 1 / 16) / (3 / 4) * wSt s t = 4 / 3 * (wSt s t ^ 3 - wSt s t / 16) := by
    ring
  obtain ⟨hr1, hr2⟩ := s7b_sqrt_mem (x := (wSt s t ^ 2 - 1 / 16) / (3 / 4) * wSt s t)
    (lo := 17249 / 10000) (hi := 17283 / 10000) (by norm_num) (by norm_num)
    (by rw [hUw]; norm_num at q3 ⊢; linarith) (by rw [hUw]; norm_num at q3' ⊢; linarith)
  obtain ⟨x1, x2, y1, y2⟩ := s7b_row_two_interval_wide hw1 hw2 hb1 hb2 hr1 hr2 hcs hct
  obtain ⟨c1, c2, c3, c4⟩ := s7b_cos_row_two
  obtain ⟨hs, ht, -, -, -⟩ := h
  have hpi : ∀ x : ℝ, 0 ≤ x → x ≤ 2 → x ∈ Icc 0 π := fun x h0 h1 => ⟨h0, by linarith⟩
  refine ⟨⟨s7b_lt_of_cos_lt ⟨hs.1.le, hs.2.le⟩ (hpi _ (by norm_num) (by norm_num)) (by linarith),
    s7b_lt_of_cos_lt (hpi _ (by norm_num) (by norm_num)) ⟨hs.1.le, hs.2.le⟩ (by linarith)⟩,
    ⟨s7b_lt_of_cos_lt ⟨ht.1.le, ht.2.le⟩ (hpi _ (by norm_num) (by norm_num)) (by linarith),
    s7b_lt_of_cos_lt (hpi _ (by norm_num) (by norm_num)) ⟨ht.1.le, ht.2.le⟩ (by linarith)⟩⟩

/-- 驻点条件的逆向验证：$s,t\in(0,\pi)$、$s+t<\pi$，且 $4\sin^2s=(w^2-\delta)/\rho$、$2\sin(s+t)=\sqrt w$、
$2\sin t=\sqrt w\,b$、$Q(w,b)=0$ 时，$(s,t)$ 是内部驻点。 -/
theorem s7b_isInteriorStationaryF_of {s t w b : ℝ} (hs : s ∈ Ioo 0 π) (ht : t ∈ Ioo 0 π) (hst : s + t < π)
    (hw : 0 < w) (hb : 0 < b) (hQ : quadQ w b = 0) (h1 : 4 * Real.sin s ^ 2 = (w ^ 2 - 1 / 16) / (3 / 4))
    (h2 : 2 * Real.sin (s + t) = Real.sqrt w) (h3 : 2 * Real.sin t = Real.sqrt w * b) :
    IsInteriorStationaryF s t := by
  unfold quadQ at hQ
  have hsq : Real.sqrt w ^ 2 = w := Real.sq_sqrt hw.le
  have hsw : 0 < Real.sqrt w := Real.sqrt_pos.2 hw
  have hlogsqrt : Real.log (Real.sqrt w) = Real.log w / 2 := by
    rw [Real.log_sqrt hw.le]
  have e1 : (1 - 3 / 4 : ℝ) ^ 2 + 4 * (3 / 4) * Real.sin s ^ 2 = w ^ 2 := by
    linear_combination (3 / 4) * h1
  have e2 : (1 - 3 / 4 : ℝ) ^ 2 + 4 * (3 / 4) * Real.sin t ^ 2 = w ^ 2 * b := by
    have : 4 * Real.sin t ^ 2 = w * b ^ 2 := by
      rw [show 4 * Real.sin t ^ 2 = (2 * Real.sin t) ^ 2 by ring, h3, mul_pow, hsq]
    linear_combination (3 / 4) * this + hQ
  refine ⟨hs, ht, by linarith, ?_, ?_⟩
  · rw [e1, h2, abs_of_pos hsw, Real.log_pow, hlogsqrt]
    push_cast
    ring
  · rw [e2, h2, h3, abs_of_pos hsw, abs_of_pos (by positivity), Real.log_mul (by positivity) hb.ne',
      Real.log_mul hsw.ne' hb.ne', Real.log_pow, hlogsqrt]
    push_cast
    ring

/-- $0<x<4$ 时 $\alpha=\arcsin(\sqrt x/2)\in(0,\pi/2)$，$2\sin\alpha=\sqrt x$。 -/
theorem s7b_arcsin_half_sqrt {x : ℝ} (h0 : 0 < x) (h4 : x < 4) :
    ∃ α, 0 < α ∧ α < π / 2 ∧ 2 * Real.sin α = Real.sqrt x := by
  have hs0 : 0 < Real.sqrt x / 2 := by positivity
  have hs1 : Real.sqrt x / 2 < 1 := by
    have : Real.sqrt x < 2 := (Real.sqrt_lt' (by norm_num)).2 (by linarith)
    linarith
  refine ⟨Real.arcsin (Real.sqrt x / 2), Real.arcsin_pos.2 hs0, Real.arcsin_lt_pi_div_two.2 hs1, ?_⟩
  rw [Real.sin_arcsin (by linarith) hs1.le]
  ring

/-- `heronP` 对第一、第三个变量对称。 -/
theorem s7b_heronP_swap (a b c : ℝ) : heronP a b c = heronP c b a := by
  unfold heronP
  ring

/-- Heron 式的两个根：$\alpha,\tau\in(0,\pi/2)$、$4\sin^2\alpha=w$、$4\sin^2\tau=V$ 时，$P(U,V,w)=0$ 的 $U$ 是
$4\sin^2(\alpha+\tau)$ 或 $4\sin^2(\alpha-\tau)$，前者不小于后者，两者之和为 $2V+2w-Vw$。 -/
theorem s7b_heron_roots {α τ U : ℝ} (hα0 : 0 < α) (hα2 : α < π / 2) (hτ0 : 0 < τ) (hτ2 : τ < π / 2)
    (hP : heronP U (4 * Real.sin τ ^ 2) (4 * Real.sin α ^ 2) = 0) :
    (U = 4 * Real.sin (α + τ) ^ 2 ∨ U = 4 * Real.sin (α - τ) ^ 2) ∧
      4 * Real.sin (α - τ) ^ 2 ≤ 4 * Real.sin (α + τ) ^ 2 ∧
      4 * Real.sin (α + τ) ^ 2 + 4 * Real.sin (α - τ) ^ 2 =
        2 * (4 * Real.sin τ ^ 2) + 2 * (4 * Real.sin α ^ 2) - 4 * Real.sin τ ^ 2 * (4 * Real.sin α ^ 2) := by
  set V := 4 * Real.sin τ ^ 2 with hV
  set w := 4 * Real.sin α ^ 2 with hw
  set X := 4 * Real.sin (α + τ) ^ 2 with hX
  set Y := 4 * Real.sin (α - τ) ^ 2 with hY
  have ca := Real.sin_sq_add_cos_sq α
  have ct := Real.sin_sq_add_cos_sq τ
  have hsum : X + Y = 2 * V + 2 * w - V * w := by
    rw [hX, hY, hV, hw, Real.sin_add, Real.sin_sub]
    linear_combination (8 * Real.sin α ^ 2) * ct + (8 * Real.sin τ ^ 2) * ca
  have hdiff : X - Y = 4 * (Real.sin (2 * α) * Real.sin (2 * τ)) := by
    rw [hX, hY, Real.sin_add, Real.sin_sub, Real.sin_two_mul, Real.sin_two_mul]
    ring
  have h2α : 0 ≤ Real.sin (2 * α) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h2τ : 0 ≤ Real.sin (2 * τ) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hPX : heronP X V w = 0 := by
    have h := heronP_sin_eq_zero hα0 hτ0 (by linarith)
    unfold wSt at h
    rw [s7b_heronP_swap] at h
    exact h
  have hfac : (U - X) * (Y - U) = 0 := by
    have e : heronP U V w - heronP X V w = (U - X) * (2 * V + 2 * w - V * w - U - X) := by
      unfold heronP
      ring
    rw [hP, hPX, sub_zero, ← hsum] at e
    linear_combination -e
  refine ⟨?_, by nlinarith, hsum⟩
  rcases mul_eq_zero.1 hfac with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- 驻点的构造（$t$ 为锐角）：$\alpha=\arcsin(\sqrt w/2)$、$\tau=\arcsin(\sqrt V/2)$，$V=wb^2$；$U$ 大于两根的平均
$V+w-Vw/2$ 时 $U=4\sin^2(\alpha+\tau)$，取 $t=\tau$、$s=\pi-\alpha-\tau$。 -/
theorem s7b_stationary_of_root_acute {w b : ℝ} (hw : 0 < w) (hw4 : w < 4) (hb : 0 < b) (hV4 : w * b ^ 2 < 4)
    (hQ : quadQ w b = 0) (hP : heronP ((w ^ 2 - 1 / 16) / (3 / 4)) (w * b ^ 2) w = 0)
    (hA : w * b ^ 2 + w - w * b ^ 2 * w / 2 < (w ^ 2 - 1 / 16) / (3 / 4)) :
    ∃ s t, IsInteriorStationaryF s t ∧ s + t < π ∧ wSt s t = w := by
  obtain ⟨α, hα0, hα2, hsα⟩ := s7b_arcsin_half_sqrt hw hw4
  obtain ⟨τ, hτ0, hτ2, hsτ⟩ := s7b_arcsin_half_sqrt (by positivity : 0 < w * b ^ 2) hV4
  have hsqw : Real.sqrt w ^ 2 = w := Real.sq_sqrt hw.le
  have hsqV : Real.sqrt (w * b ^ 2) = Real.sqrt w * b := by
    rw [Real.sqrt_mul hw.le, Real.sqrt_sq hb.le]
  have e4α : 4 * Real.sin α ^ 2 = w := by rw [show 4 * Real.sin α ^ 2 = (2 * Real.sin α) ^ 2 by ring, hsα, hsqw]
  have e4τ : 4 * Real.sin τ ^ 2 = w * b ^ 2 := by
    rw [show 4 * Real.sin τ ^ 2 = (2 * Real.sin τ) ^ 2 by ring, hsτ, Real.sq_sqrt (by positivity)]
  have hP' : heronP ((w ^ 2 - 1 / 16) / (3 / 4)) (4 * Real.sin τ ^ 2) (4 * Real.sin α ^ 2) = 0 := by
    rw [e4α, e4τ]
    exact hP
  obtain ⟨hcase, hle, hsum⟩ := s7b_heron_roots hα0 hα2 hτ0 hτ2 hP'
  rw [e4α, e4τ] at hsum
  have hU : (w ^ 2 - 1 / 16) / (3 / 4) = 4 * Real.sin (α + τ) ^ 2 := by
    rcases hcase with h | h
    · exact h
    · exfalso
      linarith
  refine ⟨π - α - τ, τ, ?_, by linarith, ?_⟩
  · refine s7b_isInteriorStationaryF_of (w := w) (b := b) ⟨by linarith, by linarith⟩ ⟨hτ0, by linarith⟩
      (by linarith) hw hb hQ ?_ ?_ ?_
    · rw [hU, show π - α - τ = π - (α + τ) by ring, Real.sin_pi_sub]
    · rw [show π - α - τ + τ = π - α by ring, Real.sin_pi_sub, hsα]
    · rw [hsτ, hsqV]
  · unfold wSt
    rw [show π - α - τ + τ = π - α by ring, Real.sin_pi_sub, e4α]

/-- 驻点的构造（$t$ 为钝角）：$U$ 小于两根的平均 $V+w-Vw/2$、$V>w$ 时 $U=4\sin^2(\alpha-\tau)$，取 $t=\pi-\tau$、
$s=\tau-\alpha$。 -/
theorem s7b_stationary_of_root_obtuse {w b : ℝ} (hw : 0 < w) (hb : 0 < b) (hVw : w < w * b ^ 2)
    (hV4 : w * b ^ 2 < 4) (hQ : quadQ w b = 0) (hP : heronP ((w ^ 2 - 1 / 16) / (3 / 4)) (w * b ^ 2) w = 0)
    (hA : (w ^ 2 - 1 / 16) / (3 / 4) < w * b ^ 2 + w - w * b ^ 2 * w / 2) :
    ∃ s t, IsInteriorStationaryF s t ∧ s + t < π ∧ wSt s t = w := by
  obtain ⟨α, hα0, hα2, hsα⟩ := s7b_arcsin_half_sqrt hw (by linarith)
  obtain ⟨τ, hτ0, hτ2, hsτ⟩ := s7b_arcsin_half_sqrt (by positivity : 0 < w * b ^ 2) hV4
  have hsqw : Real.sqrt w ^ 2 = w := Real.sq_sqrt hw.le
  have hsqV : Real.sqrt (w * b ^ 2) = Real.sqrt w * b := by
    rw [Real.sqrt_mul hw.le, Real.sqrt_sq hb.le]
  have e4α : 4 * Real.sin α ^ 2 = w := by rw [show 4 * Real.sin α ^ 2 = (2 * Real.sin α) ^ 2 by ring, hsα, hsqw]
  have e4τ : 4 * Real.sin τ ^ 2 = w * b ^ 2 := by
    rw [show 4 * Real.sin τ ^ 2 = (2 * Real.sin τ) ^ 2 by ring, hsτ, Real.sq_sqrt (by positivity)]
  -- $V>w$ 给出 $\tau>\alpha$
  have hατ : α < τ := by
    by_contra hle
    have h1 : Real.sin τ ≤ Real.sin α :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (not_lt.1 hle)
    have h2 : Real.sin τ ^ 2 ≤ Real.sin α ^ 2 :=
      pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi hτ0.le (by linarith)) h1 2
    linarith
  have hP' : heronP ((w ^ 2 - 1 / 16) / (3 / 4)) (4 * Real.sin τ ^ 2) (4 * Real.sin α ^ 2) = 0 := by
    rw [e4α, e4τ]
    exact hP
  obtain ⟨hcase, hle, hsum⟩ := s7b_heron_roots hα0 hα2 hτ0 hτ2 hP'
  rw [e4α, e4τ] at hsum
  have hU : (w ^ 2 - 1 / 16) / (3 / 4) = 4 * Real.sin (α - τ) ^ 2 := by
    rcases hcase with h | h
    · exfalso
      linarith
    · exact h
  refine ⟨τ - α, π - τ, ?_, by linarith, ?_⟩
  · refine s7b_isInteriorStationaryF_of (w := w) (b := b) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith) hw hb hQ ?_ ?_ ?_
    · rw [hU, show α - τ = -(τ - α) by ring, Real.sin_neg, neg_sq]
    · rw [show τ - α + (π - τ) = π - α by ring, Real.sin_pi_sub, hsα]
    · rw [Real.sin_pi_sub, hsτ, hsqV]
  · unfold wSt
    rw [show τ - α + (π - τ) = π - α by ring, Real.sin_pi_sub, e4α]

/-- $0<w<1.35$ 时 $p_1(w)>0$。 -/
theorem s7b_p1Fn_pos {w : ℝ} (h0 : 0 < w) (h1 : w < 135 / 100) : 0 < p1Fn w := by
  have hq : 0 < -112 / 27 * w ^ 2 + 32 / 9 * w + 25 / 9 := by nlinarith [mul_pos h0 (by linarith : (0 : ℝ) < 135 / 100 - w)]
  have e : p1Fn w = w ^ 3 * (-112 / 27 * w ^ 2 + 32 / 9 * w + 25 / 9) := by unfold p1Fn; ring
  rw [e]
  positivity

/-- 第 534 行结式的逆向：$R(w)=0$、$p_1(w)\ne0$ 时 $b^*=-p_0/p_1$ 满足 $Q(w,b^*)=0$，于是 $b^*$ 是 $b_+$ 或 $b_-$，
对应的一支使 $p_1b+p_0=0$。 -/
theorem s7b_linear_root_branch {w : ℝ} (hw : 0 < w) (h3 : 3 / 16 ≤ w ^ 3) (hr : rFn w = 0) (hp1 : p1Fn w ≠ 0) :
    p1Fn w * bPlus w + p0Fn w = 0 ∨ p1Fn w * bMinus w + p0Fn w = 0 := by
  have hres := resultant_eq_rFn w
  rw [hr, mul_zero, zero_div] at hres
  have hQ : quadQ w (-p0Fn w / p1Fn w) = 0 := by
    have e : quadQ w (-p0Fn w / p1Fn w) * p1Fn w ^ 2 =
        3 / 4 * w * p0Fn w ^ 2 + w ^ 2 * p0Fn w * p1Fn w + 1 / 16 * p1Fn w ^ 2 := by
      unfold quadQ
      field_simp
      ring
    rw [hres] at e
    exact (mul_eq_zero.1 e).resolve_right (pow_ne_zero 2 hp1)
  rcases (quadQ_eq_zero_iff hw h3).1 hQ with h | h
  · left
    rw [← h]
    field_simp
    ring
  · right
    rw [← h]
    field_simp
    ring

/-- 见证：表第一行的驻点存在（定位陈述的前提可满足）。 -/
theorem exists_stationary_row_one :
    ∃ s t, IsInteriorStationaryF s t ∧ s + t < π ∧ wSt s t ∈ Ioo (923 / 1000 : ℝ) (924 / 1000) := by
  obtain ⟨w, hw, hr⟩ : (0 : ℝ) ∈ rFn '' Ioo (923 / 1000) (924 / 1000) :=
    intermediate_value_Ioo' (by norm_num) s7a_continuous_rFn.continuousOn
      ⟨rFn_narrow_signs.2.1, rFn_narrow_signs.1⟩
  obtain ⟨hw1, hw2⟩ := hw
  have hw0 : 0 < w := by linarith
  have h3 := s7b_cube_ge (w := w) (by linarith)
  have hQ : quadQ w (bMinus w) = 0 := (quadQ_eq_zero_iff hw0 h3).2 (Or.inr rfl)
  -- 增根 $b_+$ 使 $P\in(2,3)$，所以保留的是 $b_-$
  have hP : heronP ((w ^ 2 - 1 / 16) / (3 / 4)) (w * bMinus w ^ 2) w = 0 := by
    rw [heronP_reduce, hQ, mul_zero, zero_add]
    rcases s7b_linear_root_branch hw0 h3 hr (s7b_p1Fn_pos hw0 (by linarith)).ne' with h | h
    · exfalso
      have hbad := heronP_bPlus_row_one ⟨hw1, hw2⟩
      have hQp : quadQ w (bPlus w) = 0 := (quadQ_eq_zero_iff hw0 h3).2 (Or.inl rfl)
      rw [heronP_reduce, hQp, mul_zero, zero_add, h] at hbad
      norm_num at hbad
    · exact h
  obtain ⟨hS1, hS2⟩ := s7b_sqrt_disc_mem (Sl := 805473 / 1000000) (Sh := 201689 / 250000) (by norm_num) hw1 hw2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbe := s7b_bMinus_eq w
  have hb1 : 77 / 1000 < bMinus w := by linarith
  have hb2 : bMinus w < 8 / 100 := by linarith
  have hbsq : bMinus w ^ 2 < 1 / 100 := by nlinarith
  have hV : w * bMinus w ^ 2 < 1 / 100 := by nlinarith
  have hU : 105 / 100 < (w ^ 2 - 1 / 16) / (3 / 4) := by nlinarith
  obtain ⟨s, t, hst, hlt, hwst⟩ := s7b_stationary_of_root_acute hw0 (by linarith) (by linarith) (by linarith) hQ hP
    (by nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ w * bMinus w ^ 2) hw0.le])
  exact ⟨s, t, hst, hlt, by rw [hwst]; exact ⟨hw1, hw2⟩⟩

/-- 见证：表第二行的驻点存在。 -/
theorem exists_stationary_row_two :
    ∃ s t, IsInteriorStationaryF s t ∧ s + t < π ∧ wSt s t ∈ Ioo (1323 / 1000 : ℝ) (1324 / 1000) := by
  obtain ⟨w, hw, hr⟩ : (0 : ℝ) ∈ rFn '' Ioo (1323 / 1000) (1324 / 1000) :=
    intermediate_value_Ioo (by norm_num) s7a_continuous_rFn.continuousOn
      ⟨rFn_narrow_signs.2.2.1, rFn_narrow_signs.2.2.2⟩
  obtain ⟨hw1, hw2⟩ := hw
  have hw0 : 0 < w := by linarith
  have h3 := s7b_cube_ge (w := w) (by linarith)
  have hQ : quadQ w (bPlus w) = 0 := (quadQ_eq_zero_iff hw0 h3).2 (Or.inl rfl)
  -- 增根 $b_-$ 使 $P\in(-1,-0.7)$，所以保留的是 $b_+$
  have hP : heronP ((w ^ 2 - 1 / 16) / (3 / 4)) (w * bPlus w ^ 2) w = 0 := by
    rw [heronP_reduce, hQ, mul_zero, zero_add]
    rcases s7b_linear_root_branch hw0 h3 hr (s7b_p1Fn_pos hw0 (by linarith)).ne' with h | h
    · exact h
    · exfalso
      have hbad := heronP_bMinus_row_two ⟨hw1, hw2⟩
      have hQm : quadQ w (bMinus w) = 0 := (quadQ_eq_zero_iff hw0 h3).2 (Or.inr rfl)
      rw [heronP_reduce, hQm, mul_zero, zero_add, h] at hbad
      norm_num at hbad
  obtain ⟨hS1, hS2⟩ := s7b_sqrt_disc_mem (Sl := 63415409 / 50000000) (Sh := 7933709 / 6250000) (by norm_num) hw1 hw2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbe := s7b_bPlus_eq w
  have hb1 : 17275 / 10000 < bPlus w := by linarith
  have hb2 : bPlus w < 1729 / 1000 := by linarith
  have hbsq1 : (17275 / 10000 : ℝ) ^ 2 < bPlus w ^ 2 := pow_lt_pow_left₀ hb1 (by norm_num) (by norm_num)
  have hbsq2 : bPlus w ^ 2 < (1729 / 1000 : ℝ) ^ 2 := pow_lt_pow_left₀ hb2 (by linarith) (by norm_num)
  have hV1 : 1323 / 1000 * (17275 / 10000) ^ 2 < w * bPlus w ^ 2 :=
    mul_lt_mul'' hw1 hbsq1 (by norm_num) (by norm_num)
  have hV2 : w * bPlus w ^ 2 < 1324 / 1000 * (1729 / 1000) ^ 2 :=
    mul_lt_mul'' hw2 hbsq2 hw0.le (by positivity)
  have hU : (w ^ 2 - 1 / 16) / (3 / 4) < 226 / 100 := by nlinarith
  have hA : 26 / 10 < w * bPlus w ^ 2 + w - w * bPlus w ^ 2 * w / 2 := by
    have e : w * bPlus w ^ 2 + w - w * bPlus w ^ 2 * w / 2 = w * bPlus w ^ 2 * (1 - w / 2) + w := by ring
    rw [e]
    have : 1323 / 1000 * (17275 / 10000) ^ 2 * (1 - 1324 / 1000 / 2) < w * bPlus w ^ 2 * (1 - w / 2) :=
      mul_lt_mul'' hV1 (by linarith) (by norm_num) (by norm_num)
    norm_num at this ⊢
    linarith
  obtain ⟨s, t, hst, hlt, hwst⟩ := s7b_stationary_of_root_obtuse hw0 (by linarith)
    (by norm_num at hV1; nlinarith) (by norm_num at hV2; linarith) hQ hP (by linarith)
  exact ⟨s, t, hst, hlt, by rw [hwst]; exact ⟨hw1, hw2⟩⟩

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
  have h0 := s7a_sin_reduce_taylor15 (a := 2 * (((0 : ℕ) : ℝ) + 1) * (2603 / 1000))
      (u0 := (-107718531 / 100000000 : ℝ)) (d := (1 / 100000000 : ℝ)) 2
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h1 := s7a_sin_reduce_taylor15 (a := 2 * (((1 : ℕ) : ℝ) + 1) * (2603 / 1000))
      (u0 := (197444407 / 200000000 : ℝ)) (d := (3 / 200000000 : ℝ)) 3
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h2 := s7a_sin_reduce_taylor15 (a := 2 * (((2 : ℕ) : ℝ) + 1) * (2603 / 1000))
      (u0 := (-3598531 / 40000000 : ℝ)) (d := (1 / 40000000 : ℝ)) 5
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h3 := s7a_sin_reduce_taylor15 (a := 2 * (((3 : ℕ) : ℝ) + 1) * (2603 / 1000))
      (u0 := (-233429717 / 200000000 : ℝ)) (d := (7 / 200000000 : ℝ)) 7
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h4 := s7a_sin_reduce_taylor15 (a := 2 * (((4 : ℕ) : ℝ) + 1) * (2603 / 1000))
      (u0 := (22431469 / 25000000 : ℝ)) (d := (1 / 25000000 : ℝ)) 8
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h5 := s7a_sin_reduce_taylor15 (a := 2 * (((5 : ℕ) : ℝ) + 1) * (2603 / 1000))
      (u0 := (-3598531 / 20000000 : ℝ)) (d := (1 / 20000000 : ℝ)) 10
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h6 := s7a_sin_reduce_taylor15 (a := 2 * (((6 : ℕ) : ℝ) + 1) * (2603 / 1000))
      (u0 := (-62855593 / 50000000 : ℝ)) (d := (3 / 50000000 : ℝ)) 12
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h7 := s7a_sin_reduce_taylor15 (a := 2 * (((7 : ℕ) : ℝ) + 1) * (2603 / 1000))
      (u0 := (161459097 / 200000000 : ℝ)) (d := (13 / 200000000 : ℝ)) 13
      (by rw [abs_le]; constructor <;> linarith)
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
  have h0 := s7a_sin_reduce_taylor15 (a := 2 * (((0 : ℕ) : ℝ) + 1) * (38 / 1000))
      (u0 := (19 / 250 : ℝ)) (d := (0 / 1 : ℝ)) 0
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h1 := s7a_sin_reduce_taylor15 (a := 2 * (((1 : ℕ) : ℝ) + 1) * (38 / 1000))
      (u0 := (19 / 125 : ℝ)) (d := (0 / 1 : ℝ)) 0
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h2 := s7a_sin_reduce_taylor15 (a := 2 * (((2 : ℕ) : ℝ) + 1) * (38 / 1000))
      (u0 := (57 / 250 : ℝ)) (d := (0 / 1 : ℝ)) 0
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h3 := s7a_sin_reduce_taylor15 (a := 2 * (((3 : ℕ) : ℝ) + 1) * (38 / 1000))
      (u0 := (38 / 125 : ℝ)) (d := (0 / 1 : ℝ)) 0
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h4 := s7a_sin_reduce_taylor15 (a := 2 * (((4 : ℕ) : ℝ) + 1) * (38 / 1000))
      (u0 := (19 / 50 : ℝ)) (d := (0 / 1 : ℝ)) 0
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h5 := s7a_sin_reduce_taylor15 (a := 2 * (((5 : ℕ) : ℝ) + 1) * (38 / 1000))
      (u0 := (57 / 125 : ℝ)) (d := (0 / 1 : ℝ)) 0
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h6 := s7a_sin_reduce_taylor15 (a := 2 * (((6 : ℕ) : ℝ) + 1) * (38 / 1000))
      (u0 := (133 / 250 : ℝ)) (d := (0 / 1 : ℝ)) 0
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h7 := s7a_sin_reduce_taylor15 (a := 2 * (((7 : ℕ) : ℝ) + 1) * (38 / 1000))
      (u0 := (76 / 125 : ℝ)) (d := (0 / 1 : ℝ)) 0
      (by rw [abs_le]; constructor <;> linarith)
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
  have h0 := s7a_sin_reduce_taylor15 (a := 2 * (((0 : ℕ) : ℝ) + 1) * (1680 / 1000))
      (u0 := (43681469 / 200000000 : ℝ)) (d := (1 / 200000000 : ℝ)) 1
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h1 := s7a_sin_reduce_taylor15 (a := 2 * (((1 : ℕ) : ℝ) + 1) * (1680 / 1000))
      (u0 := (43681469 / 100000000 : ℝ)) (d := (1 / 100000000 : ℝ)) 2
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h2 := s7a_sin_reduce_taylor15 (a := 2 * (((2 : ℕ) : ℝ) + 1) * (1680 / 1000))
      (u0 := (131044407 / 200000000 : ℝ)) (d := (3 / 200000000 : ℝ)) 3
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h3 := s7a_sin_reduce_taylor15 (a := 2 * (((3 : ℕ) : ℝ) + 1) * (1680 / 1000))
      (u0 := (43681469 / 50000000 : ℝ)) (d := (1 / 50000000 : ℝ)) 4
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h4 := s7a_sin_reduce_taylor15 (a := 2 * (((4 : ℕ) : ℝ) + 1) * (1680 / 1000))
      (u0 := (43681469 / 40000000 : ℝ)) (d := (1 / 40000000 : ℝ)) 5
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h5 := s7a_sin_reduce_taylor15 (a := 2 * (((5 : ℕ) : ℝ) + 1) * (1680 / 1000))
      (u0 := (131044407 / 100000000 : ℝ)) (d := (3 / 100000000 : ℝ)) 6
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h6 := s7a_sin_reduce_taylor15 (a := 2 * (((6 : ℕ) : ℝ) + 1) * (1680 / 1000))
      (u0 := (305770283 / 200000000 : ℝ)) (d := (7 / 200000000 : ℝ)) 7
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h7 := s7a_sin_reduce_taylor15 (a := 2 * (((7 : ℕ) : ℝ) + 1) * (1680 / 1000))
      (u0 := (-278866779 / 200000000 : ℝ)) (d := (9 / 200000000 : ℝ)) 9
      (by rw [abs_le]; constructor <;> linarith)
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
Taylor 多项式计算。Lean 照此做（`s7a_sin_reduce_taylor15`）：减去 $\pi$ 的整数倍归约到 $[-\pi/2,\pi/2]$，再用十五次正弦
Taylor 多项式，单项余项小于 $10^{-10}$。 -/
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
  have h0 := s7a_sin_reduce_taylor15 (a := 2 * (((0 : ℕ) : ℝ) + 1) * (472 / 1000))
      (u0 := (118 / 125 : ℝ)) (d := (0 / 1 : ℝ)) 0
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h1 := s7a_sin_reduce_taylor15 (a := 2 * (((1 : ℕ) : ℝ) + 1) * (472 / 1000))
      (u0 := (-250718531 / 200000000 : ℝ)) (d := (1 / 200000000 : ℝ)) 1
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h2 := s7a_sin_reduce_taylor15 (a := 2 * (((2 : ℕ) : ℝ) + 1) * (472 / 1000))
      (u0 := (-61918531 / 200000000 : ℝ)) (d := (1 / 200000000 : ℝ)) 1
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h3 := s7a_sin_reduce_taylor15 (a := 2 * (((3 : ℕ) : ℝ) + 1) * (472 / 1000))
      (u0 := (126881469 / 200000000 : ℝ)) (d := (1 / 200000000 : ℝ)) 1
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h4 := s7a_sin_reduce_taylor15 (a := 2 * (((4 : ℕ) : ℝ) + 1) * (472 / 1000))
      (u0 := (-156318531 / 100000000 : ℝ)) (d := (1 / 100000000 : ℝ)) 2
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h5 := s7a_sin_reduce_taylor15 (a := 2 * (((5 : ℕ) : ℝ) + 1) * (472 / 1000))
      (u0 := (-61918531 / 100000000 : ℝ)) (d := (1 / 100000000 : ℝ)) 2
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h6 := s7a_sin_reduce_taylor15 (a := 2 * (((6 : ℕ) : ℝ) + 1) * (472 / 1000))
      (u0 := (32481469 / 100000000 : ℝ)) (d := (1 / 100000000 : ℝ)) 2
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> push_cast <;> linarith)
  have h7 := s7a_sin_reduce_taylor15 (a := 2 * (((7 : ℕ) : ℝ) + 1) * (472 / 1000))
      (u0 := (126881469 / 100000000 : ℝ)) (d := (1 / 100000000 : ℝ)) 2
      (by rw [abs_le]; constructor <;> linarith)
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

/-- 边界函数 $g(x)=4(\Lambda_{3/4}(x)-2\Lambda(x))$ 的奇对称：$g(\pi-x)=-g(x)$。 -/
theorem s7b_edge_pi_sub (x : ℝ) :
    4 * (lobachevskyRho (3 / 4) (π - x) - 2 * lobachevsky (π - x)) =
      -(4 * (lobachevskyRho (3 / 4) x - 2 * lobachevsky x)) := by
  rw [lobachevskyRho_pi_sub, lobachevsky_pi_sub_neg]
  ring

/-- 第 571 行：边界函数在 $(0,\pi)$ 内导数为零的点上绝对值小于 $27/10$（驻点是锐角解或它的补角）。 -/
theorem s7b_edge_abs_lt_of_deriv_eq_zero {m : ℝ} (hm : m ∈ Ioo 0 π)
    (h0 : 4 * (-(1 / 2) * Real.log ((1 - 3 / 4) ^ 2 + 4 * (3 / 4) * Real.sin m ^ 2) +
      2 * Real.log |2 * Real.sin m|) = 0) :
    |4 * (lobachevskyRho (3 / 4) m - 2 * lobachevsky m)| < 27 / 10 := by
  have h0' : -(1 / 2) * Real.log ((1 - 3 / 4) ^ 2 + 4 * (3 / 4) * Real.sin m ^ 2) +
      2 * Real.log |2 * Real.sin m| = 0 := by linarith
  rcases edge_stationary_cases hm (edge_stationary_eq hm h0') with h | h
  · rw [h]
    exact edge_value_lt edge_acute_close
  · rw [h, s7b_edge_pi_sub, abs_neg]
    exact edge_value_lt edge_acute_close

/-- 第 571 行「两类边界上 $|F_\rho|<27/10$」（真值最大约 $2.5727$）。 -/
theorem fRho_edges_lt {x : ℝ} (hx : x ∈ Icc 0 π) :
    |fRho (3 / 4) 0 x| < 27 / 10 ∧ |fRho (3 / 4) π x| < 27 / 10 ∧
      |fRho (3 / 4) x 0| < 27 / 10 ∧ |fRho (3 / 4) x π| < 27 / 10 := by
  set g : ℝ → ℝ := fun x => 4 * (lobachevskyRho (3 / 4) x - 2 * lobachevsky x) with hg
  have hcont : ContinuousOn g (Icc 0 π) := by
    have hR := s7a_continuous_lobachevskyRho (ρ := 3 / 4) (by norm_num) (by norm_num)
    have hL := continuous_lobachevsky
    exact (by fun_prop : Continuous g).continuousOn
  have hne : (Icc (0 : ℝ) π).Nonempty := ⟨0, le_rfl, Real.pi_pos.le⟩
  have hend : g 0 = 0 ∧ g π = 0 := by
    simp only [hg, s7b_lobachevskyRho_zero, s7b_lobachevskyRho_pi, lobachevsky_zero, lobachevsky_pi]
    norm_num
  -- 内部极值点处导数为零
  have hderiv : ∀ m ∈ Ioo 0 π, HasDerivAt g
      (4 * (-(1 / 2) * Real.log ((1 - 3 / 4) ^ 2 + 4 * (3 / 4) * Real.sin m ^ 2) +
        2 * Real.log |2 * Real.sin m|)) m := fun m hm =>
    hasDerivAt_edge (Real.sin_pos_of_pos_of_lt_pi hm.1 hm.2).ne'
  have hext : ∀ m ∈ Icc 0 π, (IsLocalMax g m ∨ IsLocalMin g m ∨ m = 0 ∨ m = π) → |g m| < 27 / 10 := by
    intro m hm hcase
    rcases eq_or_lt_of_le hm.1 with h0 | h0
    · rw [← h0, hend.1]; norm_num
    rcases eq_or_lt_of_le hm.2 with hπ | hπ
    · rw [hπ, hend.2]; norm_num
    have hmI : m ∈ Ioo 0 π := ⟨h0, hπ⟩
    have hd := hderiv m hmI
    rcases hcase with hmax | hmin | rfl | rfl
    · exact s7b_edge_abs_lt_of_deriv_eq_zero hmI (hmax.hasDerivAt_eq_zero hd)
    · exact s7b_edge_abs_lt_of_deriv_eq_zero hmI (hmin.hasDerivAt_eq_zero hd)
    · exact absurd h0 (lt_irrefl _)
    · exact absurd hπ (lt_irrefl _)
  -- 最大值点与最小值点
  have hlocal : ∀ m ∈ Icc 0 π, m ∈ Ioo 0 π → Icc 0 π ∈ nhds m := fun m _ hm => Icc_mem_nhds hm.1 hm.2
  obtain ⟨M, hM, hMmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  obtain ⟨N, hN, hNmin⟩ := isCompact_Icc.exists_isMinOn hne hcont
  have hgM : |g M| < 27 / 10 := by
    refine hext M hM ?_
    by_cases hMI : M ∈ Ioo 0 π
    · exact Or.inl (hMmax.isLocalMax (hlocal M hM hMI))
    · right; right
      rcases eq_or_lt_of_le hM.1 with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by by_contra hne'; exact hMI ⟨h, lt_of_le_of_ne hM.2 hne'⟩)
  have hgN : |g N| < 27 / 10 := by
    refine hext N hN ?_
    by_cases hNI : N ∈ Ioo 0 π
    · exact Or.inr (Or.inl (hNmin.isLocalMin (hlocal N hN hNI)))
    · right; right
      rcases eq_or_lt_of_le hN.1 with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by by_contra hne'; exact hNI ⟨h, lt_of_le_of_ne hN.2 hne'⟩)
  have hgx : |g x| < 27 / 10 := by
    have h1 : g x ≤ g M := hMmax hx
    have h2 : g N ≤ g x := hNmin hx
    rw [abs_lt] at hgM hgN ⊢
    constructor <;> linarith
  obtain ⟨e1, e2, e3, e4⟩ := fRho_edges (3 / 4) x
  have hgx' : |3 / 4 * g x| < 27 / 10 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
    linarith [abs_nonneg (g x)]
  exact ⟨by rw [e1]; exact hgx, by rw [e2]; exact hgx, by rw [e3]; exact hgx', by rw [e4]; exact hgx'⟩

/-! ### 引理 7.1 的组装 -/

/-- 常规补全：$F_{3/4}$ 在紧集 $[0,\pi]^2$ 上取到最大值。 -/
theorem exists_isMaxOn_fRho :
    ∃ s ∈ Icc 0 π, ∃ t ∈ Icc 0 π, ∀ s' ∈ Icc 0 π, ∀ t' ∈ Icc 0 π, fRho (3 / 4) s' t' ≤ fRho (3 / 4) s t := by
  have hK : IsCompact (Icc (0 : ℝ) π ×ˢ Icc (0 : ℝ) π) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc (0 : ℝ) π ×ˢ Icc (0 : ℝ) π).Nonempty := ⟨(0, 0), ⟨le_rfl, Real.pi_pos.le⟩, ⟨le_rfl, Real.pi_pos.le⟩⟩
  obtain ⟨⟨a, b⟩, hp, hmax⟩ := hK.exists_isMaxOn hne continuous_fRho_pair.continuousOn
  refine ⟨a, hp.1, b, hp.2, fun s' hs' t' ht' => ?_⟩
  exact isMaxOn_iff.1 hmax (s', t') ⟨hs', ht'⟩

/-- 引理 7.1 证明的骨架：最大点在边界上，或是内部驻点（直线 $s+t=\pi$ 由 `not_isLocalMax_fRho` 排除）。 -/
theorem isMaxOn_fRho_cases {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π)
    (hmax : ∀ s' ∈ Icc 0 π, ∀ t' ∈ Icc 0 π, fRho (3 / 4) s' t' ≤ fRho (3 / 4) s t) :
    s = 0 ∨ s = π ∨ t = 0 ∨ t = π ∨ IsInteriorStationaryF s t := by
  by_cases hb : s = 0 ∨ s = π ∨ t = 0 ∨ t = π
  · rcases hb with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  right; right; right; right
  simp only [not_or] at hb
  obtain ⟨hs0, hsπ, ht0, htπ⟩ := hb
  have hs' : s ∈ Ioo 0 π := ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hsπ⟩
  have ht' : t ∈ Ioo 0 π := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 htπ⟩
  -- 正方形内部的最大值点是二维局部极大点
  have hloc : IsLocalMax (fun p : ℝ × ℝ => fRho (3 / 4) p.1 p.2) (s, t) := by
    have hon : IsMaxOn (fun p : ℝ × ℝ => fRho (3 / 4) p.1 p.2) (Icc 0 π ×ˢ Icc 0 π) (s, t) :=
      fun p hp => hmax p.1 hp.1 p.2 hp.2
    exact hon.isLocalMax (prod_mem_nhds (Icc_mem_nhds hs'.1 hs'.2) (Icc_mem_nhds ht'.1 ht'.2))
  -- 直线 $s+t=\pi$ 上没有极大点
  have hne : s + t ≠ π := fun hst => not_isLocalMax_fRho hs'.1 ht'.1 hst hloc
  have hsin_st : Real.sin (s + t) ≠ 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hs'.1, ht'.1]) hlt).ne'
    · have hneg : 0 < Real.sin (s + t - π) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hs'.2, ht'.2])
      rw [Real.sin_sub_pi] at hneg
      linarith
  have hsin_t : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht'.1 ht'.2).ne'
  -- 两个一元切片的局部极大点处偏导为零
  have h1 : IsLocalMax (fun s' => fRho (3 / 4) s' t) s :=
    hloc.comp_continuous (g := fun s' : ℝ => (s', t)) (b := s)
      (continuous_id.prodMk continuous_const).continuousAt
  have h2 : IsLocalMax (fun t' => fRho (3 / 4) s t') t :=
    hloc.comp_continuous (g := fun t' : ℝ => (s, t')) (b := t)
      (continuous_const.prodMk continuous_id).continuousAt
  exact ⟨hs', ht', hne,
    h1.hasDerivAt_eq_zero (hasDerivAt_fRho_fst (by norm_num) (by norm_num) hsin_st),
    h2.hasDerivAt_eq_zero (hasDerivAt_fRho_snd (by norm_num) (by norm_num) hsin_t hsin_st)⟩

/-- 内部驻点处 $\lvert F_{3/4}\rvert<79/20$：$s+t<\pi$ 时由表的两行，$s+t>\pi$ 时由补角对称归到前者。 -/
theorem stationary_abs_fRho_lt {s t : ℝ} (h : IsInteriorStationaryF s t) : |fRho (3 / 4) s t| < 79 / 20 := by
  -- $s+t<\pi$ 的驻点由表的两行
  have hlow : ∀ {s t : ℝ}, IsInteriorStationaryF s t → s + t < π → |fRho (3 / 4) s t| < 79 / 20 := by
    intro s t h hlt
    rcases stationary_wSt_cases h hlt with hw | hw
    · obtain ⟨hs, ht⟩ := stationary_row_one_loc h hlt hw
      exact row_one_abs_lt hs ht
    · obtain ⟨hs, ht⟩ := stationary_row_two_loc h hlt hw
      exact row_two_abs_lt h hs ht
  rcases lt_or_gt_of_ne h.2.2.1 with hlt | hgt
  · exact hlow h hlt
  · -- $s+t>\pi$ 的驻点由补角对称归到前者
    have h' := isInteriorStationaryF_pi_sub h
    have hlt' : π - s + (π - t) < π := by linarith
    have := hlow h' hlt'
    rwa [fRho_pi_sub_pi_sub, abs_neg] at this

/-- **引理 7.1**（第 518 行）：$\rho=3/4$ 时，对所有 $s,t\in[0,\pi]$ 有 $\lvert F_\rho(s,t)\rvert<79/20$。
数值上最大约 $3.931335$，在 $(0.8486,1.6802)$ 处取得。 -/
theorem lemma_7_1 {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π) : |fRho (3 / 4) s t| < 79 / 20 := by
  obtain ⟨s0, hs0, t0, ht0, hmax⟩ := exists_isMaxOn_fRho
  -- 最大值小于 $79/20$：边界上由第 571 行，内部驻点由表
  have hM : fRho (3 / 4) s0 t0 < 79 / 20 := by
    have hlt : |fRho (3 / 4) s0 t0| < 79 / 20 := by
      rcases isMaxOn_fRho_cases hs0 ht0 hmax with h | h | h | h | h
      · rw [h]; linarith [(fRho_edges_lt ht0).1]
      · rw [h]; linarith [(fRho_edges_lt ht0).2.1]
      · rw [h]; linarith [(fRho_edges_lt hs0).2.2.1]
      · rw [h]; linarith [(fRho_edges_lt hs0).2.2.2]
      · exact stationary_abs_fRho_lt h
    exact lt_of_le_of_lt (le_abs_self _) hlt
  -- 奇对称：上界也是绝对值的上界
  exact lt_of_le_of_lt (abs_fRho_le_of_le hmax s hs t ht) hM

end LinearVolumeBound
