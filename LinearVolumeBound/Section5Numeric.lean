module

public import LinearVolumeBound.Section5Interior
public import LinearVolumeBound.Section5NumericCore

/-!
# 第 5 节数值表最紧的几行（原稿第 364、377、387 至 392 行）

每条 `s5c_<原名>` 与第 5 节同名陈述逐字相同，证明由 `Section5NumericCore.lean` 的求值引理拼出。
-/

@[expose] public section

namespace LinearVolumeBound

open Real Set Polynomial

/-- $G(0.83,1.728)$ 折成 $\Lambda(0.83)$、$\Lambda(\pi-1.728)$、$\Lambda(\pi-2.558)$ 与 $\pi$ 的线性组合：
$1.728$ 与 $2.558$ 大于 $\pi/2$，用 $\Lambda(\pi-z)=-\Lambda(z)$（lobachevsky_pi_sub_neg）折回来。 -/
theorem s5c_GFn_rational_point_eq :
    GFn (830 / 1000) (1728 / 1000) =
      3 * lobachevsky (83 / 100) - 2 * lobachevsky (π - 1728 / 1000) +
        6 * lobachevsky (π - 2558 / 1000) + 97 / 500 * (3 * (83 / 100) + 4 * (1728 / 1000) - 3 * π) := by
  have e2 : lobachevsky (1728 / 1000) = -lobachevsky (π - 1728 / 1000) := by
    rw [lobachevsky_pi_sub_neg, neg_neg]
  have e3 : lobachevsky (830 / 1000 + 1728 / 1000) = -lobachevsky (π - 2558 / 1000) := by
    rw [lobachevsky_pi_sub_neg, neg_neg]
    norm_num
  have e1 : (830 / 1000 : ℝ) = 83 / 100 := by norm_num
  unfold GFn uConst
  rw [e3, e2, e1]
  ring

/-- 表第二行的函数值：$4<G(0.830,1.728)<4.13060$（真值约 $4.1305707$）。 -/
theorem s5c_GFn_rational_point_bounds :
    4 < GFn (830 / 1000) (1728 / 1000) ∧ GFn (830 / 1000) (1728 / 1000) < 413060 / 100000 := by
  have ha := s5a_pi_gt
  have hb := s5a_pi_lt
  have h1 := s5c_lobachevsky_083
  have h2 := s5c_lobachevsky_pi_sub_1728
  have h3 := s5c_lobachevsky_pi_sub_2558
  rw [s5c_GFn_rational_point_eq]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- 原稿第 390 行表中为 $4<G$；此处在同一点补更精确的下界，原稿第 392、577 行的 $C_*>4.13$ 由它推出。
真值约 $4.1305707$，余量约 $5.7\times10^{-4}$。 -/
theorem s5c_GFn_rational_point_gt_413 : 413 / 100 < GFn (830 / 1000) (1728 / 1000) := by
  have hb := s5a_pi_lt
  have h1 := s5c_lobachevsky_083
  have h2 := s5c_lobachevsky_pi_sub_1728
  have h3 := s5c_lobachevsky_pi_sub_2558
  rw [s5c_GFn_rational_point_eq]
  linarith [h1.1, h2.2, h3.1]

end LinearVolumeBound
