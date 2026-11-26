import LinearVolumeBound
import Lean

/-!
# 论证路径回归门

原稿的每个主要结论都应经过原稿指定的前置步骤。机器检查的是依赖闭包：主定理 `root` 的闭包
（沿陈述与证明体里出现的常量展开，只走 `LinearVolumeBound` 之下的声明）里必须含有 `step`。
闭包不含某一步，说明证明已经换了路线，即使结论仍然成立。

断言清单是下面的 `pathClaims` 一张表，每行一条。`origin` 写原稿位置或这一步的用途，报错时用来对照。
加一条就加一行。`root` 与 `step` 写源码里的名字，`private` 声明也写源码名。
任何一行不成立、或找不到名字，命令报错，`lake env lean` 的退出码非 0。
在项目根目录跑：`lake env lean scripts/PathAudit.lean`。
-/

open Lean Elab Command

namespace PathAudit

/-- 一条路径断言：主定理 `root` 的依赖闭包里必须含 `step`。 -/
structure Claim where
  root : Name
  step : Name
  origin : String

/-- 断言清单。 -/
def pathClaims : List Claim := [
  ⟨`LinearVolumeBound.prop51_one, `LinearVolumeBound.JFn_le_MConst, "原稿第 385、394 行：$J\\le M$"⟩,
  ⟨`LinearVolumeBound.prop51_one, `LinearVolumeBound.GFn_taylor_row_two, "原稿第 392 行：驻点处的二阶 Taylor 展开"⟩,
  ⟨`LinearVolumeBound.prop51_one, `LinearVolumeBound.hasDerivAt_GFn_ss, "原稿第 392 行：二阶偏导 $G_{ss}$"⟩,
  ⟨`LinearVolumeBound.prop51_one, `LinearVolumeBound.hasDerivAt_GFn_tt, "原稿第 392 行：二阶偏导 $G_{tt}$"⟩,
  ⟨`LinearVolumeBound.prop51_one, `LinearVolumeBound.hasDerivAt_GFn_st, "原稿第 392 行：二阶偏导 $G_{st}$"⟩,
  ⟨`LinearVolumeBound.prop51_one, `LinearVolumeBound.GFn_second_partials_le, "原稿第 392 行：二阶偏导的界"⟩,
  ⟨`LinearVolumeBound.prop51_two, `LinearVolumeBound.JFn_le_MConst, "原稿第 385、394 行：$J\\le M$"⟩,
  ⟨`LinearVolumeBound.prop51_two, `LinearVolumeBound.hasDerivAt_log_edgeRatio, "原稿第 402 行：对数导数的通式"⟩,
  ⟨`LinearVolumeBound.prop51_two, `LinearVolumeBound.edge_quadratic_larger_root, "原稿第 402 行：较大根的端点界"⟩,
  ⟨`LinearVolumeBound.prop51_two, `LinearVolumeBound.edgeRatio_mono, "原稿第 402 行：分式的单调性"⟩,
  ⟨`LinearVolumeBound.prop51_three, `LinearVolumeBound.JFn_le_MConst, "原稿第 385、394 行：$J\\le M$"⟩,
  ⟨`LinearVolumeBound.prop51_three, `LinearVolumeBound.bFn_le_max_of_cot_sq_lt, "原稿第 413 行：分子恒正，单峰"⟩,
  ⟨`LinearVolumeBound.prop51_three, `LinearVolumeBound.cot_quadratic_pos, "原稿第 413 行：分子的二次式为正"⟩,
  ⟨`LinearVolumeBound.prop51_three, `LinearVolumeBound.cubic_shape, "原稿第 422 行：三次式的凹性与单调性"⟩,
  ⟨`LinearVolumeBound.prop51_three, `LinearVolumeBound.bFn_stationary_eq, "原稿第 422 行：带内驻点 $s=t$"⟩,
  ⟨`LinearVolumeBound.prop51_three, `LinearVolumeBound.GFn_taylor_row_two, "原稿第 392 行：驻点处的二阶 Taylor 展开"⟩,
  ⟨`LinearVolumeBound.prop51_three, `LinearVolumeBound.hasDerivAt_GFn_ss, "原稿第 392 行：二阶偏导 $G_{ss}$"⟩,
  ⟨`LinearVolumeBound.prop51_three, `LinearVolumeBound.hasDerivAt_GFn_tt, "原稿第 392 行：二阶偏导 $G_{tt}$"⟩,
  ⟨`LinearVolumeBound.prop51_three, `LinearVolumeBound.hasDerivAt_GFn_st, "原稿第 392 行：二阶偏导 $G_{st}$"⟩,
  ⟨`LinearVolumeBound.prop51_three, `LinearVolumeBound.GFn_second_partials_le, "原稿第 392 行：二阶偏导的界"⟩,
  ⟨`LinearVolumeBound.cStar_lt, `LinearVolumeBound.JFn_le_MConst, "原稿第 385、394 行：$J\\le M$"⟩,
  ⟨`LinearVolumeBound.cStar_lt, `LinearVolumeBound.GFn_taylor_row_two, "原稿第 392 行：驻点处的二阶 Taylor 展开"⟩,
  ⟨`LinearVolumeBound.cStar_lt, `LinearVolumeBound.hasDerivAt_GFn_ss, "原稿第 392 行：二阶偏导 $G_{ss}$"⟩,
  ⟨`LinearVolumeBound.cStar_lt, `LinearVolumeBound.hasDerivAt_GFn_tt, "原稿第 392 行：二阶偏导 $G_{tt}$"⟩,
  ⟨`LinearVolumeBound.cStar_lt, `LinearVolumeBound.hasDerivAt_GFn_st, "原稿第 392 行：二阶偏导 $G_{st}$"⟩,
  ⟨`LinearVolumeBound.cStar_lt, `LinearVolumeBound.GFn_second_partials_le, "原稿第 392 行：二阶偏导的界"⟩,
  ⟨`LinearVolumeBound.cStar_lt, `LinearVolumeBound.GFn_rational_point_gt_413, "原稿第 577 行：$C_*>4.13$ 的有理点"⟩,
  ⟨`LinearVolumeBound.cStar_gt, `LinearVolumeBound.GFn_rational_point_gt_413, "原稿第 577 行：$C_*>4.13$ 的有理点"⟩,
  ⟨`LinearVolumeBound.cStar_gt, `LinearVolumeBound.cStar_gt_of_GFn_rational_point, "原稿第 577 行：由有理点推出 $C_*>4.13$"⟩,
  ⟨`LinearVolumeBound.s4c_chord_bound, `LinearVolumeBound.b_ge_of_decomp, "弦界经分解界 `b_ge_of_decomp` 推出"⟩,
  ⟨`LinearVolumeBound.helix_halfTurn_sSq, `LinearVolumeBound.spatial_dist_sq_eq, "半圈平方距离经 `spatial_dist_sq_eq` 推出"⟩,
  ⟨`LinearVolumeBound.main_short, `LinearVolumeBound.racahInner_eq_zero_of_le, "原稿第 175 行：$k\\ge r-1$ 时分子含因子 $[r]=0$ 的截断"⟩,
  ⟨`LinearVolumeBound.main_short, `LinearVolumeBound.aR_isPrimitiveRoot, "原稿第 95 行：所取的根是本原 $2r$ 次单位根（DKY 定理 1.1(2) 的前提）"⟩,
  ⟨`LinearVolumeBound.main_short, `LinearVolumeBound.symSixj_eq, "原稿第 97 行：面权开方分到两侧四面体"⟩,
  ⟨`LinearVolumeBound.main_short, `LinearVolumeBound.card_admissibleColorings_le, "原稿第 97 行：着色数至多 $r^{\\#\\text{边}}$"⟩,
  ⟨`LinearVolumeBound.main_short, `LinearVolumeBound.b_ge_of_decomp, "原稿第 728 行：沿 $f$ 分解 $w$"⟩,
  ⟨`LinearVolumeBound.main_short, `LinearVolumeBound.spatial_dist_sq_eq, "原稿第 607 行式 (8.1)：空间坐标差的范数"⟩,
  ⟨`LinearVolumeBound.main_short, `LinearVolumeBound.GeomStandard.gauss_bonnet_lens, "原稿第 744 行：透镜面积由 Gauss–Bonnet 推出，不是前提"⟩,
  ⟨`LinearVolumeBound.main_short, `LinearVolumeBound.GeomAuthor.lens_isosceles, "原稿第 744 行：由球面等腰三角形"⟩,
  -- 第 3 节加强分支
  ⟨`LinearVolumeBound.hFn_lattice_sum, `LinearVolumeBound.apPrim_sum, "原稿第 225 行：由有限区间 Abel–Plana 公式"⟩,
  ⟨`LinearVolumeBound.hFn_lattice_sum, `LinearVolumeBound.abelPlana_step, "原稿第 225 行：Abel–Plana 一步版"⟩,
  ⟨`LinearVolumeBound.hFn_lattice_sum, `LinearVolumeBound.hFn_eq_apPrim, "原稿第 225 行：对 $w\\mapsto F_0(hw)$ 换元"⟩,
  ⟨`LinearVolumeBound.pFn_lattice, `LinearVolumeBound.hFn_lattice_sum, "原稿第 225 行：$p(hk)=|t_k|$ 经 $H$ 的格点和"⟩,
  ⟨`LinearVolumeBound.pFn_lattice, `LinearVolumeBound.fZero_lattice, "原稿第 217 行：$F_0(hk)=\\log|t_{k+1}/t_k|$"⟩,
  ⟨`LinearVolumeBound.fZero_lattice, `LinearVolumeBound.racahTerm_succ_ratio, "原稿第 203 行：相邻项之比"⟩,
  ⟨`LinearVolumeBound.fZero_lattice, `LinearVolumeBound.ratio_eq_folded, "原稿第 209 行：$-3\\pi$ 的负号抵消"⟩,
  ⟨`LinearVolumeBound.racahTerm_run_sign, `LinearVolumeBound.folded_ratio_pos, "原稿第 209 行：右端为正，段内交替"⟩,
  ⟨`LinearVolumeBound.run_sum_abs_eq, `LinearVolumeBound.racahTerm_run_sign, "原稿第 225 行：段和的模"⟩,
  ⟨`LinearVolumeBound.eq_3_3, `LinearVolumeBound.hasDerivWithinAt_lobachevskyRho_exp_zero, "原稿第 239 行：$v=0$ 取右极限"⟩,
  ⟨`LinearVolumeBound.eq_3_3, `LinearVolumeBound.hasDerivAt_lobachevskyRho_exp, "原稿第 237 行：$\\frac{d}{dv}\\Lambda_{e^{-2v}}$"⟩,
  ⟨`LinearVolumeBound.eq_3_3, `LinearVolumeBound.lobachevskyRho_one, "原稿第 233 行：$\\Lambda_1=\\Lambda$"⟩,
  ⟨`LinearVolumeBound.eq_3_3, `LinearVolumeBound.pFn_real_estimate, "原稿第 225 行末：(3.2) 对整个 $I$ 成立"⟩,
  ⟨`LinearVolumeBound.eq_3_3, `LinearVolumeBound.hFn_re_vertical_increment, "原稿第 245 行：沿竖直线积分首项"⟩,
  ⟨`LinearVolumeBound.eq_3_3, `LinearVolumeBound.neg_im_fZero_approx, "原稿第 241 行：$-\\operatorname{Im}F_0$ 的近似"⟩,
  ⟨`LinearVolumeBound.eq_3_3, `LinearVolumeBound.hFn_conj, "原稿第 245 行：下半平面由共轭对称"⟩,
  ⟨`LinearVolumeBound.neg_im_fZero_approx, `LinearVolumeBound.arg_sin_eq, "原稿第 237 行：$\\arg\\sin(t+iv)$ 公式"⟩,
  ⟨`LinearVolumeBound.neg_im_fZero_approx, `LinearVolumeBound.totalAngle_seg, "原稿第 241 行：代入 $S=3\\pi$"⟩,
  ⟨`LinearVolumeBound.pFn_real_estimate, `LinearVolumeBound.log_racahTerm_estimate_reduced, "原稿第 225 行末：格点上用式 (3.2)"⟩,
  ⟨`LinearVolumeBound.pFn_real_estimate, `LinearVolumeBound.fZero_real_bounded, "原稿第 225 行末：$F_0$ 在实轴上有界"⟩,
  ⟨`LinearVolumeBound.fZero_deriv_bounded, `LinearVolumeBound.norm_cot_sq, "原稿第 217 行：由 $|\\cot|^2$ 公式知 $F_0'$ 有界"⟩,
  ⟨`LinearVolumeBound.hFn_tail_le, `LinearVolumeBound.norm_sub_conj_le, "原稿第 225 行：$|F_0(z+iv)-F_0(z-iv)|\\le2v\\sup|F_0'|$"⟩,
  ⟨`LinearVolumeBound.run_contour_identity, `LinearVolumeBound.rectBoundary_alternating_sum, "原稿第 257 行：留数恢复交替和"⟩,
  ⟨`LinearVolumeBound.rectBoundary_alternating_sum, `LinearVolumeBound.rectBoundary_cauchy_centered, "原稿第 257 行：每格矩形 Cauchy 公式"⟩,
  ⟨`LinearVolumeBound.run_sum_le, `LinearVolumeBound.eq_3_3, "原稿第 257 行：衰减因子抵消式 (3.3) 的 $\\pi|v|$"⟩,
  ⟨`LinearVolumeBound.run_sum_le, `LinearVolumeBound.run_contour_identity, "原稿第 257 行：段和写成围道积分"⟩,
  ⟨`LinearVolumeBound.run_sum_le, `LinearVolumeBound.run_sum_abs_eq, "原稿第 225 行：段和的模"⟩,
  ⟨`LinearVolumeBound.run_sum_le, `LinearVolumeBound.kernel_vertical_edge, "原稿第 257 行：竖边 $1/\\cosh$"⟩,
  ⟨`LinearVolumeBound.run_sum_le, `LinearVolumeBound.kernel_horizontal_edge, "原稿第 257 行：水平边 $1/\\sinh$"⟩,
  ⟨`LinearVolumeBound.run_sum_le, `LinearVolumeBound.contour_length_le, "原稿第 257 行：轮廓总长"⟩,
  ⟨`LinearVolumeBound.sixjAbs_le_of_three_bounds, `LinearVolumeBound.run_sum_le, "原稿第 259 行：段归结为实函数上界"⟩,
  ⟨`LinearVolumeBound.sixjAbs_le_of_three_bounds, `LinearVolumeBound.racah_sum_decomp, "原稿第 199 行：留出孤立项、分解成极大段"⟩,
  ⟨`LinearVolumeBound.sixjAbs_le_of_three_bounds, `LinearVolumeBound.log_racahTerm_estimate_reduced, "原稿第 262 行：$\\rho=1$ 时孤立实轴项"⟩,
  ⟨`LinearVolumeBound.sixjAbs_le_of_three_bounds, `LinearVolumeBound.seg_left_end_near, "原稿第 201 行：端点处有角在 $2\\varepsilon$ 内"⟩,
  ⟨`LinearVolumeBound.sixjAbs_le_of_three_bounds, `LinearVolumeBound.seg_right_end_near, "原稿第 201 行：端点处有角在 $2\\varepsilon$ 内"⟩
]

/-- 去掉 `private` 改写，得到源码里写的名字。 -/
def sourceName (n : Name) : Name := (privateToUserName? n).getD n

/-- 源码名对应的环境全名。普通声明就是它自己；`private` 声明要在环境里找。找不到返回 `none`。 -/
def resolve (env : Environment) (u : Name) : Option Name :=
  if env.contains u then some u
  else env.constants.fold (init := none) fun acc n _ =>
    match acc with
    | some _ => acc
    | none => if privateToUserName? n == some u then some n else none

/-- 从 `root` 出发的依赖闭包。依赖取类型与证明体里出现的常量，只走 `LinearVolumeBound` 之下的声明。 -/
def closureOf (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[root]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let deps : Array Name := match env.find? n with
      | none => #[]
      | some ci => ci.type.getUsedConstants ++
          ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
    for c in deps do
      if (!seen.contains c) && ((sourceName c).getRoot == `LinearVolumeBound) then
        todo := todo.push c
  return seen

/-- 逐条检查断言。失败的全部列出，有一条不成立就报错。 -/
elab "#path_audit" : command => do
  let env ← getEnv
  let roots := pathClaims.map (·.root) |>.eraseDups
  let closures : NameMap NameSet := roots.foldl (init := {}) fun m r =>
    match resolve env r with
    | some rf => m.insert r (closureOf env rf)
    | none => m
  let mut problems : Array String := #[]
  for c in pathClaims do
    match closures.find? c.root, resolve env c.step with
    | none, _ => problems := problems.push s!"找不到主定理 `{c.root}`"
    | some _, none => problems := problems.push s!"找不到引理 `{c.step}`（{c.origin}）"
    | some cl, some s =>
      unless cl.contains s do
        problems := problems.push s!"`{c.root}` 的依赖闭包里没有 `{c.step}`（{c.origin}）"
  if problems.isEmpty then
    logInfo m!"论证路径检查通过：{pathClaims.length} 条断言"
  else
    throwError m!"论证路径检查发现 {problems.size} 个问题：\n{"\n".intercalate problems.toList}"

end PathAudit

#path_audit
