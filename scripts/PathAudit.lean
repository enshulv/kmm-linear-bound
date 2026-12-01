import LinearVolumeBound
import Lean

/-!
# 论证路径回归门

原稿的每个主要结论都应经过原稿指定的前置步骤。机器检查的是依赖闭包：根 `root` 的闭包
（沿陈述与证明体里出现的常量展开，只走 `LinearVolumeBound` 之下的声明）里必须含有 `step`。
闭包不含某一步，说明证明已经换了路线，即使结论仍然成立。

门的强度有四处限制。第一，一条断言只表达「闭包里有这一步」，不表达这一步怎样被使用：一个步骤有多处引用时，
表里只钉住至少一处，其余引用处改道时门不报。第二，结构自检（`#path_audit` 的第二段）只检查每个根的可达性：
每个根要么能从 `main_theorem` 沿断言走到，要么在 `offMainChainRoots` 白名单里。它不检查断言的数学内容。
第三，表的覆盖不均匀，也不求全。表里列的是原稿步骤的一部分：第 3 节加强分支、第 5 至 7 节的一批步骤与汇总，
以及第 2、4、4′、8、9 节的命题、引理一级和表中点名的若干步骤。表外的原稿步骤，主链改道时门不会报。第四，反向断言（`forbidClaims`）只表达「闭包里不含这一步」，用来钉住「某个做法不得再出现」，例如某个求值的旧做法。它只对表里列出的（根，名字）组合起作用：根改用表外的做法，或名字换了，门不报。

断言清单是下面的 `pathClaims` 一张表，每行一条。`origin` 写原稿位置或这一步的用途，报错时用来对照。
加一条就加一行。`root` 与 `step` 写源码里的名字，`private` 声明也写源码名。反向断言清单是 `forbidClaims`，格式与 `pathClaims` 相同，语义相反：`step` 不得出现在 `root` 的依赖闭包里。
任何一行不成立、找不到名字、或某个根既不在主链上也不在白名单里，命令报错，`lake env lean` 的退出码非 0。反向断言的闭包里含了被禁的名字，同样报错；反向断言的根或被禁的名字找不到，也报错。
白名单的每一项必须能解析、必须是某条断言的根、必须不在 `main_theorem` 的依赖闭包里，否则同样报错。
在项目根目录跑：`lake env lean scripts/PathAudit.lean`。
-/

open Lean Elab Command

namespace PathAudit

/-- 一条路径断言：根 `root` 的依赖闭包里必须含 `step`。 -/
structure Claim where
  root : Name
  step : Name
  origin : String

structure ForbidClaim where
  root : Name
  step : Name
  origin : String

/-- 断言清单。 -/
def pathClaims : List Claim := [
  ⟨`LinearVolumeBound.prop51_one, `LinearVolumeBound.JFn_le_MConst, "原稿第 385、394 行：$J\\le M$"⟩,
  ⟨`LinearVolumeBound.prop51_one, `LinearVolumeBound.GFn_taylor_row_two, "原稿第 392 行：驻点处的二阶 Taylor 展开"⟩,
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
  ⟨`LinearVolumeBound.prop51_three_le_cStar, `LinearVolumeBound.bFn_le_max_of_cot_sq_lt, "原稿第 413 行：分子恒正，单峰"⟩,
  ⟨`LinearVolumeBound.prop51_three_le_cStar, `LinearVolumeBound.cot_quadratic_pos, "原稿第 413 行：分子的二次式为正"⟩,
  ⟨`LinearVolumeBound.prop51_three_le_cStar, `LinearVolumeBound.cubic_shape, "原稿第 422 行：三次式的凹性与单调性"⟩,
  ⟨`LinearVolumeBound.prop51_three_le_cStar, `LinearVolumeBound.bFn_stationary_eq, "原稿第 422 行：带内驻点 $s=t$"⟩,
  ⟨`LinearVolumeBound.prop51_three, `LinearVolumeBound.GFn_taylor_row_two, "原稿第 392 行：驻点处的二阶 Taylor 展开"⟩,
  ⟨`LinearVolumeBound.prop51_three, `LinearVolumeBound.GFn_second_partials_le, "原稿第 392 行：二阶偏导的界"⟩,
  ⟨`LinearVolumeBound.cStar_lt, `LinearVolumeBound.JFn_le_MConst, "原稿第 385、394 行：$J\\le M$"⟩,
  ⟨`LinearVolumeBound.cStar_lt, `LinearVolumeBound.GFn_taylor_row_two, "原稿第 392 行：驻点处的二阶 Taylor 展开"⟩,
  ⟨`LinearVolumeBound.cStar_lt, `LinearVolumeBound.GFn_second_partials_le, "原稿第 392 行：二阶偏导的界"⟩,
  ⟨`LinearVolumeBound.cStar_lt, `LinearVolumeBound.GFn_rational_point_gt_413, "原稿第 577 行：$C_*>4.13$ 的有理点"⟩,
  ⟨`LinearVolumeBound.cStar_gt, `LinearVolumeBound.GFn_rational_point_gt_413, "原稿第 577 行：$C_*>4.13$ 的有理点"⟩,
  ⟨`LinearVolumeBound.cStar_gt, `LinearVolumeBound.cStar_gt_of_GFn_rational_point, "原稿第 577 行：由有理点推出 $C_*>4.13$"⟩,
  ⟨`LinearVolumeBound.GFn_taylor_row_two, `LinearVolumeBound.s5b_mem_Ioo_segment, "原稿第 392 行：驻点到 $(0.830,1.728)$ 的线段留在表内矩形里"⟩,
  ⟨`LinearVolumeBound.GFn_taylor_row_two, `LinearVolumeBound.s5b_quad_abs_le, "原稿第 392 行：二阶余项的界 $(18+24+16)\\cdot10^{-6}$"⟩,
  ⟨`LinearVolumeBound.GFn_taylor_row_two, `LinearVolumeBound.s5n2_taylor_unit, "原稿第 392 行：沿线段的一元二阶 Taylor 余项（只守此步仍在路径上，不区分新旧证法）"⟩,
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
  ⟨`LinearVolumeBound.hFn_tail_le, `LinearVolumeBound.s3b2_tail_u_le, "原稿第 225 行：换元 $v=hu$ 后末项被积式的界"⟩,
  ⟨`LinearVolumeBound.hFn_tail_le, `LinearVolumeBound.s3b2_kernel_u_le, "原稿第 225 行：$\\int_0^\\infty u/(e^{2\\pi u}-1)\\,du$ 有限（由 $e^x-1\\ge xe^{x/2}$）"⟩,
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
  ⟨`LinearVolumeBound.sixjAbs_le_of_three_bounds, `LinearVolumeBound.seg_left_end_near, "原稿第 201 行：端点处有角在 $2\\epsilon$ 内"⟩,
  ⟨`LinearVolumeBound.sixjAbs_le_of_three_bounds, `LinearVolumeBound.seg_right_end_near, "原稿第 201 行：端点处有角在 $2\\epsilon$ 内"⟩,
  -- 第 6 节低径向段（6b-1）
  ⟨`LinearVolumeBound.eRho_zero_lt, `LinearVolumeBound.sum_lob_eq_sum_matchings, "原稿第 466 行：拆为四个循环匹配"⟩,
  ⟨`LinearVolumeBound.eRho_zero_lt, `LinearVolumeBound.isCompact_gSlice, "原稿第 466 行：给定总和的紧切片（同第 4 节）"⟩,
  ⟨`LinearVolumeBound.eRho_zero_lt, `LinearVolumeBound.sin_eq_of_isMaxOn_slice, "原稿第 466 行：非端点坐标导数相同"⟩,
  ⟨`LinearVolumeBound.eRho_zero_lt, `LinearVolumeBound.sum_lob_le_of_sin_eq, "原稿第 466 行：删去互补角后逐一核验"⟩,
  ⟨`LinearVolumeBound.eRho_zero_lt, `LinearVolumeBound.neg_sum_lob_le_of_sum_mem, "原稿第 466 行：取补角得负和"⟩,
  ⟨`LinearVolumeBound.eRho_zero_lt, `LinearVolumeBound.lobachevsky_pi_div_four_lt_three_terms, "原稿第 466 行：$\\Lambda(\\pi/4)<(1-1/9+1/25)/2$"⟩,
  ⟨`LinearVolumeBound.eRho_zero_lt, `LinearVolumeBound.s6b8_two_mul_le_nine, "原稿第 466 行：同一交错级数截在 $1/9^2$，补严格号用"⟩,
  ⟨`LinearVolumeBound.eRho_low_lt, `LinearVolumeBound.eRho_zero_lt, "原稿第 466 行：$E_0<93/25$"⟩,
  ⟨`LinearVolumeBound.eRho_low_lt, `LinearVolumeBound.lobachevskyRho_interp_le, "原稿第 468 行：逐项减去端点线性插值"⟩,
  ⟨`LinearVolumeBound.eRho_low_lt, `LinearVolumeBound.eRho_interp_le, "原稿第 471 行：插值不等式"⟩,
  ⟨`LinearVolumeBound.eRho_low_lt, `LinearVolumeBound.convexOn_dilog, "原稿第 474 行：$\\mathrm{Li}_2$ 在 $[0,3/4]$ 上凸"⟩,
  ⟨`LinearVolumeBound.eRho_low_lt, `LinearVolumeBound.dilog_slope_half, "原稿第 474 行：切线斜率 $2\\log 2$"⟩,
  ⟨`LinearVolumeBound.eRho_low_lt, `LinearVolumeBound.dilog_tangent_le, "原稿第 474 行：$1/2$ 处切线"⟩,
  ⟨`LinearVolumeBound.eRho_low_lt, `LinearVolumeBound.eRho_low_le_max, "原稿第 477 行：仿射函数只检视两端点"⟩,
  ⟨`LinearVolumeBound.eRho_low_lt, `LinearVolumeBound.eRho_eq_avg_fRho, "原稿第 480 行：按列展开"⟩,
  ⟨`LinearVolumeBound.eRho_low_lt, `LinearVolumeBound.lemma_7_1, "原稿第 480 行：$E_{3/4}$ 由引理 7.1"⟩,
  ⟨`LinearVolumeBound.eRho_low_lt, `LinearVolumeBound.dilog_half_ge_partial, "原稿第 480 行：$\\mathrm{Li}_2(1/2)$ 取前七项"⟩,
  ⟨`LinearVolumeBound.eRho_low_lt, `LinearVolumeBound.dilog_three_quarters_le_partial, "原稿第 480 行：$\\mathrm{Li}_2(3/4)$ 前十项加尾项"⟩,
  ⟨`LinearVolumeBound.eRho_low_lt, `LinearVolumeBound.hasSum_log_two, "原稿第 480 行：$\\log 2$ 的级数"⟩,
  ⟨`LinearVolumeBound.eRho_low_lt, `LinearVolumeBound.log_two_partial_bounds, "原稿第 480 行：$\\log 2$ 前四项加几何余项"⟩,
  -- 第 6 节 π-端角（6a）
  ⟨`LinearVolumeBound.eRho_lt_of_pi_end, `LinearVolumeBound.lobachevskyRho_le_lobPlus, "原稿第 447 行：$\\Lambda_\\rho\\le\\Lambda_+$"⟩,
  ⟨`LinearVolumeBound.eRho_lt_of_pi_end, `LinearVolumeBound.lobRhoRadial_nonneg, "原稿第 447 行：径向导数符号由 $\\sin2t$ 决定（非负）"⟩,
  ⟨`LinearVolumeBound.eRho_lt_of_pi_end, `LinearVolumeBound.lobRhoRadial_nonpos, "原稿第 447 行：径向导数符号由 $\\sin2t$ 决定（非正）"⟩,
  ⟨`LinearVolumeBound.eRho_lt_of_pi_end, `LinearVolumeBound.lobachevskyRho_zero, "原稿第 447 行：端点值 $\\Lambda_0=0$"⟩,
  ⟨`LinearVolumeBound.eRho_lt_of_pi_end, `LinearVolumeBound.lobachevskyRho_one, "原稿第 447 行：端点值 $\\Lambda_1=\\Lambda$"⟩,
  ⟨`LinearVolumeBound.eRho_lt_of_pi_end, `LinearVolumeBound.eRho_pi_end_eq, "原稿第 449 行：十二项平均"⟩,
  ⟨`LinearVolumeBound.eRho_lt_of_pi_end, `LinearVolumeBound.four_lobPlus_sub, "原稿第 449 行：$4\\Lambda_+-2\\Lambda=2|\\Lambda|$"⟩,
  ⟨`LinearVolumeBound.eRho_lt_of_pi_end, `LinearVolumeBound.concaveOn_lobachevsky, "原稿第 456 行：$\\Lambda$ 在 $[0,\\pi/2]$ 上凹"⟩,
  ⟨`LinearVolumeBound.eRho_lt_of_pi_end, `LinearVolumeBound.three_lob_add_two_lob_le, "原稿第 456 行：$3\\Lambda(s)+2\\Lambda(t)\\le6\\Lambda(w/2)$"⟩,
  ⟨`LinearVolumeBound.eRho_lt_of_pi_end, `LinearVolumeBound.gDeriv_deriv_sign, "原稿第 456、290 行：$g'$ 先增后减（由 $g''$ 的符号）"⟩,
  ⟨`LinearVolumeBound.eRho_lt_of_pi_end, `LinearVolumeBound.gDeriv_two_pi_div_three, "原稿第 456 行：$g'(2\\pi/3)=\\lambda$"⟩,
  ⟨`LinearVolumeBound.eRho_lt_of_pi_end, `LinearVolumeBound.gFun_sub_le_max, "原稿第 456 行：$g-\\lambda w$ 的最大值取于 $0$ 或 $2\\pi/3$"⟩,
  ⟨`LinearVolumeBound.eRho_lt_of_pi_end, `LinearVolumeBound.three_gFun_two_pi_div_three, "原稿第 456 行：$3g(2\\pi/3)=8A$"⟩,
  ⟨`LinearVolumeBound.eRho_lt_of_pi_end, `LinearVolumeBound.piEndQ_first_terms_le, "原稿第 457 行：前三项和至多 $5A$"⟩,
  ⟨`LinearVolumeBound.eRho_lt_of_pi_end, `LinearVolumeBound.lobachevsky_nonneg_of_mem_pi, "原稿第 457 行：$\\pi\\le w\\le3\\pi/2$ 时 $-\\Lambda(w)\\le0$"⟩,
  ⟨`LinearVolumeBound.eRho_lt_of_pi_end, `LinearVolumeBound.lobPlus_eq_zero_of_mem, "原稿第 458 行：$s\\ge\\pi/2$ 时 $\\Lambda_+(s)=0$"⟩,
  ⟨`LinearVolumeBound.eRho_lt_of_pi_end, `LinearVolumeBound.lam_mul_ge_of_ge, "原稿第 458 行：$t\\ge2\\pi/3$ 时 $\\lambda t\\ge\\pi/3>2A$"⟩,
  ⟨`LinearVolumeBound.eRho_lt_of_pi_end, `LinearVolumeBound.abs_lob_chain, "原稿第 458 行：$2|\\Lambda(t)|\\le2(t-\\pi/2)\\log2\\le(t/2)\\log2<\\lambda t$"⟩,
  ⟨`LinearVolumeBound.eRho_lt_of_pi_end, `LinearVolumeBound.piEndH_le_mid, "原稿第 458、290 行：最大点定在 $[3\\pi/4,5\\pi/6]$"⟩,
  ⟨`LinearVolumeBound.eRho_lt_of_pi_end, `LinearVolumeBound.piEndH_le_tangent, "原稿第 458 行：$3\\pi/4$ 处切线控制"⟩,
  ⟨`LinearVolumeBound.eRho_lt_of_pi_end, `LinearVolumeBound.tangent_at_five_pi_div_six, "原稿第 458 行：切线在 $5\\pi/6$ 处的值 $6C-(\\pi/4)\\log(3/2)$"⟩,
  ⟨`LinearVolumeBound.eRho_lt_of_pi_end, `LinearVolumeBound.concaveOn_piEndH, "原稿第 458 行：$h_1$ 在 $[\\pi/2,\\pi]$ 上凹"⟩,
  ⟨`LinearVolumeBound.eRho_lt_of_pi_end, `LinearVolumeBound.piEndH_deriv_values, "原稿第 458 行：$h_1'(3\\pi/4)>0$、$h_1'(5\\pi/6)<0$"⟩,
  ⟨`LinearVolumeBound.piEndH_le_mid, `LinearVolumeBound.concaveOn_piEndH, "原稿第 458 行：最大点定位经 $h_1$ 的凹性"⟩,
  ⟨`LinearVolumeBound.piEndH_le_mid, `LinearVolumeBound.piEndH_deriv_values, "原稿第 458 行：最大点定位经 $h_1'(3\\pi/4)>0$、$h_1'(5\\pi/6)<0$"⟩,
  ⟨`LinearVolumeBound.piEndH_le_tangent, `LinearVolumeBound.concaveOn_piEndH, "原稿第 458 行：切线控制经 $h_1$ 的凹性"⟩,
  -- 第 6 节高径向段与引理 6.1（6b-2）
  ⟨`LinearVolumeBound.lemma_6_1, `LinearVolumeBound.eRho_eq_avg_gRho, "原稿第 485 行：十二项平均"⟩,
  ⟨`LinearVolumeBound.lemma_6_1, `LinearVolumeBound.s6b2_two_mul_lobRhoRadial, "原稿第 494 行：径向导数恒等式"⟩,
  ⟨`LinearVolumeBound.lemma_6_1, `LinearVolumeBound.gRho_sub_GFn, "原稿第 497 行：$G_\\rho-G$ 的积分式"⟩,
  ⟨`LinearVolumeBound.gRho_sub_GFn, `LinearVolumeBound.s6b2_lobRho_sub_lob, "原稿第 494–497 行：径向导数恒等式在 $w\\in[\\rho,1]$ 上积分，再换元 $x=-\\log w$"⟩,
  ⟨`LinearVolumeBound.s6b2_lobRho_sub_lob, `LinearVolumeBound.s6b2_lobRho_one_sub_eq_integral, "原稿第 494 行：「将径向导数恒等式 $2w\\partial_w\\Lambda_w(\\theta)=\\pi/2-\\theta-A_{-\\log w}(\\theta)$ 从 $\\rho$ 积分至 $1$」"⟩,
  ⟨`LinearVolumeBound.lemma_6_1, `LinearVolumeBound.continuousOn_lobachevskyRho_radial, "原稿第 497 行：积分至 $\\rho=1$ 端的连续性"⟩,
  ⟨`LinearVolumeBound.lemma_6_1, `LinearVolumeBound.aX_le, "原稿第 500 行：$A_x\\le\\min(\\pi/2,(\\cot\\theta)_+x/2)$"⟩,
  ⟨`LinearVolumeBound.lemma_6_1, `LinearVolumeBound.continuous_gRho_pair, "原稿第 500 行：端点由连续性覆盖"⟩,
  ⟨`LinearVolumeBound.lemma_6_1, `LinearVolumeBound.gRho_le_case_low, "原稿第 501 行：$G_\\rho\\le7U$"⟩,
  ⟨`LinearVolumeBound.lemma_6_1, `LinearVolumeBound.integral_aX_div_le, "原稿第 502 行：积分项除以 $D$ 的界"⟩,
  ⟨`LinearVolumeBound.lemma_6_1, `LinearVolumeBound.cot_pi_div_twelve, "原稿第 502 行：$\\cot(\\pi/12)=2+\\sqrt3$"⟩,
  ⟨`LinearVolumeBound.lemma_6_1, `LinearVolumeBound.prop51_two, "原稿第 503 行：命题 5.1(2)"⟩,
  ⟨`LinearVolumeBound.lemma_6_1, `LinearVolumeBound.lob_sub_lob_add_le_mvt, "原稿第 504 行：由 $\\Lambda'\\ge-\\ell_2$ 的中值不等式（跨过 $\\pi$ 处拆段）"⟩,
  ⟨`LinearVolumeBound.lemma_6_1, `LinearVolumeBound.GFn_le_case_t_small, "原稿第 504 行：$G\\le5U+(3\\ell_2+4u)t$"⟩,
  ⟨`LinearVolumeBound.GFn_le_case_t_small, `LinearVolumeBound.lob_sub_lob_add_le_mvt, "原稿第 504 行：$\\Lambda(s)-\\Lambda(s+t)\\le\\ell_2t$ 的中值不等式版"⟩,
  ⟨`LinearVolumeBound.lob_sub_lob_add_le_mvt, `LinearVolumeBound.hasDerivAt_lobachevsky, "原稿第 504 行：由 $\\Lambda'\\ge-\\ell_2$ 用中值定理"⟩,
  ⟨`LinearVolumeBound.lemma_6_1, `LinearVolumeBound.eq_sStar_tStar_of_GFn_eq, "原稿第 506 行：$G$ 的唯一全局极大点"⟩,
  ⟨`LinearVolumeBound.lemma_6_1, `LinearVolumeBound.three_sStar_add_four_tStar_lt, "原稿第 506 行：$3s_*+4t_*<9.409<3\\pi$"⟩,
  ⟨`LinearVolumeBound.lemma_6_1, `LinearVolumeBound.isCompact_zero_end_set, "原稿第 506 行：紧集上连续函数取最大值"⟩,
  ⟨`LinearVolumeBound.lemma_6_1, `LinearVolumeBound.continuousOn_eRho, "原稿第 506、575 行：联合连续性"⟩,
  -- 第 7 节代数（7a）
  ⟨`LinearVolumeBound.stationary_rFn_eq_zero, `LinearVolumeBound.stationary_U_eq, "原稿第 525 行：$U=(w^2-\\delta)/\\rho$"⟩,
  ⟨`LinearVolumeBound.stationary_rFn_eq_zero, `LinearVolumeBound.stationary_quadQ, "原稿第 525 行：$Q=0$"⟩,
  ⟨`LinearVolumeBound.stationary_rFn_eq_zero, `LinearVolumeBound.four_sin_sq_eq_wSt_mul_bSt_sq, "原稿第 522 行：$V=wb^2$"⟩,
  ⟨`LinearVolumeBound.stationary_rFn_eq_zero, `LinearVolumeBound.heronP_sin_eq_zero, "原稿第 531 行：$P=0$"⟩,
  ⟨`LinearVolumeBound.stationary_rFn_eq_zero, `LinearVolumeBound.heronP_reduce, "原稿第 534 行：用 $Q=0$ 降次"⟩,
  ⟨`LinearVolumeBound.stationary_rFn_eq_zero, `LinearVolumeBound.resultant_eq_zero, "原稿第 534 行：结式因子"⟩,
  ⟨`LinearVolumeBound.stationary_rFn_eq_zero, `LinearVolumeBound.resultant_eq_rFn, "原稿第 534–540 行：结式化为 $R(w)$"⟩,
  ⟨`LinearVolumeBound.stationary_wSt_mem, `LinearVolumeBound.three_sixteenths_le_cube_of_quadQ, "原稿第 543 行：判别式非负"⟩,
  ⟨`LinearVolumeBound.stationary_wSt_mem, `LinearVolumeBound.half_lt_of_three_sixteenths_le_cube, "原稿第 543 行：$w>1/2$"⟩,
  ⟨`LinearVolumeBound.stationary_wSt_mem, `LinearVolumeBound.le_seven_fourths_of_U_le, "原稿第 543 行：由 $U\\le4$ 得 $w\\le7/4$"⟩,
  ⟨`LinearVolumeBound.rFn_root_unique_low, `LinearVolumeBound.signVariations_descPolyLow, "原稿第 543 行：Descartes，左区间符号串"⟩,
  ⟨`LinearVolumeBound.rFn_root_unique_low, `LinearVolumeBound.descPolyLow_eval, "原稿第 543 行：左区间变换"⟩,
  ⟨`LinearVolumeBound.rFn_root_unique_low, `LinearVolumeBound.s7a_pos_root_eq_of_signVariations_eq_one, "原稿第 543 行：Descartes 至多一根"⟩,
  ⟨`LinearVolumeBound.rFn_root_unique_high, `LinearVolumeBound.signVariations_descPolyHigh, "原稿第 543 行：Descartes，右区间符号串"⟩,
  ⟨`LinearVolumeBound.rFn_root_unique_high, `LinearVolumeBound.descPolyHigh_eval, "原稿第 543 行：右区间变换"⟩,
  ⟨`LinearVolumeBound.rFn_root_mem, `LinearVolumeBound.rFn_root_unique_low, "原稿第 543 行：左开区间恰一根"⟩,
  ⟨`LinearVolumeBound.rFn_root_mem, `LinearVolumeBound.rFn_root_unique_high, "原稿第 543 行：右开区间恰一根"⟩,
  ⟨`LinearVolumeBound.not_isLocalMax_fRho, `LinearVolumeBound.s5b_not_isLocalMax_of_deriv_neg_left, "原稿第 520 行：同第 5 节单侧导数判据"⟩,
  ⟨`LinearVolumeBound.not_isLocalMax_fRho, `LinearVolumeBound.s7a_hasDerivAt_fRho_fst, "原稿第 520、522 行：$\\partial_sF$"⟩,
  ⟨`LinearVolumeBound.not_isLocalMin_fRho, `LinearVolumeBound.not_isLocalMax_fRho, "原稿第 520 行：极小由奇对称化为极大"⟩,
  ⟨`LinearVolumeBound.not_isLocalMin_fRho, `LinearVolumeBound.fRho_pi_sub_pi_sub, "原稿第 520 行：奇对称"⟩,
  ⟨`LinearVolumeBound.hasDerivAt_fRho_snd, `LinearVolumeBound.hasDerivAt_lobachevskyRho, "原稿第 522 行：$\\Lambda_\\rho'$"⟩,
  ⟨`LinearVolumeBound.heronP_sin_eq_zero, `LinearVolumeBound.triangle_sides, "原稿第 528 行：外接圆半径为 1 的三角形，边长 $\\sqrt U,\\sqrt V,\\sqrt w$"⟩,
  ⟨`LinearVolumeBound.heronP_sin_eq_zero, `LinearVolumeBound.heron_area_sq, "原稿第 528、531 行：Heron 面积公式"⟩,
  ⟨`LinearVolumeBound.heronP_sin_eq_zero, `LinearVolumeBound.area_eq_prod_div_four, "原稿第 528、531 行：面积等于三边积除以 4"⟩,
  -- 第 7 节数值与引理 7.1（7b）
  ⟨`LinearVolumeBound.lemma_7_1, `LinearVolumeBound.isMaxOn_fRho_cases, "原稿第 518–520 行：最大点在边界上或是内部驻点"⟩,
  ⟨`LinearVolumeBound.lemma_7_1, `LinearVolumeBound.not_isLocalMax_fRho, "原稿第 520 行：直线 $s+t=\\pi$ 的内部无极值"⟩,
  ⟨`LinearVolumeBound.lemma_7_1, `LinearVolumeBound.abs_fRho_le_of_le, "原稿第 520 行：由奇对称控制绝对值"⟩,
  ⟨`LinearVolumeBound.lemma_7_1, `LinearVolumeBound.fRho_pi_sub_pi_sub, "原稿第 520 行：由奇对称性 $F_\\rho(\\pi-s,\\pi-t)=-F_\\rho(s,t)$"⟩,
  ⟨`LinearVolumeBound.lemma_7_1, `LinearVolumeBound.isInteriorStationaryF_pi_sub, "原稿第 528 行：补角对称，设 $s+t\\in(0,\\pi)$"⟩,
  ⟨`LinearVolumeBound.lemma_7_1, `LinearVolumeBound.stationary_wSt_mem, "原稿第 543 行：$w$ 的取值范围"⟩,
  ⟨`LinearVolumeBound.lemma_7_1, `LinearVolumeBound.rFn_root_mem, "原稿第 543 行：Descartes 符号法则定根"⟩,
  ⟨`LinearVolumeBound.lemma_7_1, `LinearVolumeBound.stationary_row_one_branch, "原稿第 545、549 行：第一行保留 $b_-$"⟩,
  ⟨`LinearVolumeBound.lemma_7_1, `LinearVolumeBound.heronP_bPlus_row_one, "原稿第 545、549 行：第一行增根 $b_+$ 的 $P\\in(2,3)$"⟩,
  ⟨`LinearVolumeBound.lemma_7_1, `LinearVolumeBound.stationary_row_two_branch, "原稿第 545、550 行：第二行保留 $b_+$"⟩,
  ⟨`LinearVolumeBound.lemma_7_1, `LinearVolumeBound.heronP_bMinus_row_two, "原稿第 545、550 行：第二行增根 $b_-$ 的 $P\\in(-1,-0.7)$"⟩,
  ⟨`LinearVolumeBound.lemma_7_1, `LinearVolumeBound.cos_eq_law_of_cosines, "原稿第 545 行：余弦定理定位驻角"⟩,
  ⟨`LinearVolumeBound.lemma_7_1, `LinearVolumeBound.rFn_bracket_row_one, "原稿第 552 行：第一行把根夹窄"⟩,
  ⟨`LinearVolumeBound.lemma_7_1, `LinearVolumeBound.s7b_row_two_interval_wide, "原稿第 550–552 行：第二行在 $w\\in(1.323,1.324)$ 上的区间运算（不夹根）"⟩,
  ⟨`LinearVolumeBound.lemma_7_1, `LinearVolumeBound.abs_sEight_sub_le, "原稿第 552 行：八项截断误差"⟩,
  ⟨`LinearVolumeBound.lemma_7_1, `LinearVolumeBound.row_two_centre_sum, "原稿第 550 行：第二行中心截断和"⟩,
  ⟨`LinearVolumeBound.lemma_7_1, `LinearVolumeBound.row_two_components, "原稿第 554–559 行：第二行各分量区间"⟩,
  ⟨`LinearVolumeBound.row_two_components, `LinearVolumeBound.s7a_sin_reduce_taylor15, "原稿第 561 行：正弦归约到 $[-\\pi/2,\\pi/2]$ 后用十五次 Taylor"⟩,
  ⟨`LinearVolumeBound.row_two_components, `LinearVolumeBound.sEight_849, "原稿第 554 至 559 行：第二行分量含 $S_8(0.849)$"⟩,
  ⟨`LinearVolumeBound.row_two_components, `LinearVolumeBound.s7b_sEight_1680, "原稿第 554 至 559 行：第二行分量含 $S_8(1.680)$"⟩,
  ⟨`LinearVolumeBound.row_one_centre_sum, `LinearVolumeBound.s7b_sEight_2603, "原稿第 549 行：第一行中心截断和含 $S_8(2.603)$"⟩,
  ⟨`LinearVolumeBound.row_one_centre_sum, `LinearVolumeBound.s7b_sEight_0038, "原稿第 549 行：第一行中心截断和含 $S_8(0.038)$"⟩,
  ⟨`LinearVolumeBound.edge_value_at_rational, `LinearVolumeBound.s7b_sEight_0472, "原稿第 571 行：$4(S_8(0.472)-2\\Lambda(0.472))$ 的区间含 $S_8(0.472)$"⟩,
  ⟨`LinearVolumeBound.sEight_849, `LinearVolumeBound.s7a_sin_reduce_taylor15, "原稿第 561 行：$S_8$ 的正弦归约到 $[-\\pi/2,\\pi/2]$ 后用十五次 Taylor"⟩,
  ⟨`LinearVolumeBound.s7b_sEight_1680, `LinearVolumeBound.s7a_sin_reduce_taylor15, "原稿第 561 行：$S_8$ 的正弦归约到 $[-\\pi/2,\\pi/2]$ 后用十五次 Taylor"⟩,
  ⟨`LinearVolumeBound.s7b_sEight_2603, `LinearVolumeBound.s7a_sin_reduce_taylor15, "原稿第 561 行：$S_8$ 的正弦归约到 $[-\\pi/2,\\pi/2]$ 后用十五次 Taylor"⟩,
  ⟨`LinearVolumeBound.s7b_sEight_0038, `LinearVolumeBound.s7a_sin_reduce_taylor15, "原稿第 561 行：$S_8$ 的正弦归约到 $[-\\pi/2,\\pi/2]$ 后用十五次 Taylor"⟩,
  ⟨`LinearVolumeBound.s7b_sEight_0472, `LinearVolumeBound.s7a_sin_reduce_taylor15, "原稿第 561 行：$S_8$ 的正弦归约到 $[-\\pi/2,\\pi/2]$ 后用十五次 Taylor"⟩,
  ⟨`LinearVolumeBound.lemma_7_1, `LinearVolumeBound.row_one_centre_sum, "原稿第 549 行：第一行中心截断和"⟩,
  ⟨`LinearVolumeBound.lemma_7_1, `LinearVolumeBound.row_one_partials_lt, "原稿第 561 行：$|F_s|<11$、$|F_t|<18$"⟩,
  ⟨`LinearVolumeBound.lemma_7_1, `LinearVolumeBound.row_one_rect_logs, "原稿第 561 行：矩形内的两个对数界"⟩,
  ⟨`LinearVolumeBound.lemma_7_1, `LinearVolumeBound.row_two_taylor, "原稿第 563–566 行：驻点处的二阶 Taylor 展开"⟩,
  ⟨`LinearVolumeBound.lemma_7_1, `LinearVolumeBound.s5n2_taylor_unit, "原稿第 566 行：一元二阶 Taylor 余项"⟩,
  ⟨`LinearVolumeBound.lemma_7_1, `LinearVolumeBound.abs_second_deriv_lobachevskyRho_le, "原稿第 563 行：$|\\Lambda_\\rho''|\\le24$"⟩,
  ⟨`LinearVolumeBound.lemma_7_1, `LinearVolumeBound.row_two_rect_cot, "原稿第 563 行：$|\\cot t|,|\\cot(s+t)|<3$"⟩,
  ⟨`LinearVolumeBound.lemma_7_1, `LinearVolumeBound.taylor_const_lt, "原稿第 566 行：余项常数 $<1/800$"⟩,
  ⟨`LinearVolumeBound.lemma_7_1, `LinearVolumeBound.row_two_final_num, "原稿第 569 行：$3.934+1/800+7/500<79/20$"⟩,
  ⟨`LinearVolumeBound.lemma_7_1, `LinearVolumeBound.edge_stationary_cases, "原稿第 571 行：边界驻点 $y^4=\\delta+\\rho y^2$ 的锐角解"⟩,
  ⟨`LinearVolumeBound.lemma_7_1, `LinearVolumeBound.edge_acute_close, "原稿第 571 行：锐角解与 $0.472$ 相差不到 $1/1000$"⟩,
  ⟨`LinearVolumeBound.lemma_7_1, `LinearVolumeBound.edge_value_at_rational, "原稿第 571 行：$4(S_8(0.472)-2\\Lambda(0.472))$ 的区间"⟩,
  ⟨`LinearVolumeBound.lemma_7_1, `LinearVolumeBound.edge_deriv_lt, "原稿第 571 行：邻域内一阶导数 $<16$"⟩,
  ⟨`LinearVolumeBound.lemma_7_1, `LinearVolumeBound.fRho_edges_lt, "原稿第 571 行：两类边界上 $|F_\\rho|<27/10$"⟩,
  -- 汇总与定理 1.2
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.sixjAbs_le_of_three_bounds, "原稿第 579 至 581 行：加强后的命题 3.1 由第 3 节的三类实函数上界推出"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.threeRealBounds_cStar, "原稿第 577 行：逐一汇总第 3 节的三类估计"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.exists_eps_nearEdge_lt_cStar, "原稿第 575 行：由紧性与连续性得与 $r$ 无关的 $\\epsilon$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.isCompact_threePi_params, "原稿第 575 行：紧参数空间"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.lemma_6_1, "原稿第 575 行：第 6 节已证精确的 $0$-端角配置 $\\sup E_\\rho<C_*$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.eRho_lt_of_pi_end, "原稿第 575 行：精确的 $\\pi$-端角配置 $E_\\rho<41/10$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.lemma_7_1, "原稿第 512 行：低径向插值所用的 $\\rho=3/4$ 估计（经引理 6.1）"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.octaPhi_lt_prop41, "原稿第 577 行：命题 4.1 给出 $<4.10$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.eRho_exp_neg_six_lt, "原稿第 577 行：水平边 $E_{e^{-6}}<4.10$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.prop51_three_le_cStar, "原稿第 577 行：$S=4\\pi$ 含大角分支加强到 $\\le C_*$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.outer_three_lt_413, "原稿第 577 行：外侧三界均小于 $4.13$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.three_bFn_add_bFn_pi, "原稿第 435、577 行：$3b(s,t)+b(\\pi,t)-4\\pi u=G(s,t)\\le C_*$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.case_middle_le, "原稿第 433 行：中央区间最大值在 $z=\\pi$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.case_low_le_max, "原稿第 437 行：只需比较 $z=\\pi$ 与 $z=z_0$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.bFn_z0_antitoneOn, "原稿第 437 行：$b(z_0,t)$ 递减"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.octaPhi_le_cStar_of_large, "原稿第 439 行：逐列应用并四列取平均"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.octaPhi_eq_sum_bFn, "原稿第 439 行：$\\Phi=\\frac14\\sum b-4\\pi u$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.proposition_2_1, "原稿第 583 行：代入命题 2.1"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.abs_sum_qMin_eq_sixjAbs, "原稿第 175 行：截断把 $6j$-符号的模换成 `sixjAbs`"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.cStar_lt, "原稿第 799 行：$C_*<4.130682$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.cStar_mul_density_lt, "原稿第 799 行：$C_*\\cdot\\frac{103}{2E}<25000$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.proposition_9_1, "原稿第 802 行：命题 9.1"⟩,
  ⟨`LinearVolumeBound.cStar_mul_density_lt, `LinearVolumeBound.coreE_bound, "原稿第 799 行：$103/(2E)<6000$"⟩,
  -- 定理 1.2 沿用短版主定理的步骤
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.racahInner_eq_zero_of_le, "原稿第 175 行：$k\\ge r-1$ 时分子含因子 $[r]=0$ 的截断"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.aR_isPrimitiveRoot, "原稿第 95 行：所取的根是本原 $2r$ 次单位根（DKY 定理 1.1(2) 的前提）"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.symSixj_eq, "原稿第 97 行：面权开方分到两侧四面体"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.card_admissibleColorings_le, "原稿第 97 行：着色数至多 $r^{\\#\\text{边}}$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.b_ge_of_decomp, "原稿第 728 行：沿 $f$ 分解 $w$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.spatial_dist_sq_eq, "原稿第 607 行式 (8.1)：空间坐标差的范数"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.GeomStandard.gauss_bonnet_lens, "原稿第 744 行：透镜面积由 Gauss–Bonnet 推出，不是前提"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.GeomAuthor.lens_isosceles, "原稿第 744 行：由球面等腰三角形"⟩,
  -- 命题 3.1 原式（原稿第 157 至 161 行）不在主链上，白名单见 `offMainChainRoots`
  ⟨`LinearVolumeBound.proposition_3_1, `LinearVolumeBound.sixjAbs_le_cStar, "原稿第 259、577 行：原式由加强版命题 3.1 推出"⟩,
  ⟨`LinearVolumeBound.proposition_3_1, `LinearVolumeBound.cStar_lt, "原稿第 577 行：$C_*<4.130682$"⟩,
  -- 主链连接：`main_theorem` 直接钉住下列步骤，原稿位置取自同名根的既有行或其证明体
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.pFn_lattice, "原稿第 225 行：$p(hk)=|t_k|$ 经 $H$ 的格点和"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.hFn_lattice_sum, "原稿第 225 行：由有限区间 Abel–Plana 公式"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.fZero_lattice, "原稿第 217 行：$F_0(hk)=\\log|t_{k+1}/t_k|$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.fZero_deriv_bounded, "原稿第 217 行：$F_0'$ 在竖带内一致有界"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.hFn_tail_le, "原稿第 225 行：末尾积分一致为 $O(h)$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.cStar_gt, "原稿第 577 行：所用的 $C_*>4.13$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.eRho_zero_lt, "原稿第 466 行：$\\rho=0$ 时 $E_0$ 拆为四个循环匹配"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.eRho_low_lt, "原稿第 480 行：低径向段 $E_\\rho$ 的界"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.stationary_rFn_eq_zero, "原稿第 522 至 541 行：内部驻点满足 $R(w)=0$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.hasDerivAt_fRho_snd, "原稿第 522 行：$\\Lambda_\\rho'$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.heronP_sin_eq_zero, "原稿第 531 行：$P=0$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.s4c_chord_bound, "原稿第 728 行：沿 $f$ 分解 $w$ 得弦界 $\\lvert be-cf\\rvert\\le2p_0\\sin(\\vartheta/2)$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.helix_halfTurn_sSq, "原稿第 610 行：式 (8.1) 的等式部分"⟩,
  ⟨`LinearVolumeBound.run_sum_abs_eq, `LinearVolumeBound.pFn_lattice, "原稿第 225 行：段和的模经 $p(hk)=|t_k|$ 化为格点和"⟩,
  ⟨`LinearVolumeBound.eq_3_3, `LinearVolumeBound.fZero_deriv_bounded, "原稿第 217 行：$F_0'$ 一致有界"⟩,
  ⟨`LinearVolumeBound.lemma_6_1, `LinearVolumeBound.eRho_low_lt, "原稿第 468 至 480 行：低径向段的端点插值与 $\\mathrm{Li}_2$ 界"⟩,
  ⟨`LinearVolumeBound.lemma_7_1, `LinearVolumeBound.stationary_rFn_eq_zero, "原稿第 522 至 541 行：内部驻点满足 $R(w)=0$"⟩,
  ⟨`LinearVolumeBound.lemma_7_1, `LinearVolumeBound.hasDerivAt_fRho_snd, "原稿第 522 行：$\\Lambda_\\rho'$"⟩,
  -- 定理 1.2 的分段界：第 5 节各带、窄条与边界
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.b_band_one, "原稿第 426 行：$t\\in[0,\\pi/8]$ 时 $b\\le1.64$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.b_band_two, "原稿第 427 行：$t\\in[\\pi/8,\\pi/6]$ 时 $b\\le1.72$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.b_band_three, "原稿第 428 行：$t\\in[\\pi/6,\\pi/3]$ 时 $b\\le1.91$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.b_band_four, "原稿第 429 行：$t\\in[5\\pi/6,\\pi]$ 时 $b\\le1.64$"⟩,
  ⟨`LinearVolumeBound.b_band_one, `LinearVolumeBound.bFn_stationary_eq, "原稿第 422 行：带内驻点 $s=t$"⟩,
  ⟨`LinearVolumeBound.b_band_one, `LinearVolumeBound.bFn_le_max_of_cot_sq_lt, "原稿第 413 行：分子恒正，单峰"⟩,
  ⟨`LinearVolumeBound.b_band_one, `LinearVolumeBound.JFn_le_MConst, "原稿第 422 行：外边界由 $J$ 控制"⟩,
  ⟨`LinearVolumeBound.b_band_two, `LinearVolumeBound.bFn_stationary_eq, "原稿第 422 行：带内驻点 $s=t$"⟩,
  ⟨`LinearVolumeBound.b_band_two, `LinearVolumeBound.bFn_le_max_of_cot_sq_lt, "原稿第 413 行：分子恒正，单峰"⟩,
  ⟨`LinearVolumeBound.b_band_two, `LinearVolumeBound.JFn_le_MConst, "原稿第 422 行：外边界由 $J$ 控制"⟩,
  ⟨`LinearVolumeBound.b_band_three, `LinearVolumeBound.bFn_stationary_eq, "原稿第 422 行：带内驻点 $s=t$"⟩,
  ⟨`LinearVolumeBound.b_band_three, `LinearVolumeBound.bFn_le_max_of_cot_sq_lt, "原稿第 413 行：分子恒正，单峰"⟩,
  ⟨`LinearVolumeBound.b_band_three, `LinearVolumeBound.JFn_le_MConst, "原稿第 422 行：外边界由 $J$ 控制"⟩,
  ⟨`LinearVolumeBound.b_band_four, `LinearVolumeBound.bFn_stationary_eq, "原稿第 422 行：带内驻点 $s=t$"⟩,
  ⟨`LinearVolumeBound.b_band_four, `LinearVolumeBound.bFn_le_max_of_cot_sq_lt, "原稿第 413 行：分子恒正，单峰"⟩,
  ⟨`LinearVolumeBound.b_band_four, `LinearVolumeBound.JFn_le_MConst, "原稿第 422 行：外边界由 $J$ 控制"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.GFn_edges_le, "原稿第 385 行：四边统一受控于 $4M$"⟩,
  ⟨`LinearVolumeBound.GFn_edges_le, `LinearVolumeBound.JFn_le_MConst, "原稿第 385 行：$\\max J=M$，四边经 $J\\le M$ 受控"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.MConst_lt, "原稿第 392 行：括号内的 $M<1.027$"⟩,
  ⟨`LinearVolumeBound.prop51_two, `LinearVolumeBound.strip_boundary_lt, "原稿第 394 行：次证 (2) 的窄条边界"⟩,
  ⟨`LinearVolumeBound.strip_boundary_lt, `LinearVolumeBound.JFn_le_MConst, "原稿第 394 行：窄条内原边界由 $J$ 控制"⟩,
  -- 原稿指定的步骤，由 `main_theorem` 直接钉住
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.not_isLocalMax_GFn_fst, "原稿第 362 行：直线 $s+t=\\pi$ 的内部无极值"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.stationary_sin_eq, "原稿第 369 行：内部驻点的正弦方程"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.stationary_quartic, "原稿第 371 至 374 行：由余弦定理与正余弦平方和推出四次方程"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.signVariations_quarticPoly, "原稿第 377 行：降幂系数恰两次变号"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.quarticZ_pos_root_mem, "原稿第 377 行：两个区间囊括全部正根"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.stationary_eq_s0_t0, "原稿第 383 行：驻点取值只能是 $G(s_0,t_0)$ 或其补角点"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.stationary_in_strip, "原稿第 394 行：窄条内的驻点"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.edge_t_localMax, "原稿第 404 行：每条新边至多一个内部极大点"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.edge_s_localMax, "原稿第 404 行：每条新边至多一个内部极大点"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.case_middle_sign, "原稿第 433 行：$\\partial_z b>0$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.case_low_terms_monotone, "原稿第 437 行：$h_1\\le t$ 时两项的单调性"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.two_a_sin_sq_pi_div_24_lt, "原稿第 437 行：$2a\\sin^2(\\pi/24)<\\sin(\\pi/8)$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.case_z0_right, "原稿第 437 行：$z=z_0$ 处 $\\partial_t b$ 的符号"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.seg_angles_far, "原稿第 201 行：段内各角距 $0,\\pi$ 至少为 $\\epsilon-h/2$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.run_left_outer_near, "原稿第 201 行：段的终止必因外侧某角落入 $\\epsilon$ 邻域"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.sin_arg_re_mem, "原稿第 217 行：各正弦的实部落于 $[\\epsilon/2,\\pi-\\epsilon/2]$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.fZero_apHolo, "原稿第 217 行：$F_0$ 从实轴解析延拓至竖带邻域"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.neg_im_fZero_eq_sum_arg, "原稿第 239 行：$-\\operatorname{Im}F_0$ 等于八个正虚部正弦的辐角之和"⟩,
  -- 覆盖补全：第 3 节、第 5 至 7 节的表与小步，第 2、4、4′、8、9 节点名的步骤
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.run_right_outer_near, "原稿第 201 行：段的终止必因外侧某角落入 $\\epsilon$ 邻域（右端）"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.hFn_tail_differentiableAt, "原稿第 225 行：末尾积分绝对收敛、全纯"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.fZero_apGrowth, "原稿第 225 行：Abel–Plana 公式所需的增长条件（原稿未写出，本项目记为推断）"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.not_isLocalMax_GFn_snd, "原稿第 362 行：固定一坐标后，直线 $s+t=\\pi$ 内部不是 $G$ 的一元内部极大点"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.not_isLocalMax_GFn, "原稿第 362 行：直线 $s+t=\\pi$ 内部不是 $G$ 的二维内部极大点"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.not_isLocalMax_bFn_fst, "原稿第 362 行：固定一坐标后，直线 $s+t=\\pi$ 内部不是 $b$ 的一元内部极大点"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.not_isLocalMax_bFn, "原稿第 362 行：直线 $s+t=\\pi$ 内部不是 $b$ 的二维内部极大点"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.quartic_table_row_one, "原稿第 389 行：表第一行（$Z$ 的区间、$s_0$、$t_0$ 的区间与 $G(s_0,t_0)$ 的区间）"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.quartic_table_row_two, "原稿第 390 行：表第二行的 $Z$ 区间与 $s_0$、$t_0$ 区间"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.GFn_rational_point_bounds, "原稿第 390 行：$4<G(0.830,1.728)<4.13060$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.b_table_pi_div_eight, "原稿第 417 行：$t=\\pi/8$ 时 $s_t\\in(2.112,2.114)$，$b(s_t,t)$ 的上界 $1.63$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.b_table_pi_div_six, "原稿第 418 行：$t=\\pi/6$ 时 $s_t\\in(1.951,1.952)$，$b(s_t,t)$ 的上界 $1.72$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.b_table_pi_div_three, "原稿第 419 行：$t=\\pi/3$ 时 $s_t\\in(1.403,1.404)$，$b(s_t,t)$ 的上界 $1.91$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.b_table_five_pi_div_six, "原稿第 420 行：$t=5\\pi/6$ 时 $s_t\\in(0.219,0.220)$，$b(s_t,t)$ 的上界 $1.37$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.edge_t_stationary_mem, "原稿第 408 行：$t=\\tau$ 时内部极大点的变化角落于 $(2.289,2.290)$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.edge_s_stationary_lt, "原稿第 409 行：$s=\\tau$ 时内部极大值上界 $18/5$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.band_stationary_values, "原稿第 422 行：锐角 $v\\in(0.104,0.105)$ 处 $b(v,v)<0$，$b(\\pi-v,\\pi-v)<1.44$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.bFn_z0_values, "原稿第 437 行：$b(z_0,\\pi/8)<1.19$ 与 $b(z_0,\\pi/6)<0.62$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.bFn_outer_edges, "原稿第 422 行：外边界 $b(\\pi,t)=J(t)+\\pi u$、$b(0,t)=J(t)$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.GFn_edges, "原稿第 385 行：四边表达式 $G(\\pi,t)=4J(t)$、$G(0,t)=4J(t)-3\\pi u$、$G(s,\\pi)=3J(s)+\\pi u$、$G(s,0)=3J(s)-3\\pi u$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.hasDerivAt_JFn, "原稿第 385 行：$J'(t)=\\log(2\\sin t)+u$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.stationary_neg_cos_eq, "原稿第 369 至 371 行：第三内角的余弦（两种情形下都是 $-\\cos(s+t)$，由补角关系得）"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.quarticZ_endpoint_signs, "原稿第 377、387 至 390 行：两个区间的端点处符号异号"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.rFn_narrow_signs, "原稿第 547 行：$w$ 的窄区间端点处 $R$ 异号"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.fRho_edges, "原稿第 571 行：四条边上 $F_\\rho$ 的表达式"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.edge_stationary_eq, "原稿第 571 行：边界内部驻点满足 $y^4=\\delta+\\rho y^2$，$y=2\\sin t$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.lemma_8_1, "原稿第 593、652 行：引理 8.1"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.tube_gt_0531, "原稿第 674 行：嵌入管半径大于 $\\operatorname{artanh}(1/2)\\approx0.549>0.531$"⟩,
  ⟨`LinearVolumeBound.tube_gt_0531, `LinearVolumeBound.lemma_8_1, "原稿第 674 行：由引理 8.1 得嵌入管半径大于 $0.531$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.drill_increment_lt, "原稿第 697 行：每次钻孔的体积增量小于 $7/25$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.vol_drill_le, "原稿第 700 行：经 $j$ 次钻孔后体积至多为 $V_K+7j/25$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.T_le_sum, "原稿第 774 行：$T\\le\\sum_v(k_v/2-2)$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.cap_union, "原稿第 734、744 行：球冠并面积不超过 $4\\pi$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.payment_lt, "原稿第 784 至 789 行：结算钻孔代价后保留至少 $1/5$ 的原始体积"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.gSum_le_candidate, "原稿第 296、304 行：固定总和的切片上 $\\sum g(w_i)$ 不超过候选值 $m\\,g(l\\pi/m)$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.octaPhi_le_cAbs, "原稿第 338 至 344 行：对一切八角配置统一有效的常数 $c_{\\mathrm{abs}}$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.abs_racahTerm_le, "原稿第 346 行末句：(3.2) 的误差与至多 $r$ 项求和并入多项式前因子"⟩,
  ⟨`LinearVolumeBound.band_cover, `LinearVolumeBound.band_values, "原稿第 714 行：右端在 z_- 与 z_+ 处除以 a^2 均为 37/49，带内由凹性推出"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.band_values, "原稿第 714 行：端点数值 37/49"⟩,
  ⟨`LinearVolumeBound.main_short, `LinearVolumeBound.band_values, "原稿第 714 行：端点数值 37/49"⟩,
  ⟨`LinearVolumeBound.eight_one, `LinearVolumeBound.sinh_sq_half_log_three, "原稿第 607 至 610 行：S^2 由半角恒等式写成 sinh^2(d/2)，再用 sinh^2(log3/2)=1/3"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.sinh_sq_half_log_three, "原稿第 607 至 610 行：式 (8.1) 的比较值"⟩,
  ⟨`LinearVolumeBound.main_short, `LinearVolumeBound.sinh_sq_half_log_three, "原稿第 607 至 610 行：式 (8.1) 的比较值"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.TheoremPremises.knot_hyperbolic, "原稿第 29 行：定理的前提「K 是双曲纽结」"⟩,
  ⟨`LinearVolumeBound.main_short, `LinearVolumeBound.TheoremPremises.knot_hyperbolic, "原稿第 29 行：定理的前提「K 是双曲纽结」"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.AuthorAssertions.racah_pow_two, "原稿第 169 行：Racah 公式用到 a=2^k（作者断言）"⟩,
  ⟨`LinearVolumeBound.main_short, `LinearVolumeBound.AuthorAssertions.racah_pow_two, "原稿第 169 行：Racah 公式用到 a=2^k（作者断言）"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.AuthorAssertions.cap_overlap_antitone, "原稿第 744 行：重叠面积随冠心角距单调（作者断言）"⟩,
  ⟨`LinearVolumeBound.main_short, `LinearVolumeBound.AuthorAssertions.cap_overlap_antitone, "原稿第 744 行：重叠面积随冠心角距单调（作者断言）"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.Sec2Literature.tv_thm11, "原稿第 103 至 107 行：[6] 定理 1.1(2) 的 TV 公式"⟩,
  ⟨`LinearVolumeBound.main_short, `LinearVolumeBound.Sec2Literature.tv_thm11, "原稿第 103 至 107 行：[6] 定理 1.1(2) 的 TV 公式"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.Sec2Literature.tv_thm29, "原稿第 103 至 107 行：[6] 定理 2.9 的 TV 分解"⟩,
  ⟨`LinearVolumeBound.main_short, `LinearVolumeBound.Sec2Literature.tv_thm29, "原稿第 103 至 107 行：[6] 定理 2.9 的 TV 分解"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.Sec2Literature.tv3_pow, "原稿第 103 至 107 行：TV_3 等于 2 的 b_2 次幂"⟩,
  ⟨`LinearVolumeBound.main_short, `LinearVolumeBound.Sec2Literature.tv3_pow, "原稿第 103 至 107 行：TV_3 等于 2 的 b_2 次幂"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.Sec2Standard.link_b2, "原稿第 103 至 107 行：链环外部 b_2 等于 n-1（标准事实）"⟩,
  ⟨`LinearVolumeBound.main_short, `LinearVolumeBound.Sec2Standard.link_b2, "原稿第 103 至 107 行：链环外部 b_2 等于 n-1（标准事实）"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.GeomStandard.cusps_drill, "原稿第 700 行：钻一次多一个尖点（标准事实）"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.GeomStandard.cusps_zero, "原稿第 700 行：纽结外部有一个尖点（标准事实）"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.ConstructionFacts.final_systole, "原稿第 700 行：构造的终止条件"⟩,
  ⟨`LinearVolumeBound.main_short, `LinearVolumeBound.ConstructionFacts.final_systole, "原稿第 700 行：构造的终止条件"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.band_cover, "原稿第 714 行：高度带被顶层开 s 球覆盖（经 planarCovSq_lt_band 接入；它在 net_covers_holds 与 delaunay_small_holds 里都被用到，net_covers_holds 这一支由下两条断言钉住）"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.net_covers_holds, "原稿第 714 行：网点的 $s$ 球覆盖（紧部与高度带；深部不在内）"⟩,
  ⟨`LinearVolumeBound.net_covers_holds, `LinearVolumeBound.band_cover, "原稿第 714 行「由关于 $z'$ 的凹性知」：net_covers_holds 的覆盖经 planarCovSq_lt_band 取用 band_cover"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.KnotData.short_elements, "原稿第 720 行：短元素（Margulis 交换与抛物位移，第三批转写）"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.KnotData.nbr_norm, "原稿第 728 行：邻点模长 0 < b ≤ c ≤ tanh s（第三批转写）"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.KnotData.support_diameter, "原稿第 728 行：支撑球的直径向量（第三批转写）"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.KnotData.nbr_dist_ge, "原稿第 734 至 736 行：不同邻点距离至少 L（第三批转写）"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.KnotData.chain_structure, "原稿第 736 行：例外图是轨道链（第三批转写）"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.KnotData.chain_length, "原稿第 736 至 742 行：链长界 (q)L < 4s（第三批转写）"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.KnotData.core_ge_integral, "原稿第 720 行：核心体积下界（第三批转写）"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.KnotData.top_core_full, "原稿第 726 行：顶层网点的整球核心（第三批转写）"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.KnotData.top_separated, "原稿第 704 行：不同顶层极限球间距至少 s（第三批转写）"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.KnotData.net_covers, "原稿第 714 行：网覆盖经桥接（第三批转写）"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.KnotData.delaunay_small, "原稿第 716 行：Delaunay 空球半径（第三批转写）"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.KnotData.deep_disjoint, "原稿第 782 行：深部不交（第三批转写）"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.KnotData.volume_disjoint, "原稿第 784 行：核心体积与深部体积之和不超过 vol P（第三批转写）"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.KnotData.support_balls, "原稿第 718 行：支撑球由取锥只在同一胞的顶点之间连边推出（第三批转写）"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.support_balls_holds, "原稿第 718 行：混合剖分的有限边落在空支撑球上"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.trueVerts_le_sum, "原稿第 771 行：真顶点数至多 $\\sum_v(k_v/2-2)$"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.top_count_ge_six, "原稿第 706 行：每个尖点至少 6 个顶层网点"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.top_sep_holds, "原稿第 704 行：不同顶层极限球间距至少 $s$"⟩,
  ⟨`LinearVolumeBound.support_balls_holds, `LinearVolumeBound.KnotData.support_balls, "原稿第 718 行：support_balls_holds 经定理 support_balls，不再是构造给定"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.KnotData.collapse_true_vertices, "原稿第 766 至 772 行：真顶点数至多 M-2b-(m-b)（第三批转写）"⟩,
  ⟨`LinearVolumeBound.trueVerts_le_sum, `LinearVolumeBound.KnotData.collapse_true_vertices, "原稿第 771 行：trueVerts_le_sum 经定理 collapse_true_vertices，不再是作者字段"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.KnotData.top_index, "原稿第 706 行：超晶格对尖点平移格的指数为 3n（第三批转写）"⟩,
  ⟨`LinearVolumeBound.top_count_ge_six, `LinearVolumeBound.KnotData.top_index, "原稿第 706 行：顶层网点数 3n 经指数定理 top_index"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.KnotData.poincare_distance, "原稿第 728 行：邻点的 Poincaré 距离公式"⟩,
  ⟨`LinearVolumeBound.KnotData.poincare_distance, `LinearVolumeBound.GeomStandard.ball_dist, "原稿第 728 行：Poincaré 球模型的距离公式（标准事实）"⟩,
  ⟨`LinearVolumeBound.KnotData.poincare_distance, `LinearVolumeBound.ConstructionFacts.nbr_pos_coord, "原稿第 728 行：邻点坐标是以 $v$ 为原点的球坐标（构造）"⟩,
  ⟨`LinearVolumeBound.top_sep_holds, `LinearVolumeBound.top_embeds, "原稿第 704 行：top_separated 的嵌入前件由 top_embeds 供给"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.eight_one, "原稿第 607 至 610 行：式 (8.1)，经 pairR_gt_tubeR0 接入主链"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.lift_noncommuting, "原稿第 597 行：$A$ 与 $Y^{-1}AY$ 不交换（第二批转写）"⟩,
  ⟨`LinearVolumeBound.lift_noncommuting, `LinearVolumeBound.GeomStandard.commute_fix, "原稿第 597 行：交换的 $A$、$Y^{-1}AY$ 不动点集相同（标准事实）"⟩,
  ⟨`LinearVolumeBound.lift_noncommuting, `LinearVolumeBound.GeomStandard.fix_stab_commute, "原稿第 597 行：$Y^{-1}$ 保持 $\\mathrm{Fix}A$ 时 $Y^{-1}$ 与 $A$ 交换（标准事实）"⟩,
  ⟨`LinearVolumeBound.lift_noncommuting, `LinearVolumeBound.GeomStandard.pair_noncomm, "原稿第 597 行：$X$ 与 $Y$ 不交换（标准事实）"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.displacement_rewrite, "原稿第 599 行：改写回 $X,Y$（第二批转写）"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.kerA_mem, "原稿第 597 行：$A$ 落在有理同调映射的核里（第二批转写）"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.kernel_infinite_volume, "原稿第 599 行：核对应无穷体积覆盖（第二批转写）"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.b1_ge_cusps, "原稿第 595 行：$b_1\\ge k$（第二批转写）"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.band_covered, "原稿第 714 行：高度带被顶层开 $s$ 球覆盖（第二批转写）"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.deep_cusp_vol, "原稿第 782 行：深尖点体积下界（第二批转写）"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.margulis_embedding, "原稿第 704 行括号：Margulis 数 $\\log3$ 推出腰长 $2/\\sqrt3$ 的嵌入（第二批转写）"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.jorgensen_embedding, "原稿第 704 行：由 Jørgensen 不等式，腰长 $1$ 的截面可同时嵌入（第二批转写）"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.jorgComm_trace, "原稿第 704 行：换位子迹 $\\operatorname{tr}[A,B]-2=l^2m^2$（第二批转写）"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.kerB_mem, "原稿第 597 行：$B=Y^{-1}AY$ 落在有理同调映射的核里（第二批转写）"⟩,
  ⟨`LinearVolumeBound.band_covered, `LinearVolumeBound.uhsDist_lt_iff_height_one, "原稿第 714 行：点到顶层点距离不超过 $s$ 等价于 $|w-w_0|^2\\le2z'\\cosh s-z'^2-1$（第二批转写）"⟩,
  ⟨`LinearVolumeBound.deep_cusp_vol, `LinearVolumeBound.integral_Ioi_zPlus, "原稿第 782 行：$\\int_{z_+}^\\infty z^{-3}\\,dz=1/(2z_+^2)$（第二批转写）"⟩,
  ⟨`LinearVolumeBound.main_theorem, `LinearVolumeBound.GeomStandard.model_placement, "原稿第 597、601、607 行：轴对放置，取 $\\le$ 方向（标准事实）"⟩,
  -- 第三批内层断言：定理必须经过照原稿证明路径所用的给定
  ⟨`LinearVolumeBound.KnotData.chain_structure, `LinearVolumeBound.GeomStandard.trans_disp, "原稿第 736 行：例外链无环由平移位移下界排除"⟩,
  ⟨`LinearVolumeBound.KnotData.short_elements, `LinearVolumeBound.GeomStandard.trans_disp, "原稿第 720 行：排除 g 的二次以上幂"⟩,
  ⟨`LinearVolumeBound.KnotData.core_ge_integral, `LinearVolumeBound.GeomStandard.trans_disp, "原稿第 720 行：近邻提升距离至少 L"⟩,
  ⟨`LinearVolumeBound.KnotData.support_balls, `LinearVolumeBound.ConstructionFacts.noncompact_cell, "原稿第 718 行：非紧胞顶点落在球面上"⟩,
  ⟨`LinearVolumeBound.KnotData.support_balls, `LinearVolumeBound.ConstructionFacts.chart_isometry, "原稿第 718 行：非紧胞顶点落在球面上"⟩,
  ⟨`LinearVolumeBound.KnotData.top_separated, `LinearVolumeBound.GeomStandard.other_top_height, "原稿第 704 行：顶层分离经内缩给定与高度 Lipschitz"⟩,
  ⟨`LinearVolumeBound.KnotData.top_separated, `LinearVolumeBound.GeomStandard.horo_lip, "原稿第 704 行：顶层分离经内缩给定与高度 Lipschitz"⟩,
  ⟨`LinearVolumeBound.KnotData.net_height_le_one, `LinearVolumeBound.ConstructionFacts.nontop_height, "原稿第 714、720 行：网点高度至多 1"⟩,
  ⟨`LinearVolumeBound.KnotData.net_height_le_one, `LinearVolumeBound.ConstructionFacts.top_on_sphere, "原稿第 714、720 行：网点高度至多 1"⟩,
  ⟨`LinearVolumeBound.KnotData.net_height_le_one, `LinearVolumeBound.GeomStandard.other_top_height, "原稿第 714、720 行：网点高度至多 1"⟩,
  ⟨`LinearVolumeBound.KnotData.net_covers, `LinearVolumeBound.ConstructionFacts.region_decomp, "原稿第 714 行：紧部极大性与顶层超晶格覆盖"⟩,
  ⟨`LinearVolumeBound.KnotData.net_covers, `LinearVolumeBound.ConstructionFacts.compact_maximal, "原稿第 714 行：紧部极大性与顶层超晶格覆盖"⟩,
  ⟨`LinearVolumeBound.KnotData.net_covers, `LinearVolumeBound.ConstructionFacts.top_lattice_lift, "原稿第 714 行：紧部极大性与顶层超晶格覆盖"⟩,
  ⟨`LinearVolumeBound.KnotData.net_covers, `LinearVolumeBound.ConstructionFacts.chart_isometry, "原稿第 714 行：紧部极大性与顶层超晶格覆盖"⟩,
  ⟨`LinearVolumeBound.KnotData.delaunay_small, `LinearVolumeBound.ConstructionFacts.noncompact_cell, "原稿第 716 行：非紧胞空球照作者构造，空性分三种情形"⟩,
  ⟨`LinearVolumeBound.KnotData.delaunay_small, `LinearVolumeBound.noncompact_ball, "原稿第 716 行：非紧胞空球照作者构造，空性分三种情形"⟩,
  ⟨`LinearVolumeBound.KnotData.delaunay_small, `LinearVolumeBound.AuthorAssertions.delaunay_center_not_deep, "原稿第 716 行：非紧胞空球照作者构造，空性分三种情形"⟩,
  ⟨`LinearVolumeBound.KnotData.delaunay_small, `LinearVolumeBound.GeomStandard.other_top_height, "原稿第 716 行：非紧胞空球照作者构造，空性分三种情形"⟩,
  ⟨`LinearVolumeBound.KnotData.delaunay_small, `LinearVolumeBound.ConstructionFacts.nontop_height, "原稿第 716 行：非紧胞空球照作者构造，空性分三种情形"⟩,
  ⟨`LinearVolumeBound.KnotData.delaunay_small, `LinearVolumeBound.ConstructionFacts.top_lattice_lift, "原稿第 716 行：非紧胞空球照作者构造，空性分三种情形"⟩,
  ⟨`LinearVolumeBound.KnotData.support_balls, `LinearVolumeBound.ConstructionFacts.nbr_in_cell, "原稿第 718 行：支撑球由邻点所在胞给出"⟩,
  ⟨`LinearVolumeBound.KnotData.deep_disjoint, `LinearVolumeBound.GeomStandard.horo_lip, "原稿第 782 行：核心与深部不交"⟩,
  ⟨`LinearVolumeBound.KnotData.deep_disjoint, `LinearVolumeBound.GeomStandard.other_top_height, "原稿第 782 行：核心与深部不交"⟩,
  ⟨`LinearVolumeBound.KnotData.deep_disjoint, `LinearVolumeBound.GeomStandard.proj_eq_iff, "原稿第 782 行：核心与深部不交"⟩,
  ⟨`LinearVolumeBound.KnotData.deep_disjoint, `LinearVolumeBound.ConstructionFacts.nontop_height, "原稿第 782 行：核心与深部不交"⟩,
  ⟨`LinearVolumeBound.KnotData.nbr_norm, `LinearVolumeBound.GeomStandard.ball_norm, "原稿第 728 行：邻点坐标模长"⟩,
  ⟨`LinearVolumeBound.KnotData.support_diameter, `LinearVolumeBound.GeomStandard.ball_sphere, "原稿第 728 行：支撑球直径"⟩,
  ⟨`LinearVolumeBound.KnotData.nbr_dist_ge, `LinearVolumeBound.GeomStandard.trans_disp, "原稿第 720、736 行：邻点间距至少 L"⟩,
  ⟨`LinearVolumeBound.KnotData.chain_length, `LinearVolumeBound.GeomStandard.trans_disp, "原稿第 740–742 行：等号迫使点在轴上、中点唯一"⟩,
  ⟨`LinearVolumeBound.KnotData.chain_length, `LinearVolumeBound.GeomStandard.trans_disp_eq, "原稿第 740–742 行：等号迫使点在轴上、中点唯一"⟩,
  ⟨`LinearVolumeBound.KnotData.chain_length, `LinearVolumeBound.GeomStandard.axis_midpoint, "原稿第 740–742 行：等号迫使点在轴上、中点唯一"⟩,
  ⟨`LinearVolumeBound.KnotData.chain_length, `LinearVolumeBound.ConstructionFacts.nbr_pos, "原稿第 740–742 行：等号迫使点在轴上、中点唯一"⟩,
  ⟨`LinearVolumeBound.KnotData.parabolic_disp_ge, `LinearVolumeBound.GeomStandard.para_disp, "原稿第 720 行：抛物元在网点处位移至少 s"⟩,
  ⟨`LinearVolumeBound.KnotData.parabolic_disp_ge, `LinearVolumeBound.ConstructionFacts.para_conj, "原稿第 720 行：抛物元在网点处位移至少 s"⟩,
  ⟨`LinearVolumeBound.KnotData.parabolic_disp_ge, `LinearVolumeBound.KnotData.net_height_le_one, "原稿第 720 行：抛物元在网点处位移至少 s"⟩,
  ⟨`LinearVolumeBound.KnotData.short_elements, `LinearVolumeBound.GeomStandard.centralizer_cyclic, "原稿第 720 行：短元至多 g 与 g 的逆"⟩,
  ⟨`LinearVolumeBound.KnotData.short_elements, `LinearVolumeBound.KnotData.parabolic_disp_ge, "原稿第 720 行：短元至多 g 与 g 的逆"⟩,
  ⟨`LinearVolumeBound.KnotData.core_ge_integral, `LinearVolumeBound.GeomStandard.solid_angle_bound, "原稿第 720–726 行：核心体积的立体角积分"⟩,
  ⟨`LinearVolumeBound.KnotData.core_ge_integral, `LinearVolumeBound.GeomStandard.core_polar, "原稿第 720–726 行：核心体积的立体角积分"⟩,
  ⟨`LinearVolumeBound.KnotData.top_core_full, `LinearVolumeBound.GeomStandard.core_polar, "原稿第 726 行：顶层网点核心体积"⟩,
  ⟨`LinearVolumeBound.KnotData.top_core_full, `LinearVolumeBound.GeomStandard.stab_parabolic, "原稿第 726 行：顶层网点核心体积"⟩,
  ⟨`LinearVolumeBound.KnotData.top_core_full, `LinearVolumeBound.GeomStandard.solid_angle_le, "原稿第 726 行：顶层网点核心体积"⟩,
  ⟨`LinearVolumeBound.KnotData.volume_disjoint, `LinearVolumeBound.ConstructionFacts.core_ae_disjoint, "原稿第 784 行：胞与深部两两内部不交"⟩,
  ⟨`LinearVolumeBound.KnotData.volume_disjoint, `LinearVolumeBound.ConstructionFacts.deep_ae_disjoint, "原稿第 784 行：胞与深部两两内部不交"⟩,
  ⟨`LinearVolumeBound.KnotData.collapse_true_vertices, `LinearVolumeBound.KnotData.killed_ge, "原稿第 768–772 行：真顶点数上界"⟩,
  ⟨`LinearVolumeBound.KnotData.collapse_true_vertices, `LinearVolumeBound.AuthorAssertions.collapse_kills, "原稿第 768–772 行：真顶点数上界"⟩,
  ⟨`LinearVolumeBound.KnotData.killed_ge, `LinearVolumeBound.KnotData.forest_incidence_ge_three, "原稿第 766 行：双计数"⟩,
  ⟨`LinearVolumeBound.KnotData.killed_ge, `LinearVolumeBound.KnotData.tet_selected_le_three, "原稿第 766 行：双计数"⟩,
  ⟨`LinearVolumeBound.KnotData.forest_incidence_ge_three, `LinearVolumeBound.GeomStandard.dihedral_sum, "原稿第 766 行：二面角小于 π 而和为 2π"⟩,
  ⟨`LinearVolumeBound.KnotData.forest_incidence_ge_three, `LinearVolumeBound.AuthorAssertions.dihedral_lt_pi, "原稿第 766 行：二面角小于 π 而和为 2π"⟩,
  ⟨`LinearVolumeBound.KnotData.tet_selected_le_three, `LinearVolumeBound.ConstructionFacts.forest_lift_acyclic, "原稿第 766 行：单个四面体至多 3 条无环选边"⟩
]

def forbidClaims : List ForbidClaim := [
  ⟨`LinearVolumeBound.sEight_849, `LinearVolumeBound.s7a_sin_approx, "原稿第 561 行：$S_8$ 的正弦由十五次 Taylor 求值（`s7a_sin_reduce_taylor15`），不经 `s7a_sin_approx`"⟩,
  ⟨`LinearVolumeBound.sEight_849, `LinearVolumeBound.s7a_sin_cos_taylor, "原稿第 561 行：$S_8$ 的正弦由十五次 Taylor 求值（`s7a_sin_reduce_taylor15`），不经 `s7a_sin_cos_taylor`"⟩,
  ⟨`LinearVolumeBound.s7b_sEight_1680, `LinearVolumeBound.s7a_sin_approx, "原稿第 561 行：$S_8$ 的正弦由十五次 Taylor 求值（`s7a_sin_reduce_taylor15`），不经 `s7a_sin_approx`"⟩,
  ⟨`LinearVolumeBound.s7b_sEight_1680, `LinearVolumeBound.s7a_sin_cos_taylor, "原稿第 561 行：$S_8$ 的正弦由十五次 Taylor 求值（`s7a_sin_reduce_taylor15`），不经 `s7a_sin_cos_taylor`"⟩,
  ⟨`LinearVolumeBound.s7b_sEight_2603, `LinearVolumeBound.s7a_sin_approx, "原稿第 561 行：$S_8$ 的正弦由十五次 Taylor 求值（`s7a_sin_reduce_taylor15`），不经 `s7a_sin_approx`"⟩,
  ⟨`LinearVolumeBound.s7b_sEight_2603, `LinearVolumeBound.s7a_sin_cos_taylor, "原稿第 561 行：$S_8$ 的正弦由十五次 Taylor 求值（`s7a_sin_reduce_taylor15`），不经 `s7a_sin_cos_taylor`"⟩,
  ⟨`LinearVolumeBound.s7b_sEight_0038, `LinearVolumeBound.s7a_sin_approx, "原稿第 561 行：$S_8$ 的正弦由十五次 Taylor 求值（`s7a_sin_reduce_taylor15`），不经 `s7a_sin_approx`"⟩,
  ⟨`LinearVolumeBound.s7b_sEight_0038, `LinearVolumeBound.s7a_sin_cos_taylor, "原稿第 561 行：$S_8$ 的正弦由十五次 Taylor 求值（`s7a_sin_reduce_taylor15`），不经 `s7a_sin_cos_taylor`"⟩,
  ⟨`LinearVolumeBound.s7b_sEight_0472, `LinearVolumeBound.s7a_sin_approx, "原稿第 561 行：$S_8$ 的正弦由十五次 Taylor 求值（`s7a_sin_reduce_taylor15`），不经 `s7a_sin_approx`"⟩,
  ⟨`LinearVolumeBound.s7b_sEight_0472, `LinearVolumeBound.s7a_sin_cos_taylor, "原稿第 561 行：$S_8$ 的正弦由十五次 Taylor 求值（`s7a_sin_reduce_taylor15`），不经 `s7a_sin_cos_taylor`"⟩
]

/-- 主定理的根。结构自检从它出发，沿断言的 `root → step` 边走。 -/
def mainRoot : Name := `LinearVolumeBound.main_theorem

/-- 不在主定理链上的根，各附一句理由。结构自检对这些根免检（见 `#path_audit`）。 -/
def offMainChainRoots : List (Name × String) := [
  (`LinearVolumeBound.prop51_one, "命题 5.1(1) 的原样陈述（$G<g_*$）。主链上的对应物是 `cStar_eq`、`cStar_lt`，不经它"),
  (`LinearVolumeBound.proposition_3_1, "命题 3.1 原式（原稿第 157 至 161 行，常数 $4.130682$）。主链用的是加强版 `sixjAbs_le_cStar`（常数 $C_*$），定理 1.2 不经它"),
  (`LinearVolumeBound.prop51_three, "命题 5.1(3) 的原样陈述（$3b+b-4\\pi u<g_*$）。定理 1.2 的汇总用的是 $\\le C_*$ 的加强版（`prop51_three_le_cStar`），不经它"),
  (`LinearVolumeBound.main_short, "短版主定理（原稿第 75、805 行，$L(K)<34800\\,V_K$）。定理 1.2 写成与它同形，但证明不经过它"),
  (`LinearVolumeBound.not_isLocalMin_fRho, "极小点版本，由奇对称性从 `not_isLocalMax_fRho` 推出。定理 1.2 只用极大点版本，本身没有引用处")
]

/-- 从 `mainRoot` 出发，沿断言的 `root → step` 边可达的点集（含 `mainRoot` 自己）。 -/
def mainChainReach : NameSet := Id.run do
  let mut reach : NameSet := ({} : NameSet).insert mainRoot
  let mut changed := true
  while changed do
    changed := false
    for c in pathClaims do
      if reach.contains c.root && !reach.contains c.step then
        reach := reach.insert c.step
        changed := true
  return reach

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
    | none, _ => problems := problems.push s!"找不到根 `{c.root}`"
    | some _, none => problems := problems.push s!"找不到引理 `{c.step}`（{c.origin}）"
    | some cl, some s =>
      unless cl.contains s do
        problems := problems.push s!"`{c.root}` 的依赖闭包里没有 `{c.step}`（{c.origin}）"
  for c in forbidClaims do
    match resolve env c.root, resolve env c.step with
    | none, _ => problems := problems.push s!"反向断言找不到根 `{c.root}`（{c.origin}）"
    | some _, none => problems := problems.push s!"反向断言找不到被禁的引理 `{c.step}`（{c.origin}）"
    | some rf, some s =>
      if (closureOf env rf).contains s then
        problems := problems.push s!"`{c.root}` 的依赖闭包里含了被禁的 `{c.step}`（{c.origin}）"
  -- 结构自检：每个根要么从主定理沿断言可达，要么在不在主链上的白名单里
  let reach := mainChainReach
  for r in roots do
    unless reach.contains r || offMainChainRoots.any (·.1 == r) do
      problems := problems.push s!"结构自检：断言的根 `{r}` 既不从 `{mainRoot}` 出发可达，也不在 `offMainChainRoots` 白名单里"
  -- 白名单检查：每项必须能解析，必须是某条断言的根，必须不在主定理的依赖闭包里
  let mainClosure : NameSet := match resolve env mainRoot with
    | some mf => closureOf env mf
    | none => {}
  for (w, _) in offMainChainRoots do
    match resolve env w with
    | none => problems := problems.push s!"白名单 `{w}` 解析不到任何声明"
    | some wf =>
      unless roots.contains w do
        problems := problems.push s!"白名单 `{w}` 不是任何断言的根"
      if mainClosure.contains wf then
        problems := problems.push s!"白名单 `{w}` 在 `{mainRoot}` 的依赖闭包里，不应列入白名单"
  if problems.isEmpty then
    logInfo m!"论证路径检查通过：正向断言 {pathClaims.length} 条，反向断言 {forbidClaims.length} 条"
  else
    throwError m!"论证路径检查发现 {problems.size} 个问题：\n{"\n".intercalate problems.toList}"

end PathAudit

#path_audit
