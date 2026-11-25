import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# 环境冒烟测试

确认 Mathlib 能导入，π 与 log 2 的有理界可用。原稿第 4 至 9 节的数值估计都要用到这两类界。
-/

example : (3 : ℝ) < Real.pi := Real.pi_gt_three

example : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
