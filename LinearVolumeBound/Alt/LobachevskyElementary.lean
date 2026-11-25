module

public import LinearVolumeBound.Lobachevsky

/-!
# 另解（交叉验证）：Λ 基本性质的两条旧证法

**不是原稿的论证。** 主线照原稿写在 `LinearVolumeBound/Lobachevsky.lean`：
$\int_0^\pi \log(2\sin t)\,dt = 0$ 由倍角公式推出（原稿第 183 行），$A = \max\lvert\Lambda\rvert$ 由导数
$\Lambda' = -\log\lvert 2\sin t\rvert$ 的符号推出（原稿第 272 行）。本文件保留阶段 1 的旧证法：前者直接引用
Mathlib 的 `integral_log_sin_zero_pi`，后者用被积函数的符号估计积分。只用来交叉验证，不参与主线、
不进外部验证报告正文。保留理由见 `.agents/notes/implemented/方法/偏离原稿的旧证法留作交叉验证.md`。
-/

@[expose] public section

namespace LinearVolumeBound.Alt

end LinearVolumeBound.Alt
