module

public import LinearVolumeBound.Lobachevsky
public import LinearVolumeBound.LobachevskyEval
public import LinearVolumeBound.LobachevskyBounds

/-!
# 第 5 节锚点的辅助引理（$\pi/4$、$\pi/6$ 处的 $\Lambda$）

`Section5Defs.lean` 的四条锚点 `bFn_pi_div_four`、`bFn_pi_div_six`、`GFn_pi_div_four`、`GFn_pi_div_six`
的自变量是 $\pi/4$、$\pi/6$。化简后它们出现 $\Lambda(\pi/4+\pi/4)$ 与 $\Lambda(\pi/6+\pi/6)$，
本文件给出这两个点的化简恒等式：前者化成 $\Lambda(\pi/2)=0$，后者化成 $\frac23\Lambda(\pi/6)$。

两个点上 $\Lambda$ 的界不在这里重复陈述，锚点直接引用已有定理：
$\pi/4$ 处用原稿第 4 节的 $4/9<\Lambda(\pi/4)<23/50$（`four_ninths_lt_lobachevsky_pi_div_four`、
`lobachevsky_pi_div_four_lt`）；$\pi/6$ 处用 `lobachevsky_pi_div_six_sharp`（$0.507470<\Lambda(\pi/6)<0.507472$）。
-/

@[expose] public section

namespace LinearVolumeBound

open Real

/-- $\Lambda(\pi/4+\pi/4)=\Lambda(\pi/2)=0$。 -/
theorem s5n1_lob_pi_div_four_double : lobachevsky (π / 4 + π / 4) = 0 := by
  rw [show π / 4 + π / 4 = π / 2 by ring]
  exact lobachevsky_pi_div_two

/-- $\Lambda(\pi/6+\pi/6)=\Lambda(\pi/3)=\frac23\Lambda(\pi/6)$。 -/
theorem s5n1_lob_pi_div_six_double : lobachevsky (π / 6 + π / 6) = 2 / 3 * lobachevsky (π / 6) := by
  rw [show π / 6 + π / 6 = π / 3 by ring]
  exact lobachevsky_pi_div_three

end LinearVolumeBound
