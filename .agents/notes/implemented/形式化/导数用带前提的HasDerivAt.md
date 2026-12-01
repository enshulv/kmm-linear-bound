# 决策：导数一律用带前提的 `HasDerivAt`，不写无前提的 `deriv` 等式

状态：现行

## 决策

凡是涉及 Λ、$g$ 及后续函数的导数，陈述一律写成带前提的 `HasDerivAt`（前提排除奇点），不写 `∀ t, deriv f t = …` 这类无前提的等式。节点 ② 的必审清单加上这一条。

## 理由

节点 ① 的审查指出，`∀ t, deriv lobachevsky t = -Real.log |2 * Real.sin t|` 在 Lean 里对一切 $t$ 成立：$t \in \pi\mathbb Z$ 处 Λ 不可导，`deriv` 按约定取 0；右边 $-\log 0$ 按约定也取 0。数学上那里的导数是 $+\infty$。这样的陈述靠两条约定值同时成立，读者会误以为导数公式在奇点也对。
