# 决策：锁定 Mathlib 稳定标签 `v4.36.0`，不用 rc

状态：现行

## 决策

`lakefile.toml` 里 Mathlib 的 `rev` 写 `v4.36.0`，`lean-toolchain` 写 `leanprover/lean4:v4.36.0`。

## 理由

锁定时 Mathlib master 用的是 `v4.37.0-rc1`。跟 master 走，每次 `lake update` 都可能改动大量引理名，打断形式化进度。稳定标签有对应的预编译缓存，版本可复现。

## 怎么套用

升级时一次跳到新的稳定标签，两个文件一起改，跑 `lake update` 和 `lake exe cache get`，再全量 `lake build`，修完报错才提交。
