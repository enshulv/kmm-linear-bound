import Audit.Core
import LinearVolumeBound

/-!
# 审计入口

在项目根目录跑：`lake build && lake build Audit && lake env lean scripts/RunAudit.lean`。
有问题会编译失败并列出每一条。
-/

#audit "." LinearVolumeBound
