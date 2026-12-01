import Audit.Core
import LinearVolumeBound
-- 辅助论证（不进汇总导入、不接主链），在这里导入以便一并审计
import LinearVolumeBound.LensAreaAux
import LinearVolumeBound.DrillVolumeAux

/-!
# 审计入口

在项目根目录跑：`lake build && lake build LinearVolumeBound.LensAreaAux LinearVolumeBound.DrillVolumeAux && lake build Audit && lake env lean scripts/RunAudit.lean`。
有问题会编译失败并列出每一条。
-/

#audit "." LinearVolumeBound
