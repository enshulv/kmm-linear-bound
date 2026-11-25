import Audit.Core
import Audit.Fixtures.Sorry
import Audit.Fixtures.HiddenSorry
import Audit.Fixtures.NativeDecide
import Audit.Fixtures.CustomAxiom
import Audit.Fixtures.SkipKernel
import Audit.Fixtures.Clean

/-!
# 审计的自测

每个作弊样本都必须被拦下，而且拦下的理由要对；干净样本必须通过。
任何一条不符，这个文件就编译失败。在项目根目录跑：`lake env lean scripts/AuditSelfTest.lean`。
-/

#audit_expect_fail "scripts" Audit.Fixtures.Sorry "sorryAx"
#audit_expect_fail "scripts" Audit.Fixtures.Sorry "出现 `sorry`"
#audit_expect_fail "scripts" Audit.Fixtures.HiddenSorry "Audit.Fixtures.HiddenSorry.bad：依赖 [sorryAx]"
#audit_expect_fail "scripts" Audit.Fixtures.NativeDecide "native_decide.ax"
#audit_expect_fail "scripts" Audit.Fixtures.NativeDecide "出现 `native_decide`"
#audit_expect_fail "scripts" Audit.Fixtures.CustomAxiom "模块里声明了未登记的公理"
#audit_expect_fail "scripts" Audit.Fixtures.CustomAxiom "依赖 [Audit.Fixtures.CustomAxiom.cheat]"
#audit_expect_fail "scripts" Audit.Fixtures.SkipKernel "出现 `skipKernelTC`"
#audit_expect_fail "scripts" Audit.Fixtures.Missing "找不到源文件"
#audit_expect_fail "scripts" Audit.Fixtures.Unimported "没有被审计入口导入"

#audit "scripts" Audit.Fixtures.Clean
