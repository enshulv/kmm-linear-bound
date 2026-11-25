/-!
审计自测样本：干净的文件，必须通过。

注释和字符串里提到 sorry、native_decide、axiom 不算违规：扫描前会先去掉注释与字符串。
/- 嵌套注释里的 sorry 也不算。 -/
-/
-- 行注释里的 admit 不算。
def Audit.Fixtures.Clean.note : String := "sorry 写在字符串里"

theorem Audit.Fixtures.Clean.good (a b : Nat) : a + b = b + a := Nat.add_comm a b

/-- 依赖 `propext`，属于标准公理，应当放行。 -/
theorem Audit.Fixtures.Clean.usesPropext (p : Prop) : (p ∧ True) = p := by simp

/-- 标识符里含有禁用词的片段（`sorryFree`）不算整词出现。 -/
def Audit.Fixtures.Clean.sorryFree : Nat := 0
