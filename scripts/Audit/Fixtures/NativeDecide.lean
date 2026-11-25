/-! 审计自测样本：`native_decide` 信任编译后的代码，不经内核检查，必须被拦下。 -/
theorem Audit.Fixtures.NativeDecide.bad : 10 * 10 = 100 := by native_decide
