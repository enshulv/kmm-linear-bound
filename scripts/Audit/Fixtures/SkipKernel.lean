/-! 审计自测样本：关掉内核的类型检查。第一层看不出来，靠第二层扫源码拦下。 -/
set_option debug.skipKernelTC true in
theorem Audit.Fixtures.SkipKernel.bad : 3 = 3 := rfl
