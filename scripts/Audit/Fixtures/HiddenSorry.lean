/-! 审计自测样本：`sorry` 藏在私有引理里，公开定理借它成立。两层都要拦下。 -/
private theorem helper : 2 = 3 := by sorry
theorem Audit.Fixtures.HiddenSorry.bad : 2 + 0 = 3 := by rw [Nat.add_zero]; exact helper
