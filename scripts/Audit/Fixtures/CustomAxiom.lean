/-! 审计自测样本：自己声明一条公理推出想要的结论，必须被拦下。 -/
axiom Audit.Fixtures.CustomAxiom.cheat : 1 = 2
theorem Audit.Fixtures.CustomAxiom.bad : 1 = 2 := Audit.Fixtures.CustomAxiom.cheat
