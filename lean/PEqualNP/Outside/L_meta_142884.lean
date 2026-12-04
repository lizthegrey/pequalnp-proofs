import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142884 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742991377792771 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [2, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [3]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
