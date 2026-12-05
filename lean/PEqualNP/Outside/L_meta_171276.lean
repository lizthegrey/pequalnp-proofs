import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171276 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9847120587538300928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [9, 0]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
