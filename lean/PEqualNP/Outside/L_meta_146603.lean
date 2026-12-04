import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146603 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689480167440427690 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [5, 4]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 8]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
