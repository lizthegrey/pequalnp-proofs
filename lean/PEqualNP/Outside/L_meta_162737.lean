import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_162737 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742609125638144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [1, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [10, 4]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
