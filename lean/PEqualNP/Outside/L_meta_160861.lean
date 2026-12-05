import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_160861 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446730828029621235 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [4, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 2]⟩, ⟨.not, [1]⟩, ⟨.or, [10, 9]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
