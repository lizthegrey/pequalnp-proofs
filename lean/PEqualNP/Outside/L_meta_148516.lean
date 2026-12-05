import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148516 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374742559042846464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [5, 2]⟩, ⟨.not, [3]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 1]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [11, 3]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
