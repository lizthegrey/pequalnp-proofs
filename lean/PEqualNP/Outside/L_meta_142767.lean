import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142767 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70932780707282172 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.or, [2, 1]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 8]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
