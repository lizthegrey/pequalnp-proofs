import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139737 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1157442765409226768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.not, [0]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [2, 8]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
