import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145881 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12295014591186927600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.or, [2, 3]⟩, ⟨.not, [5]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [6, 8]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
