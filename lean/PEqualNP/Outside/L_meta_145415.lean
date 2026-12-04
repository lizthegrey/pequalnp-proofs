import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145415 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650207199275680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.and, [2, 0]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [8, 6]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
