import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_161083 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967701228552132 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [11, 3]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
