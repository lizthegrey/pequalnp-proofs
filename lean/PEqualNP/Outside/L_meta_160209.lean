import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_160209 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9910457976345920773 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [1, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [9, 0]⟩, ⟨.not, [8]⟩, ⟨.or, [11, 10]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
