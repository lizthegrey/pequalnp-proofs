import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_160951 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462603027800288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [1, 0]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [5]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 4]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
