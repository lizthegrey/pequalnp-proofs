import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142802 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578661999602102512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 2]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
