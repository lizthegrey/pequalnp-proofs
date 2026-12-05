import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148577 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757394382793526272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [4, 3]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [9, 1]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
