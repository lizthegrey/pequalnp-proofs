import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148216 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297791999077681322 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [0, 4]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [10, 0]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
