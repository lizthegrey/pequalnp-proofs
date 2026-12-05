import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148385 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153149036248991744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [1, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [9, 7]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
