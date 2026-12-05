import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148918 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (922121404127381504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.and, [3, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [12, 1]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
