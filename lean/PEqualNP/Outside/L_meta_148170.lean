import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148170 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650207199297535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [3, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [5]⟩, ⟨.or, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
