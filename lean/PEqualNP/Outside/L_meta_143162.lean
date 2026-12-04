import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143162 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148839632388052309 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.not, [4]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 0]⟩, ⟨.not, [9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
