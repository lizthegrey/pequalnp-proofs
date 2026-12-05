import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159644 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446706544285310463 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [3, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [11, 4]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
