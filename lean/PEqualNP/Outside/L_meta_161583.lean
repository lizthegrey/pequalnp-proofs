import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_161583 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13455243448910782624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
