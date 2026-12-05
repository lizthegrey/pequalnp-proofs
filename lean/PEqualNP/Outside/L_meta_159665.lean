import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159665 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18440832734122278656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [2, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [8, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
