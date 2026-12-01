import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120074

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.and, [4, 11]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.or, [4, 14]⟩, ⟨GateOp.or, [10, 15]⟩, ⟨GateOp.and, [13, 16]⟩], 17⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 32000 in
theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18333167 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_120074

theorem PEqualNP.Outside.L_meta_120074 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 8 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18333167 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_120074.witness, PEqualNP.Outside.L_meta_120074.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_120074.witness_represents⟩
