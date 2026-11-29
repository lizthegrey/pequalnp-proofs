import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in

theorem PEqualNP.Outside.L_meta_73107 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658538 (5 * i.val + j.val)) C) := by
  refine ⟨{ gates := [ ⟨.or, [1, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [14, 3]⟩, ⟨.and, [5, 12]⟩, ⟨.and, [6, 15]⟩, ⟨.and, [7, 13]⟩, ⟨.and, [8, 14]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [23, 20]⟩], output := 24 }, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
