import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.L_meta_67308 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 38339825552 (6 * i.val + j.val)) C) := by

  let C : Circuit :=
    ⟨[⟨.or, [7, 8]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [14, 8]⟩,
      ⟨.or, [13, 14]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [17, 7]⟩, ⟨.or, [17, 8]⟩,
      ⟨.or, [19, 9]⟩,
      ⟨.and, [0, 10]⟩, ⟨.and, [1, 16]⟩, ⟨.and, [2, 15]⟩, ⟨.and, [3, 13]⟩,
      ⟨.and, [4, 20]⟩, ⟨.and, [5, 18]⟩,
      ⟨.or, [21, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 25]⟩,
      ⟨.or, [30, 26]⟩], 31⟩
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · simp [Monotone2, C]
  · intro j hj
    change j < 20 at hj
    interval_cases j <;> decide
  · decide
  · decide
