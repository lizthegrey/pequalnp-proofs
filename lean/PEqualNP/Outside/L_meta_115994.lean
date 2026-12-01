import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115994

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  { gates := [
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [1, 9]⟩,
    ⟨GateOp.or, [0, 10]⟩
    ],
    output := 11 }

lemma fanInTwo : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp [witness] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma eval_ok : ∀ i j : Fin 6, witness.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (191 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_115994

theorem PEqualNP.Outside.L_meta_115994 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 6 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (191 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_115994.witness, PEqualNP.Outside.L_meta_115994.fanInTwo, by decide, PEqualNP.Outside.L_meta_115994.eval_ok⟩
