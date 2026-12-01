import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_4274 :
    (¬ (let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 9, 11, 12, 13, 14, 15, 17, 19, 25, 27, 28, 30, 33, 35, 36, 38, 45, 48, 49, 50, 51, 52, 54, 73, 75, 76, 77, 78, 79, 82, 89, 91, 92, 94, 97, 99, 100, 102, 108, 110, 112, 113, 114, 115, 116, 118, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1))
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
hull 2 rel = rel)) := by
  intro h
  dsimp only at h
  have hx := (Finset.ext_iff.mp h ![true, false, true, true, false, true, false]).mp (by
    refine (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨Finset.mem_univ _, fun q => if q = ![false, false, false, false, false, false, false] ∨
      q = ![false, true, false, false, false, false, false] ∨
      q = ![true, true, true, true, false, true, false] then 1 else 0, ?_, ?_⟩
    · decide +kernel
    · decide +kernel)
  revert hx
  decide +kernel
