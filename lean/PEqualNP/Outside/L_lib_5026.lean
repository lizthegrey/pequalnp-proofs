import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5026

set_option maxRecDepth 20000 in
theorem aux5026 :
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 7 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
      @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    let rel : Finset (Fin 7 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 5, 6, 7, 9, 10, 11, 13, 14, 15, 17, 18, 22, 23, 29, 30, 31, 33, 34, 41, 43, 45, 46, 47, 49, 50, 61, 62, 65, 66, 77, 78, 80, 81, 82, 84, 86, 93, 94, 96, 97, 98, 104, 105, 109, 110, 112, 113, 114, 116, 117, 118, 120, 121, 122, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))
    rel = hull 4 rel → False := by
  intro bit InHull hull rel h
  let x : Fin 7 → Bool := fun i => decide (i = 1 ∨ i = 3 ∨ i = 5)
  let z : Fin 7 → Bool := fun i => decide (i = 0)
  let a : Fin 7 → Bool := fun i => decide (i = 1)
  let b : Fin 7 → Bool := fun i => decide (i = 0 ∨ i = 3 ∨ i = 5)
  have hz : z ∈ rel := by simp only [rel, Finset.mem_filter]; decide
  have ha : a ∈ rel := by simp only [rel, Finset.mem_filter]; decide
  have hb : b ∈ rel := by simp only [rel, Finset.mem_filter]; decide
  have hx : x ∉ rel := by simp only [rel, Finset.mem_filter]; decide
  let c : (Fin 7 → Bool) → ZMod 4 := fun p => if p = a then 1 else if p = b then 1 else if p = z then -1 else 0
  have hT : ({z, a, b} : Finset (Fin 7 → Bool)) ⊆ rel := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have hsum : ∀ g : (Fin 7 → Bool) → ZMod 4, (∀ p, p ∉ ({z, a, b} : Finset _) → g p = 0) →
      (∑ p ∈ rel, g p) = g z + (g a + g b) := by
    intro g hg
    rw [← Finset.sum_subset hT (fun p _ hp => hg p hp)]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hc0 : ∀ p, p ∉ ({z, a, b} : Finset _) → c p = 0 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    simp [c, hp.1, hp.2.1, hp.2.2]
  have hmem : x ∈ hull 4 rel := by
    simp only [hull, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨c, ?_, ?_⟩
    · rw [hsum c hc0]; decide
    · intro i
      rw [hsum (fun p => c p * bit 4 (p i)) (fun p hp => by simp [hc0 p hp])]
      revert i; decide
  exact hx (h ▸ hmem)

end PEqualNP.Outside.L_lib_5026

theorem PEqualNP.Outside.L_lib_5026 :
    (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 5, 6, 7, 9, 10, 11, 13, 14, 15, 17, 18, 22, 23, 29, 30, 31, 33, 34, 41, 43, 45, 46, 47, 49, 50, 61, 62, 65, 66, 77, 78, 80, 81, 82, 84, 86, 93, 94, 96, 97, 98, 104, 105, 109, 110, 112, 113, 114, 116, 117, 118, 120, 121, 122, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 4 rel)) := PEqualNP.Outside.L_lib_5026.aux5026
