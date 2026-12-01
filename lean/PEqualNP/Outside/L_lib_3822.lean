import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3822

theorem aux3822 :
    let rel : Finset (Fin 6 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 6, 8, 9, 10, 24, 25, 38, 39, 53, 54, 55, 57, 58, 59, 61, 62, 63} : Finset Nat) ↔ (1 : Nat) = 1))
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 6 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
      @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    hull 4 rel = rel → False := by
  intro rel bit InHull hull h
  let x : Fin 6 → Bool := fun i => decide (i = 0 ∨ i = 1)
  let z : Fin 6 → Bool := fun _ => false
  let a : Fin 6 → Bool := fun i => decide (i = 0)
  let b : Fin 6 → Bool := fun i => decide (i = 1)
  have hz : z ∈ rel := by simp only [rel, Finset.mem_filter]; decide
  have ha : a ∈ rel := by simp only [rel, Finset.mem_filter]; decide
  have hb : b ∈ rel := by simp only [rel, Finset.mem_filter]; decide
  have hx : x ∉ rel := by simp only [rel, Finset.mem_filter]; decide
  let c : (Fin 6 → Bool) → ZMod 4 := fun p => if p = a then 1 else if p = b then 1 else if p = z then -1 else 0
  have hT : ({z, a, b} : Finset (Fin 6 → Bool)) ⊆ rel := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have hsum : ∀ g : (Fin 6 → Bool) → ZMod 4, (∀ p, p ∉ ({z, a, b} : Finset _) → g p = 0) →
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

end PEqualNP.Outside.L_lib_3822

theorem PEqualNP.Outside.L_lib_3822 :
    (¬ (let rel : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 6, 8, 9, 10, 24, 25, 38, 39, 53, 54, 55, 57, 58, 59, 61, 62, 63} : Finset Nat) ↔ (1 : Nat) = 1))
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 6 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
  @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
hull 4 rel = rel)) := PEqualNP.Outside.L_lib_3822.aux3822
