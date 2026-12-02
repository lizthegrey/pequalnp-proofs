import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6436 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3179045907 : Nat) + (1403395054 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hh
  obtain ⟨cover, hcard, h⟩ := hh

  let P : Fin 16 → Nat := ![1, 4, 13, 14, 19, 21, 22, 24, 31, 37, 38, 43, 44, 50, 57, 62]
  let Q : Fin 16 → Fin 16 → Nat := ![![0, 5, 5, 2, 3, 5, 2, 8, 3, 5, 2, 3, 5, 2, 9, 2], ![5, 0, 5, 6, 2, 5, 6, 8, 5, 5, 6, 2, 12, 2, 5, 6], ![5, 5, 0, 12, 3, 5, 5, 8, 15, 5, 5, 9, 12, 2, 9, 12], ![2, 6, 12, 0, 2, 5, 6, 8, 15, 5, 6, 11, 12, 2, 8, 30], ![3, 2, 3, 2, 0, 17, 23, 16, 23, 3, 2, 3, 2, 51, 17, 23], ![5, 5, 5, 5, 17, 0, 23, 16, 23, 5, 5, 3, 5, 16, 17, 23], ![2, 6, 5, 6, 23, 23, 0, 16, 23, 5, 6, 2, 6, 54, 16, 30], ![8, 8, 8, 8, 16, 16, 16, 0, 25, 5, 2, 8, 8, 16, 25, 30], ![3, 5, 15, 15, 23, 23, 23, 25, 0, 5, 6, 11, 12, 23, 25, 30], ![5, 5, 5, 5, 3, 5, 5, 5, 5, 0, 36, 45, 36, 32, 45, 36], ![2, 6, 5, 6, 2, 5, 6, 2, 6, 36, 0, 42, 36, 54, 32, 46], ![3, 2, 9, 11, 3, 3, 2, 8, 11, 45, 42, 0, 42, 42, 59, 42], ![5, 12, 12, 12, 2, 5, 6, 8, 12, 36, 36, 42, 0, 32, 45, 46], ![2, 2, 2, 2, 51, 16, 54, 16, 23, 32, 54, 42, 32, 0, 48, 54], ![9, 5, 9, 8, 17, 17, 16, 25, 25, 45, 32, 59, 45, 48, 0, 58], ![2, 6, 12, 30, 23, 23, 30, 30, 30, 36, 46, 42, 46, 54, 58, 0]]
  let pt : Nat → Fin 6 → Bool := fun n i => Nat.testBit n i
  have hcode : ∀ x : Fin 6 → Bool, (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) =
      (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
      (if x 3 then 8 else 0) + (if x 4 then 16 else 0) + (if x 5 then 32 else 0) := by
    intro x; simp [Fin.sum_univ_six]
  have hon : ∀ k : Fin 16, Nat.testBit ((3179045907 : Nat) + (1403395054 : Nat) * 4294967296)
      ((if pt (P k) 0 then 1 else 0) + (if pt (P k) 1 then 2 else 0) + (if pt (P k) 2 then 4 else 0) +
      (if pt (P k) 3 then 8 else 0) + (if pt (P k) 4 then 16 else 0) + (if pt (P k) 5 then 32 else 0)) = true := by
    decide
  have hoff : ∀ k l : Fin 16, k ≠ l → Nat.testBit ((3179045907 : Nat) + (1403395054 : Nat) * 4294967296)
      ((if pt (Q k l) 0 then 1 else 0) + (if pt (Q k l) 1 then 2 else 0) + (if pt (Q k l) 2 then 4 else 0) +
      (if pt (Q k l) 3 then 8 else 0) + (if pt (Q k l) 4 then 16 else 0) + (if pt (Q k l) 5 then 32 else 0)) = false := by
    decide
  have key : ∀ a : Fin 3, ∀ k l : Fin 16, ∀ i : Fin 6, k ≠ l →
      (a = 2 ∨ a = (if pt (P k) i then 1 else 0)) → (a = 2 ∨ a = (if pt (P l) i then 1 else 0)) →
      (a = 2 ∨ a = (if pt (Q k l) i then 1 else 0)) := by
    decide
  have hcov : ∀ k : Fin 16, ∃ c ∈ cover, ∀ i : Fin 6, c i = 2 ∨ c i = (if pt (P k) i then 1 else 0) := by
    intro k
    have := (h (pt (P k))).1
    simp only [hcode] at this
    exact this (hon k)
  choose f hf hfc using hcov
  have hinj : Set.InjOn f (Finset.univ : Finset (Fin 16)) := by
    intro k _ l _ hkl
    by_contra hne
    have hq : ∀ i : Fin 6, f k i = 2 ∨ f k i = (if pt (Q k l) i then 1 else 0) := by
      intro i
      exact key (f k i) k l i hne (hfc k i) (hkl ▸ hfc l i)
    have := (h (pt (Q k l))).2 ⟨f k, hf k, hq⟩
    simp only [hcode] at this
    rw [hoff k l hne] at this
    exact Bool.false_ne_true this
  have := Finset.card_le_card_of_injOn f (fun k _ => hf k) hinj
  simp at this
  omega
