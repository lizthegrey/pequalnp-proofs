import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7389 : (¬ (∃ (n : ℕ) (cs : Fin n → ZMod 6 → Fin 3),
  0 < n ∧
  (∀ k : Fin n, ∀ i : ZMod 6, cs k i ≠ cs k (i + 1)) ∧
  (∀ i : ZMod 6,
    (Finset.univ : Finset (Fin n)).sum (fun k => if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) = 0) ∧
  (∀ i j : ZMod 6, i ≠ j →
    (Finset.univ : Finset (Fin n)).sum (fun k =>
      (if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) *
      (if cs k (j - 1) = cs k (j + 1) then (1 : ℤ) else -1)) = 0))) := by
  rintro ⟨n, cs, hn, hprop, -, hpair⟩
  have fin6 : ∀ a0 a1 a2 a3 a4 a5 : Fin 3, a0 ≠ a1 → a1 ≠ a2 → a2 ≠ a3 → a3 ≠ a4 →
      a4 ≠ a5 → a5 ≠ a0 →
      (0:ℤ) - (if a5 = a1 then (1:ℤ) else -1) * (if a0 = a2 then (1:ℤ) else -1)
        - (if a0 = a2 then (1:ℤ) else -1) * (if a1 = a3 then (1:ℤ) else -1)
        - (if a1 = a3 then (1:ℤ) else -1) * (if a2 = a4 then (1:ℤ) else -1)
        - (if a2 = a4 then (1:ℤ) else -1) * (if a3 = a5 then (1:ℤ) else -1)
        - (if a3 = a5 then (1:ℤ) else -1) * (if a4 = a0 then (1:ℤ) else -1)
        - (if a4 = a0 then (1:ℤ) else -1) * (if a5 = a1 then (1:ℤ) else -1)
        + (if a5 = a1 then (1:ℤ) else -1) * (if a1 = a3 then (1:ℤ) else -1)
        + (if a0 = a2 then (1:ℤ) else -1) * (if a2 = a4 then (1:ℤ) else -1)
        + (if a1 = a3 then (1:ℤ) else -1) * (if a3 = a5 then (1:ℤ) else -1)
        + (if a2 = a4 then (1:ℤ) else -1) * (if a4 = a0 then (1:ℤ) else -1)
        + (if a3 = a5 then (1:ℤ) else -1) * (if a5 = a1 then (1:ℤ) else -1)
        + (if a4 = a0 then (1:ℤ) else -1) * (if a0 = a2 then (1:ℤ) else -1)
        + (if a5 = a1 then (1:ℤ) else -1) * (if a2 = a4 then (1:ℤ) else -1)
        + (if a0 = a2 then (1:ℤ) else -1) * (if a3 = a5 then (1:ℤ) else -1)
        + (if a1 = a3 then (1:ℤ) else -1) * (if a4 = a0 then (1:ℤ) else -1) = 3 := by
    decide
  have e01 : (0 : ZMod 6) - 1 = 5 := by decide
  have e02 : (0 : ZMod 6) + 1 = 1 := by decide
  have e11 : (1 : ZMod 6) - 1 = 0 := by decide
  have e12 : (1 : ZMod 6) + 1 = 2 := by decide
  have e21 : (2 : ZMod 6) - 1 = 1 := by decide
  have e22 : (2 : ZMod 6) + 1 = 3 := by decide
  have e31 : (3 : ZMod 6) - 1 = 2 := by decide
  have e32 : (3 : ZMod 6) + 1 = 4 := by decide
  have e41 : (4 : ZMod 6) - 1 = 3 := by decide
  have e42 : (4 : ZMod 6) + 1 = 5 := by decide
  have e51 : (5 : ZMod 6) - 1 = 4 := by decide
  have e52 : (5 : ZMod 6) + 1 = 0 := by decide
  let z : Fin n → ZMod 6 → ℤ := fun k i => (if cs k (i - 1) = cs k (i + 1) then 1 else -1)
  have hz : ∀ k : Fin n,
      (0:ℤ) - z k 0 * z k 1 - z k 1 * z k 2 - z k 2 * z k 3 - z k 3 * z k 4 - z k 4 * z k 5
        - z k 5 * z k 0
        + z k 0 * z k 2 + z k 1 * z k 3 + z k 2 * z k 4 + z k 3 * z k 5 + z k 4 * z k 0
        + z k 5 * z k 1 + z k 0 * z k 3 + z k 1 * z k 4 + z k 2 * z k 5 = 3 := by
    intro k
    have h := fin6 (cs k 0) (cs k 1) (cs k 2) (cs k 3) (cs k 4) (cs k 5)
      (by simpa [e02] using hprop k 0) (by simpa [e12] using hprop k 1)
      (by simpa [e22] using hprop k 2) (by simpa [e32] using hprop k 3)
      (by simpa [e42] using hprop k 4) (by simpa [e52] using hprop k 5)
    simp only [z, e01, e02, e11, e12, e21, e22, e31, e32, e41, e42, e51, e52]
    simpa using h
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl (fun k _ => hz k)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, 
    Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hsum
  have p : ∀ i j : ZMod 6, i ≠ j →
      (Finset.univ : Finset (Fin n)).sum (fun k => z k i * z k j) = 0 := hpair
  rw [p 0 1 (by decide), p 1 2 (by decide), p 2 3 (by decide), p 3 4 (by decide),
    p 4 5 (by decide), p 5 0 (by decide), p 0 2 (by decide), p 1 3 (by decide),
    p 2 4 (by decide), p 3 5 (by decide), p 4 0 (by decide), p 5 1 (by decide),
    p 0 3 (by decide), p 1 4 (by decide), p 2 5 (by decide)] at hsum
  simp only [nsmul_eq_mul, mul_zero, sub_zero, add_zero, zero_sub, zero_add] at hsum
  omega
