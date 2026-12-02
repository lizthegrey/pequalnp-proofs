import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_gct_194 : (∀ c d : ℂ, (∑ f : Fin 4 ↪ Fin 5, ∏ j : Fin 4, (1 + (if (f j).val = 4 then d * (if j.val = 0 then (1 : ℂ) else if j.val = 1 then -1 else 0) else c * (if j.val = (f j).val then (1 : ℂ) else if j.val = ((f j).val + 1) % 4 then Complex.I else if j.val = ((f j).val + 2) % 4 then -Complex.I else -1)))) = 120) := by
  intro c d
  have hemb : ∀ g : (Fin 4 → Fin 5) → ℂ, ∑ f : Fin 4 ↪ Fin 5, g f
      = ∑ a : Fin 4 → Fin 5, if Function.Injective a then g a else 0 := by
    intro g
    rw [← Finset.sum_filter, Finset.sum_subtype (p := Function.Injective) _ (by simp)]
    exact (Equiv.sum_comp (Equiv.subtypeInjectiveEquivEmbedding _ _) (fun f : Fin 4 ↪ Fin 5 => g f)).symm
  have hpi : ∀ (n : ℕ) (F : (Fin (n+1) → Fin 5) → ℂ), ∑ a, F a = ∑ x : Fin 5, ∑ y : Fin n → Fin 5, F (Matrix.vecCons x y) := by
    intro n F
    rw [← (Fin.consEquiv (fun _ => Fin 5)).sum_comp, Fintype.sum_prod_type]
    rfl
  have hpi0 : ∀ (F : (Fin 0 → Fin 5) → ℂ), ∑ a, F a = F ![] := by
    intro F
    rw [Fintype.sum_unique]; congr 1

  set M : Fin 5 → Fin 4 → ℂ := fun r j => (if r.val = 4 then d * (if j.val = 0 then (1 : ℂ) else if j.val = 1 then -1 else 0) else c * (if j.val = r.val then (1 : ℂ) else if j.val = (r.val + 1) % 4 then Complex.I else if j.val = (r.val + 2) % 4 then -Complex.I else -1)) with hM
  have h1 : ∀ f : Fin 4 ↪ Fin 5, (∏ j : Fin 4, (1 + (if (f j).val = 4 then d * (if j.val = 0 then (1 : ℂ) else if j.val = 1 then -1 else 0) else c * (if j.val = (f j).val then (1 : ℂ) else if j.val = ((f j).val + 1) % 4 then Complex.I else if j.val = ((f j).val + 2) % 4 then -Complex.I else -1))))
     = ∏ j : Fin 4, (1 + M (f j) j) := fun f => rfl
  simp only [h1]
  rw [hemb (fun a => ∏ j : Fin 4, (1 + M (a j) j))]
  rw [hpi 3]; simp only [hpi 2, hpi 1, hpi 0, hpi0]
  have hinj : ∀ a b e g : Fin 5, Function.Injective (Fin.cons a (Fin.cons b (Fin.cons e (Fin.cons g (default : Fin 0 → Fin 5)))) : Fin 4 → Fin 5)
      ↔ (a ≠ b ∧ a ≠ e ∧ a ≠ g ∧ b ≠ e ∧ b ≠ g ∧ e ≠ g) := by decide
  have hinj : ∀ a b e g : Fin 5, Function.Injective ![a, b, e, g]
      ↔ (a ≠ b ∧ a ≠ e ∧ a ≠ g ∧ b ≠ e ∧ b ≠ g ∧ e ≠ g) := by decide
  simp only [Fin.prod_univ_four, hinj]
  simp only [Fin.sum_univ_five]
  simp only [ne_eq, Fin.reduceEq, not_false_eq_true, not_true_eq_false, and_true, and_false, false_and, true_and, ite_true, ite_false, add_zero, zero_add]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, add_zero, zero_add]
  have hM00 : M 0 0 = c := by simp [hM]
  have hM01 : M 0 1 = c * Complex.I := by simp [hM]
  have hM02 : M 0 2 = c * -Complex.I := by simp [hM]
  have hM03 : M 0 3 = c * -1 := by simp [hM]
  have hM10 : M 1 0 = c * -1 := by simp [hM]
  have hM11 : M 1 1 = c := by simp [hM]
  have hM12 : M 1 2 = c * Complex.I := by simp [hM]
  have hM13 : M 1 3 = c * -Complex.I := by simp [hM]
  have hM20 : M 2 0 = c * -Complex.I := by simp [hM]
  have hM21 : M 2 1 = c * -1 := by simp [hM]
  have hM22 : M 2 2 = c := by simp [hM]
  have hM23 : M 2 3 = c * Complex.I := by simp [hM]
  have hM30 : M 3 0 = c * Complex.I := by simp [hM]
  have hM31 : M 3 1 = c * -Complex.I := by simp [hM]
  have hM32 : M 3 2 = c * -1 := by simp [hM]
  have hM33 : M 3 3 = c := by simp [hM]
  have hM40 : M 4 0 = d * 1 := by simp [hM]
  have hM41 : M 4 1 = d * -1 := by simp [hM]
  have hM42 : M 4 2 = d * 0 := by simp [hM]
  have hM43 : M 4 3 = d * 0 := by simp [hM]
  simp only [hM00, hM01, hM02, hM03, hM10, hM11, hM12, hM13, hM20, hM21, hM22, hM23, hM30, hM31, hM32, hM33, hM40, hM41, hM42, hM43]
  have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  ring_nf
  simp only [Complex.I_sq, h3, Complex.I_pow_four]
  ring_nf
