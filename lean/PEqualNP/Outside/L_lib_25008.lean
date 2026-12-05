
import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25008 : (
  ∀ (n : ℕ) (adj H : Fin n → Fin n → Bool) (v : Fin n),
    (∀ u w, adj u w = adj w u) → (∀ u, adj u u = false) →
    (∀ u w, H u w = H w u) → (∀ u, H u u = false) → (∀ u w, adj u w = true → H u w = true) →
    (∀ x y, x ≠ y → H v x = true → H v y = true → H x y = true) →
    (∀ a b c, H a b = true → H b c = true → adj a c = true → adj a b = false → adj b c = false → False) →
    (∀ a k, adj v a = true → H v k = true → adj v k = false → adj a k = true) ∧
    (∀ k l, H v k = true → H v l = true → adj v k = false → adj v l = false → adj k l = false)
  ) := by
  intro n adj H v hadj _ hH _ hsub hclq htri
  refine ⟨?_, ?_⟩
  · intro a k hva hvk hnvk
    have hak : a ≠ k := by
      rintro rfl
      rw [hva] at hnvk
      exact Bool.noConfusion hnvk
    have hHak : H a k = true := hclq a k hak (hsub v a hva) hvk
    cases hk : adj a k with
    | true => rfl
    | false =>
      exfalso
      exact htri v k a hvk (by rw [hH]; exact hHak) hva hnvk (by rw [hadj]; exact hk)
  · intro k l hvk hvl hnvk hnvl
    cases hkl : adj k l with
    | false => rfl
    | true =>
      exfalso
      exact htri k v l (by rw [hH]; exact hvk) hvl hkl (by rw [hadj]; exact hnvk) hnvl
