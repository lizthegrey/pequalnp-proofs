import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6312

def code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
def N : Nat := (300932777 : Nat) + (2139832196 : Nat) * 4294967296
def P : Fin 14 → Nat := ![0, 3, 5, 9, 10, 12, 17, 22, 24, 34, 55, 59, 61, 62]
def Y : Fin 14 → Fin 14 → Nat := ![
    ![0, 1, 1, 1, 2, 4, 1, 2, 8, 2, 1, 1, 1, 2],
    ![1, 0, 1, 1, 2, 1, 1, 2, 1, 2, 35, 27, 1, 2],
    ![1, 1, 0, 1, 1, 4, 1, 4, 1, 1, 37, 1, 13, 4],
    ![1, 1, 1, 0, 8, 8, 1, 1, 8, 1, 1, 25, 13, 8],
    ![2, 2, 1, 8, 0, 8, 1, 2, 8, 2, 2, 26, 8, 26],
    ![4, 1, 4, 8, 8, 0, 1, 4, 8, 2, 4, 8, 13, 30],
    ![1, 1, 1, 1, 1, 1, 0, 20, 25, 1, 53, 25, 25, 20],
    ![2, 2, 4, 1, 2, 4, 20, 0, 20, 2, 54, 26, 20, 30],
    ![8, 1, 1, 8, 8, 8, 25, 20, 0, 2, 20, 25, 25, 26],
    ![2, 2, 1, 1, 2, 2, 1, 2, 2, 0, 35, 35, 32, 38],
    ![1, 35, 37, 1, 2, 4, 53, 54, 20, 35, 0, 63, 53, 54],
    ![1, 27, 1, 25, 26, 8, 25, 26, 25, 35, 63, 0, 63, 63],
    ![1, 1, 13, 13, 8, 13, 25, 20, 25, 32, 53, 63, 0, 63],
    ![2, 2, 4, 8, 26, 30, 20, 30, 26, 38, 54, 63, 63, 0]]
def pt (j : Fin 14) : Fin 6 → Bool := fun i => Nat.testBit (P j) i
def yp (a b : Fin 14) : Fin 6 → Bool := fun i => Nat.testBit (Y a b) i
def mem (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)

theorem pt_true : ∀ j : Fin 14, Nat.testBit N (code (pt j)) = true := by decide +kernel

theorem y_ok : ∀ a b : Fin 14, a ≠ b →
    (∀ i : Fin 6, pt a i = pt b i → yp a b i = pt a i) ∧ Nat.testBit N (code (yp a b)) = false := by
  decide +kernel

theorem local_join : ∀ (ci : Fin 3) (u v w : Bool), (u = v → w = u) →
    (ci = 2 ∨ ci = if u then 1 else 0) → (ci = 2 ∨ ci = if v then 1 else 0) →
    (ci = 2 ∨ ci = if w then 1 else 0) := by decide

theorem mem_join (c : Fin 6 → Fin 3) (a b : Fin 14) (h : a ≠ b)
    (ha : mem c (pt a)) (hb : mem c (pt b)) : mem c (yp a b) := fun i =>
  local_join (c i) (pt a i) (pt b i) (yp a b i) ((y_ok a b h).1 i) (ha i) (hb i)

end PEqualNP.Outside.L_lib_6312

open PEqualNP.Outside.L_lib_6312 in
theorem PEqualNP.Outside.L_lib_6312 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((300932777 : Nat) + (2139832196 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hS
  obtain ⟨cover, hc, h⟩ := hS
  have hpt : ∀ j : Fin 14, ∃ c ∈ cover, mem c (pt j) := fun j => (h (pt j)).1 (pt_true j)
  choose g hg hm using hpt
  have inj : Function.Injective g := by
    intro a b hab
    by_contra hne
    have hy := mem_join (g a) a b hne (hm a) (hab ▸ hm b)
    have h2 := (h (yp a b)).2 ⟨g a, hg a, hy⟩
    have h3 := (y_ok a b hne).2
    exact absurd (h2.symm.trans h3) (by decide)
  have hsub : Finset.univ.image g ⊆ cover := by
    intro c hc'
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc'
    exact hg j
  have h14x : (Finset.univ.image g).card = 14 := by
    rw [Finset.card_image_of_injective _ inj]; simp
  have := Finset.card_le_card hsub
  omega

