import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7236

def code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
def N : Nat := (3807558120 : Nat) + (2360829150 : Nat) * 4294967296
def P : Fin 15 → Nat := ![5, 6, 11, 12, 20, 25, 30, 35, 36, 45, 46, 49, 50, 55, 59]
def Y : Fin 15 → Fin 15 → Nat := ![
    ![0, 4, 1, 4, 4, 1, 4, 1, 4, 37, 4, 1, 0, 37, 1],
    ![4, 0, 2, 4, 4, 0, 14, 2, 4, 4, 14, 0, 2, 54, 2],
    ![1, 2, 0, 9, 0, 9, 10, 43, 0, 9, 10, 1, 2, 19, 27],
    ![4, 4, 9, 0, 4, 9, 14, 0, 4, 44, 14, 0, 0, 4, 9],
    ![4, 4, 0, 4, 0, 16, 28, 0, 4, 4, 4, 16, 16, 54, 16],
    ![1, 0, 9, 9, 16, 0, 24, 1, 0, 9, 9, 57, 16, 19, 27],
    ![4, 14, 10, 14, 28, 24, 0, 2, 4, 14, 14, 16, 18, 54, 26],
    ![1, 2, 43, 0, 0, 1, 2, 0, 32, 37, 43, 51, 51, 51, 43],
    ![4, 4, 0, 4, 4, 0, 4, 32, 0, 37, 44, 32, 32, 37, 32],
    ![37, 4, 9, 44, 4, 9, 14, 37, 37, 0, 44, 37, 32, 37, 41],
    ![4, 14, 10, 14, 4, 9, 14, 43, 44, 44, 0, 32, 54, 47, 43],
    ![1, 0, 1, 0, 16, 57, 16, 51, 32, 37, 32, 0, 51, 51, 51],
    ![0, 2, 2, 0, 16, 16, 18, 51, 32, 32, 54, 51, 0, 51, 51],
    ![37, 54, 19, 4, 54, 19, 54, 51, 37, 37, 47, 51, 51, 0, 51],
    ![1, 2, 27, 9, 16, 27, 26, 43, 32, 41, 43, 51, 51, 51, 0]]
def pt (j : Fin 15) : Fin 6 → Bool := fun i => Nat.testBit (P j) i
def yp (a b : Fin 15) : Fin 6 → Bool := fun i => Nat.testBit (Y a b) i
def mem (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)

theorem pt_true : ∀ j : Fin 15, Nat.testBit N (code (pt j)) = true := by decide +kernel

theorem y_ok : ∀ a b : Fin 15, a ≠ b →
    (∀ i : Fin 6, pt a i = pt b i → yp a b i = pt a i) ∧ Nat.testBit N (code (yp a b)) = false := by
  decide +kernel

theorem local_join : ∀ (ci : Fin 3) (u v w : Bool), (u = v → w = u) →
    (ci = 2 ∨ ci = if u then 1 else 0) → (ci = 2 ∨ ci = if v then 1 else 0) →
    (ci = 2 ∨ ci = if w then 1 else 0) := by decide

theorem mem_join (c : Fin 6 → Fin 3) (a b : Fin 15) (h : a ≠ b)
    (ha : mem c (pt a)) (hb : mem c (pt b)) : mem c (yp a b) := fun i =>
  local_join (c i) (pt a i) (pt b i) (yp a b i) ((y_ok a b h).1 i) (ha i) (hb i)

end PEqualNP.Outside.L_lib_7236

theorem PEqualNP.Outside.L_lib_7236 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3807558120 : Nat) + (2360829150 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hS
  obtain ⟨cover, hc, h⟩ := hS
  have hpt : ∀ j : Fin 15, ∃ c ∈ cover, L_lib_7236.mem c (L_lib_7236.pt j) := fun j => (h (L_lib_7236.pt j)).1 (L_lib_7236.pt_true j)
  choose g hg hm using hpt
  have inj : Function.Injective g := by
    intro a b hab
    by_contra hne
    have hy := L_lib_7236.mem_join (g a) a b hne (hm a) (hab ▸ hm b)
    have h2 := (h (L_lib_7236.yp a b)).2 ⟨g a, hg a, hy⟩
    have h3 := (L_lib_7236.y_ok a b hne).2
    exact absurd (h2.symm.trans h3) (by decide)
  have hsub : Finset.univ.image g ⊆ cover := by
    intro c hc'
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc'
    exact hg j
  have h13x : (Finset.univ.image g).card = 15 := by
    rw [Finset.card_image_of_injective _ inj]; simp
  have := Finset.card_le_card hsub
  omega

