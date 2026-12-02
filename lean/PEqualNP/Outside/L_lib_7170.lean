import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7170

def code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
def N : Nat := (3210401185 : Nat) + (1709388839 : Nat) * 4294967296
def P : Fin 14 → Nat := ![0, 7, 14, 17, 22, 26, 28, 31, 34, 37, 44, 48, 55, 62]
def Y : Fin 14 → Fin 14 → Nat := ![
    ![0, 1, 2, 1, 2, 2, 4, 1, 2, 1, 4, 16, 1, 2],
    ![1, 0, 6, 1, 6, 2, 4, 23, 2, 39, 4, 1, 23, 6],
    ![2, 6, 0, 1, 6, 30, 30, 30, 2, 4, 46, 2, 6, 30],
    ![1, 1, 1, 0, 16, 16, 16, 21, 1, 1, 1, 16, 21, 16],
    ![2, 6, 6, 16, 0, 18, 30, 23, 2, 4, 4, 16, 23, 30],
    ![2, 2, 30, 16, 18, 0, 30, 30, 2, 1, 30, 16, 18, 30],
    ![4, 4, 30, 16, 30, 30, 0, 30, 2, 4, 60, 16, 21, 30],
    ![1, 23, 30, 21, 23, 30, 30, 0, 2, 13, 13, 16, 23, 30],
    ![2, 2, 2, 1, 2, 2, 2, 2, 0, 35, 36, 50, 35, 38],
    ![1, 39, 4, 1, 4, 1, 4, 13, 35, 0, 36, 36, 39, 36],
    ![4, 4, 46, 1, 4, 30, 60, 13, 36, 36, 0, 36, 36, 46],
    ![16, 1, 2, 16, 16, 16, 16, 16, 50, 36, 36, 0, 50, 50],
    ![1, 23, 6, 21, 23, 18, 21, 23, 35, 39, 36, 50, 0, 63],
    ![2, 6, 30, 16, 30, 30, 30, 30, 38, 36, 46, 50, 63, 0]]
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

end PEqualNP.Outside.L_lib_7170

theorem PEqualNP.Outside.L_lib_7170 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3210401185 : Nat) + (1709388839 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hS
  obtain ⟨cover, hc, h⟩ := hS
  have hpt : ∀ j : Fin 14, ∃ c ∈ cover, L_lib_7170.mem c (L_lib_7170.pt j) := fun j => (h (L_lib_7170.pt j)).1 (L_lib_7170.pt_true j)
  choose g hg hm using hpt
  have inj : Function.Injective g := by
    intro a b hab
    by_contra hne
    have hy := L_lib_7170.mem_join (g a) a b hne (hm a) (hab ▸ hm b)
    have h2 := (h (L_lib_7170.yp a b)).2 ⟨g a, hg a, hy⟩
    have h3 := (L_lib_7170.y_ok a b hne).2
    exact absurd (h2.symm.trans h3) (by decide)
  have hsub : Finset.univ.image g ⊆ cover := by
    intro c hc'
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc'
    exact hg j
  have h13x : (Finset.univ.image g).card = 14 := by
    rw [Finset.card_image_of_injective _ inj]; simp
  have := Finset.card_le_card hsub
  omega

