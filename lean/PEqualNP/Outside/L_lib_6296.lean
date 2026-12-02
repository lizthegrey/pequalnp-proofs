import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6296_aux

def N : Nat := (3702309653 : Nat) + (1939165837 : Nat) * 4294967296

def code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0

def cov (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)

instance (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Decidable (cov c x) := by
  unfold cov; infer_instance

def bits (m : Nat) : Fin 6 → Bool := fun i => m.testBit i

def P : Fin 15 → Nat := ![4, 8, 15, 21, 26, 28, 35, 41, 44, 52, 55, 61, 2, 32, 50]

def W : Fin 15 → Nat := ![2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]

def F : Fin 32 → Nat := ![1, 3, 5, 6, 7, 10, 11, 12, 13, 16, 17, 20, 22, 24, 25, 29,
  33, 36, 37, 38, 40, 42, 43, 45, 47, 49, 51, 53, 54, 58, 59, 63]

theorem key : ∀ a0 a1 a2 a3 a4 a5 : Fin 3,
    (∑ i : Fin 15, if cov ![a0, a1, a2, a3, a4, a5] (bits (P i)) then W i else 0) ≤ 2 ∨
    ∃ j : Fin 32, cov ![a0, a1, a2, a3, a4, a5] (bits (F j)) := by
  decide +kernel

theorem Ptrue : ∀ i : Fin 15, Nat.testBit N (code (bits (P i))) = true := by
  decide +kernel

theorem Ffalse : ∀ j : Fin 32, Nat.testBit N (code (bits (F j))) = false := by
  decide +kernel

theorem Wsum : ∑ i : Fin 15, W i = 27 := by decide +kernel

end PEqualNP.Outside.L_lib_6296_aux

open PEqualNP.Outside.L_lib_6296_aux in
theorem PEqualNP.Outside.L_lib_6296 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3702309653 : Nat) + (1939165837 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  change ¬ ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool,
    (Nat.testBit N (code x) = true ↔ ∃ cube ∈ cover, cov cube x)
  rintro ⟨cover, hcard, hiff⟩
  have hcube : ∀ c ∈ cover,
      (∑ i : Fin 15, if cov c (bits (P i)) then W i else 0) ≤ 2 := by
    intro c hc
    have hc' : (![c 0, c 1, c 2, c 3, c 4, c 5] : Fin 6 → Fin 3) = c := by
      funext i; fin_cases i <;> rfl
    have hk := key (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)
    rw [hc'] at hk
    rcases hk with hk | ⟨j, hj⟩
    · exact hk
    · exfalso
      have h1 := (hiff (bits (F j))).2 ⟨c, hc, hj⟩
      rw [Ffalse j] at h1
      exact Bool.false_ne_true h1
  have hpt : ∀ i : Fin 15, ∃ c ∈ cover, cov c (bits (P i)) := fun i => (hiff _).1 (Ptrue i)
  have hle : ∑ i : Fin 15, W i ≤
      ∑ i : Fin 15, ∑ c ∈ cover, (if cov c (bits (P i)) then W i else 0) := by
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨c, hc, hcv⟩ := hpt i
    have := Finset.single_le_sum (f := fun c => if cov c (bits (P i)) then W i else 0)
      (fun _ _ => Nat.zero_le _) hc
    simpa [hcv] using this
  rw [Finset.sum_comm] at hle
  have h2 : ∑ c ∈ cover, (∑ i : Fin 15, if cov c (bits (P i)) then W i else 0) ≤
      ∑ c ∈ cover, 2 := Finset.sum_le_sum hcube
  rw [Finset.sum_const, smul_eq_mul] at h2
  rw [Wsum] at hle
  omega
