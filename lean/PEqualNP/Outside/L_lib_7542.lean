import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7542 : (∀ {R : Type} [CommRing R] (k : ℕ) (s : Fin (2 * k + 3) → R),
  Finset.univ.prod (fun i : Fin (2 * k + 3) => s (i + 1) - s i) =
    Finset.univ.sum (fun t : Fin (2 * k + 2) =>
      (Finset.univ.filter (fun j : Fin (2 * k + 2) => j < t)).prod
        (fun j => s j.succ + (-1 : R) ^ (j.val + 1) * s 0) *
      (Finset.univ.filter (fun j : Fin (2 * k + 2) => t < j)).prod
        (fun j => s (j.succ + 1) - s j.succ) *
      ((s 0 ^ 2 - 1) - (s t.succ ^ 2 - 1)))) := by
  intro R _ k s

  have core : ∀ (N : ℕ) (σ : ℕ → R), Even N → σ (N + 1) = σ 0 →
      (∏ i ∈ Finset.range (N + 1), (σ (i + 1) - σ i)) =
      ∑ t ∈ Finset.range N, (∏ j ∈ Finset.range t, (σ (j + 1) + (-1 : R) ^ (j + 1) * σ 0)) *
        (∏ j ∈ Finset.Ico (t + 1) N, (σ (j + 2) - σ (j + 1))) *
        ((σ 0 ^ 2 - 1) - (σ (t + 1) ^ 2 - 1)) := by
    intro N σ hN hσ
    set a : ℕ → R := fun j => σ (j + 1) + (-1 : R) ^ (j + 1) * σ 0 with ha
    set b : ℕ → R := fun j => σ (j + 2) - σ (j + 1) with hb
    set W : ℕ → R := fun m => a m * (∏ j ∈ Finset.range m, a j) * ∏ j ∈ Finset.Ico m N, b j
      with hW
    have hstep : ∀ t ∈ Finset.range N,
        (∏ j ∈ Finset.range t, a j) * (∏ j ∈ Finset.Ico (t + 1) N, b j) *
          ((σ 0 ^ 2 - 1) - (σ (t + 1) ^ 2 - 1)) = W t - W (t + 1) := by
      intro t ht
      rw [Finset.mem_range] at ht
      have h2 : ((-1 : R) ^ t) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; simp
      have key : a t * (b t - a (t + 1)) = σ 0 ^ 2 - σ (t + 1) ^ 2 := by
        simp only [ha, hb]
        linear_combination (σ 0) ^ 2 * h2
      simp only [hW]
      rw [Finset.prod_eq_prod_Ico_succ_bot ht, Finset.prod_range_succ]
      linear_combination ((∏ j ∈ Finset.range t, a j) * ∏ j ∈ Finset.Ico (t + 1) N, b j) * key
        - 2 * ((∏ j ∈ Finset.range t, a j) * ∏ j ∈ Finset.Ico (t + 1) N, b j) * σ 0 ^ 2 * h2
    rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub']
    have haN : a N = 0 := by
      simp only [ha, hσ]
      rw [pow_succ, hN.neg_one_pow]; ring
    simp only [hW, haN, zero_mul, sub_zero, Finset.prod_range_zero, mul_one]
    rw [Finset.prod_range_succ', ← Finset.range_eq_Ico]
    simp only [hb, ha]
    ring_nf

  let σ : ℕ → R := fun i => if h : i < 2 * k + 3 then s ⟨i, h⟩ else s 0
  have hs : ∀ i : Fin (2 * k + 3), s i = σ i.val := by
    intro i; simp [σ, i.isLt]
  have hs1 : ∀ i : Fin (2 * k + 3), s (i + 1) = σ (i.val + 1) := by
    intro i
    by_cases h : i.val + 1 < 2 * k + 3
    · have : i + 1 = ⟨i.val + 1, h⟩ := by
        ext; simp [Fin.val_add, Nat.mod_eq_of_lt h]
      simp [σ, h, this]
    · have hi : i.val = 2 * k + 2 := by have := i.isLt; omega
      have : i + 1 = 0 := by
        ext; simp [Fin.val_add, hi]
      simp [σ, h, this]
  have hfilt_lt : ∀ (n : ℕ) (t : Fin n) (g : ℕ → R),
      (Finset.univ.filter (fun j : Fin n => j < t)).prod (fun j => g j.val) =
        ∏ j ∈ Finset.range t.val, g j := by
    intro n t g
    rw [Finset.prod_filter]
    rw [show (∏ a : Fin n, if a < t then g a.val else 1) =
        ∏ i ∈ Finset.range n, (if i < t.val then g i else 1) from by
      rw [← Fin.prod_univ_eq_prod_range (fun i => if i < t.val then g i else 1) n]
      refine Finset.prod_congr rfl (fun a _ => ?_)
      simp only [Fin.lt_def]]
    rw [← Finset.prod_filter]
    congr 1
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; have := t.isLt; omega
  have hfilt_gt : ∀ (n : ℕ) (t : Fin n) (g : ℕ → R),
      (Finset.univ.filter (fun j : Fin n => t < j)).prod (fun j => g j.val) =
        ∏ j ∈ Finset.Ico (t.val + 1) n, g j := by
    intro n t g
    rw [Finset.prod_filter]
    rw [show (∏ a : Fin n, if t < a then g a.val else 1) =
        ∏ i ∈ Finset.range n, (if t.val < i then g i else 1) from by
      rw [← Fin.prod_univ_eq_prod_range (fun i => if t.val < i then g i else 1) n]
      refine Finset.prod_congr rfl (fun a _ => ?_)
      simp only [Fin.lt_def]]
    rw [← Finset.prod_filter]
    congr 1
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  have hσN : σ (2 * k + 2 + 1) = σ 0 := by simp [σ]
  have hE : Even (2 * k + 2) := ⟨k + 1, by ring⟩
  have hL : Finset.univ.prod (fun i : Fin (2 * k + 3) => s (i + 1) - s i) =
      ∏ i ∈ Finset.range (2 * k + 2 + 1), (σ (i + 1) - σ i) := by
    simp only [hs1, hs]
    exact Fin.prod_univ_eq_prod_range (fun i => σ (i + 1) - σ i) (2 * k + 3)
  rw [hL, core (2 * k + 2) σ hE hσN, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  have e1 := hfilt_lt (2 * k + 2) t (fun j => σ (j + 1) + (-1 : R) ^ (j + 1) * σ 0)
  have e2 := hfilt_gt (2 * k + 2) t (fun j => σ (j + 2) - σ (j + 1))
  have h0 : s 0 = σ 0 := by simp [σ]
  have hsucc : ∀ j : Fin (2 * k + 2), s j.succ = σ (j.val + 1) := by
    intro j; rw [hs]; simp
  have hsucc1 : ∀ j : Fin (2 * k + 2), s (j.succ + 1) = σ (j.val + 2) := by
    intro j; rw [hs1]; simp
  simp only [hsucc, hsucc1, h0]
  rw [e1, e2]
