import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_604



variable {n : ℕ}

noncomputable def cnt (M : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) : ℕ :=
  (M.filter (fun e => π e.1 = e.2)).card

noncomputable def chi (M : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) : ℤ :=
  if cnt M π % 2 = 1 then -1 else 1

noncomputable def ind (Q : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) : ℤ :=
  if ∀ e ∈ Q, π e.1 = e.2 then 1 else 0

noncomputable def D (w : Equiv.Perm (Fin n) → ℤ) (P : Finset (Fin n × Fin n)) : ℤ :=
  ∑ π, if ∀ e ∈ P, π e.1 = e.2 then w π else 0

noncomputable def T (M : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) : ℤ :=
  ∑ Q ∈ M.powerset.erase ∅, (-2 : ℤ) ^ (Q.card - 1) * ind Q π

noncomputable def restrict (w : Equiv.Perm (Fin n) → ℤ) (M0 : Finset (Fin n × Fin n)) (b0 : Bool)
    (π : Equiv.Perm (Fin n)) : ℤ :=
  if (cnt M0 π % 2 = 1 ↔ b0 = true) then w π else 0

def Lw (m : ℤ) (d : ℕ) (w : Equiv.Perm (Fin n) → ℤ) : Prop :=
  ∀ (M : Fin d → Finset (Fin n × Fin n)) (b : Fin d → Bool) (Z : Finset (Fin n × Fin n)),
    m ∣ ∑ π, if (∀ i, (cnt (M i) π % 2 = 1 ↔ b i = true)) then w π * chi Z π else 0

def Rw (m : ℤ) (d : ℕ) (w : Equiv.Perm (Fin n) → ℤ) : Prop :=
  ∀ P : Finset (Fin n × Fin n), m ∣ 2 ^ (P.card - d) * D w P

lemma chi_expand (M : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) :
    chi M π = ∑ Q ∈ M.powerset, (-2 : ℤ) ^ Q.card * ind Q π := by
  have h1 : chi M π = (-1 : ℤ) ^ (cnt M π) := by
    unfold chi
    rcases Nat.even_or_odd (cnt M π) with h | h
    · rw [h.neg_one_pow, if_neg]; rw [Nat.even_iff] at h; omega
    · rw [h.neg_one_pow, if_pos]; rwa [Nat.odd_iff] at h
  have h2 : (-1 : ℤ) ^ (cnt M π) =
      ∏ e ∈ M, (((-2 : ℤ) * (if π e.1 = e.2 then 1 else 0)) + 1) := by
    unfold cnt
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro e _
    split_ifs <;> norm_num
  rw [h1, h2, Finset.prod_add]
  apply Finset.sum_congr rfl
  intro Q _
  rw [Finset.prod_const_one, mul_one]
  unfold ind
  rw [show (∏ e ∈ Q, ((-2 : ℤ) * if π e.1 = e.2 then 1 else 0)) =
      ∏ e ∈ Q, (if π e.1 = e.2 then (-2 : ℤ) else 0) from
      Finset.prod_congr rfl (fun e _ => by split_ifs <;> simp)]
  rw [Finset.prod_ite_zero, Finset.prod_const]
  split_ifs <;> simp

lemma sum_chi (w : Equiv.Perm (Fin n) → ℤ) (M : Finset (Fin n × Fin n)) :
    ∑ π, w π * chi M π = ∑ Q ∈ M.powerset, (-2 : ℤ) ^ Q.card * D w Q := by
  simp_rw [chi_expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro Q _
  unfold D ind
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  split_ifs <;> ring

lemma T_eq (M : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) :
    T M π = if cnt M π % 2 = 1 then 1 else 0 := by
  have key : ∑ Q ∈ M.powerset, (-2 : ℤ) ^ Q.card * ind Q π = 1 + (-2) * T M π := by
    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset M)]
    unfold T
    rw [Finset.mul_sum]
    congr 1
    · simp [ind]
    · apply Finset.sum_congr rfl
      intro Q hQ
      have hne : Q ≠ ∅ := (Finset.mem_erase.1 hQ).1
      have hc : 1 ≤ Q.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hne)
      obtain ⟨k, hk⟩ : ∃ k, Q.card = k + 1 := ⟨Q.card - 1, by omega⟩
      rw [hk, pow_succ]
      simp only [Nat.add_sub_cancel]
      ring
  have hc := chi_expand M π
  rw [key] at hc
  unfold chi at hc
  split_ifs at hc ⊢ <;> omega

lemma D_union (w : Equiv.Perm (Fin n) → ℤ) (P Q : Finset (Fin n × Fin n)) :
    D w (P ∪ Q) = ∑ π, (if ∀ e ∈ P, π e.1 = e.2 then w π else 0) * ind Q π := by
  unfold D ind
  apply Finset.sum_congr rfl
  intro π _
  by_cases h1 : ∀ e ∈ P, π e.1 = e.2 <;> by_cases h2 : ∀ e ∈ Q, π e.1 = e.2
  · rw [if_pos, if_pos h1, if_pos h2, mul_one]
    intro e he
    rcases Finset.mem_union.1 he with h | h
    · exact h1 e h
    · exact h2 e h
  · rw [if_neg, if_pos h1, if_neg h2, mul_zero]
    intro h; exact h2 (fun e he => h e (Finset.mem_union_right _ he))
  · rw [if_neg, if_neg h1, zero_mul]
    intro h; exact h1 (fun e he => h e (Finset.mem_union_left _ he))
  · rw [if_neg, if_neg h1, zero_mul]
    intro h; exact h1 (fun e he => h e (Finset.mem_union_left _ he))

lemma dvd_aux {m x : ℤ} {k a j : ℕ} (h : m ∣ 2 ^ k * x) (hk : k ≤ a + j) :
    m ∣ 2 ^ a * ((-2) ^ j * x) := by
  have e : (2 : ℤ) ^ (a + j) = 2 ^ (a + j - k) * 2 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  have e2 : (2 : ℤ) ^ a * ((-2) ^ j * x) = (-1) ^ j * 2 ^ (a + j) * x := by
    rw [pow_add, show (-2 : ℤ) = -1 * 2 by norm_num, mul_pow]; ring
  rw [e2, e, show (-1 : ℤ) ^ j * (2 ^ (a + j - k) * 2 ^ k) * x
      = ((-1) ^ j * 2 ^ (a + j - k)) * (2 ^ k * x) by ring]
  exact Dvd.dvd.mul_left h _

lemma L_zero (m : ℤ) (w : Equiv.Perm (Fin n) → ℤ) :
    Lw m 0 w ↔ ∀ Z, m ∣ ∑ π, w π * chi Z π := by
  constructor
  · intro h Z
    simpa using h (fun i => i.elim0) (fun i => i.elim0) Z
  · intro h M b Z
    simpa using h Z

lemma L_succ (m : ℤ) (d : ℕ) (w : Equiv.Perm (Fin n) → ℤ) :
    Lw m (d + 1) w ↔ ∀ M0 b0, Lw m d (restrict w M0 b0) := by
  constructor
  · intro h M0 b0 M b Z
    have := h (Fin.cons M0 M) (Fin.cons b0 b) Z
    convert this using 1
    apply Finset.sum_congr rfl
    intro π _
    unfold restrict
    simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    by_cases h1 : (cnt M0 π % 2 = 1 ↔ b0 = true) <;>
      by_cases h2 : ∀ i : Fin d, (cnt (M i) π % 2 = 1 ↔ b i = true) <;> simp [h1, h2]
  · intro h M b Z
    have := h (M 0) (b 0) (fun i => M i.succ) (fun i => b i.succ) Z
    convert this using 1
    apply Finset.sum_congr rfl
    intro π _
    unfold restrict
    simp only [Fin.forall_fin_succ]
    by_cases h1 : (cnt (M 0) π % 2 = 1 ↔ b 0 = true) <;>
      by_cases h2 : ∀ i : Fin d, (cnt (M i.succ) π % 2 = 1 ↔ b i.succ = true) <;> simp [h1, h2]

lemma R_restrict (m : ℤ) (d : ℕ) (w : Equiv.Perm (Fin n) → ℤ) (h : Rw m (d + 1) w)
    (M0 : Finset (Fin n × Fin n)) (b0 : Bool) : Rw m d (restrict w M0 b0) := by
  intro P
  have hT : ∑ Q ∈ M0.powerset.erase ∅, (-2 : ℤ) ^ (Q.card - 1) * D w (P ∪ Q) =
      ∑ π, (if ∀ e ∈ P, π e.1 = e.2 then w π else 0) * (if cnt M0 π % 2 = 1 then 1 else 0) := by
    simp_rw [D_union, ← T_eq, T, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro π _
    apply Finset.sum_congr rfl
    intro Q _
    ring
  have hpt : ∀ π, (if ∀ e ∈ P, π e.1 = e.2 then restrict w M0 b0 π else 0) =
      (if b0 then 0 else (if ∀ e ∈ P, π e.1 = e.2 then w π else 0)) +
      (if b0 then 1 else -1) * ((if ∀ e ∈ P, π e.1 = e.2 then w π else 0) *
        (if cnt M0 π % 2 = 1 then 1 else 0)) := by
    intro π
    unfold restrict
    cases b0 <;> split_ifs <;> first | ring1 | (exfalso; tauto)
  have hD : D (restrict w M0 b0) P = (if b0 then 0 else D w P) +
      (if b0 then 1 else -1) *
        ∑ Q ∈ M0.powerset.erase ∅, (-2 : ℤ) ^ (Q.card - 1) * D w (P ∪ Q) := by
    rw [hT]
    unfold D
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    cases b0 <;> simp
  rw [hD, mul_add]
  apply dvd_add
  · split_ifs
    · simp
    · have h1 := h P
      exact dvd_trans h1 (mul_dvd_mul_right (pow_dvd_pow 2 (by omega)) _)
  · rw [mul_left_comm, Finset.mul_sum]
    apply Dvd.dvd.mul_left
    apply Finset.dvd_sum
    intro Q hQ
    have hne : Q ≠ ∅ := (Finset.mem_erase.1 hQ).1
    have hc : 1 ≤ Q.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hne)
    have hu := Finset.card_union_le P Q
    rw [← mul_assoc, mul_assoc]
    exact dvd_aux (h (P ∪ Q)) (by omega)

theorem fwd (m : ℤ) : ∀ (d : ℕ) (w : Equiv.Perm (Fin n) → ℤ), Rw m d w → Lw m d w := by
  intro d
  induction d with
  | zero =>
    intro w h
    rw [L_zero]
    intro Z
    rw [sum_chi]
    apply Finset.dvd_sum
    intro Q _
    have := dvd_aux (a := 0) (j := Q.card) (h Q) (by simp)
    simpa using this
  | succ d ih =>
    intro w h
    rw [L_succ]
    intro M0 b0
    exact ih _ (R_restrict m d w h M0 b0)

theorem bwd (m : ℤ) : ∀ (d : ℕ) (w : Equiv.Perm (Fin n) → ℤ), Lw m d w → Rw m d w := by
  intro d
  induction d with
  | zero =>
    intro w h
    rw [L_zero] at h
    intro P
    induction P using Finset.strongInduction with
    | H P ih =>
      have hz := h P
      rw [sum_chi, ← Finset.add_sum_erase _ _ (Finset.mem_powerset_self P)] at hz
      have hrest : m ∣ ∑ Q ∈ P.powerset.erase P, (-2 : ℤ) ^ Q.card * D w Q := by
        apply Finset.dvd_sum
        intro Q hQ
        have hQ' := Finset.mem_erase.1 hQ
        have hss : Q ⊂ P := Finset.ssubset_iff_subset_ne.2 ⟨Finset.mem_powerset.1 hQ'.2, hQ'.1⟩
        have := dvd_aux (a := 0) (j := Q.card) (ih Q hss) (by simp)
        simpa using this
      have hm := (dvd_add_left hrest).mp hz
      have e : (2 : ℤ) ^ (P.card - 0) * D w P = (-1) ^ P.card * ((-2) ^ P.card * D w P) := by
        rw [Nat.sub_zero, ← mul_assoc, ← mul_pow]; norm_num
      rw [e]
      exact Dvd.dvd.mul_left hm _
  | succ d ih =>
    intro w h
    rw [L_succ] at h
    intro P
    rcases P.eq_empty_or_nonempty with hP | ⟨a, ha⟩
    · have h0 := ih _ (h ∅ false) ∅
      have hw : restrict w ∅ false = w := by
        funext π
        simp [restrict, cnt]
      rw [hw] at h0
      subst hP
      simpa using h0
    · have h1 := ih _ (h {a} true) (P.erase a)
      have hc : (P.erase a).card - d = P.card - (d + 1) := by
        rw [Finset.card_erase_of_mem ha]; omega
      have hD : D (restrict w {a} true) (P.erase a) = D w P := by
        unfold D restrict
        apply Finset.sum_congr rfl
        intro π _
        have hiff : (∀ e ∈ P, π e.1 = e.2) ↔ (∀ e ∈ P.erase a, π e.1 = e.2) ∧ π a.1 = a.2 :=
          ⟨fun h => ⟨fun e he => h e (Finset.mem_of_mem_erase he), h a ha⟩,
           fun ⟨h1, h2⟩ e he => by
            by_cases hea : e = a
            · subst hea; exact h2
            · exact h1 e (Finset.mem_erase.2 ⟨hea, he⟩)⟩
        have hcnt : (cnt {a} π % 2 = 1 ↔ true = true) ↔ π a.1 = a.2 := by
          unfold cnt
          rw [Finset.filter_singleton]
          split_ifs with hh <;> simp [hh]
        simp only [hcnt]
        split_ifs <;> first | rfl | (exfalso; tauto)
      rw [hc, hD] at h1
      exact h1

noncomputable def wt (H : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) : ℤ :=
  if ∀ i, (i, π i) ∈ H then (Equiv.Perm.sign π : ℤ) else 0

lemma hdec (p : Prop) [Decidable p] (c : Bool) : (decide p = c) ↔ (p ↔ c = true) := by
  cases c <;> simp



theorem main_default (n d : ℕ) (m : ℤ) (H : Finset (Fin n × Fin n)) :
    (∀ (M : Fin d → Finset (Fin n × Fin n)) (b : Fin d → Bool) (Z : Finset (Fin n × Fin n)),
      m ∣ ∑ π ∈ ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun π => ∀ i, (i, π i) ∈ H)).filter
          (fun π => ∀ i, decide ((((M i).filter (fun e => π e.1 = e.2)).card % 2) = 1) = b i),
        (if decide (((Z.filter (fun e => π e.1 = e.2)).card % 2) = 1)
          then -(Equiv.Perm.sign π : ℤ) else (Equiv.Perm.sign π : ℤ))) ↔
    ∀ P : Finset (Fin n × Fin n), P ⊆ H →
      (∀ e ∈ P, ∀ f ∈ P, e.1 = f.1 ∨ e.2 = f.2 → e = f) →
      m ∣ (2 : ℤ) ^ (P.card - d) *
        (∑ π ∈ ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun π => ∀ i, (i, π i) ∈ H)).filter (fun π => ∀ e ∈ P, π e.1 = e.2),
          (Equiv.Perm.sign π : ℤ)) := by
  constructor
  · intro hl
    have hLw : Lw m d (wt H) := by
      intro M b Z
      have h0 := hl M b Z
      rw [Finset.sum_filter, Finset.sum_filter] at h0
      convert h0 using 1
      refine Finset.sum_congr (by ext; simp) ?_
      intro π _
      simp only [hdec, cnt, chi, wt]
      by_cases hA : ∀ i, (i, π i) ∈ H <;>
        by_cases hB : ∀ i, (((M i).filter (fun e => π e.1 = e.2)).card % 2 = 1 ↔ b i = true) <;>
        by_cases hC : (Z.filter (fun e => π e.1 = e.2)).card % 2 = 1 <;>
        simp [hA, hB, hC]
    have hR := bwd m d (wt H) hLw
    intro P _ _
    have h0 := hR P
    convert h0 using 2
    rw [Finset.sum_filter, Finset.sum_filter]
    unfold D
    refine Finset.sum_congr (by ext; simp) ?_
    intro π _
    simp only [wt]
    split_ifs <;> first | rfl | (exfalso; tauto) | congr!
  · intro hr
    have hRw : Rw m d (wt H) := by
      intro P
      by_cases hP : P ⊆ H ∧ (∀ e ∈ P, ∀ f ∈ P, e.1 = f.1 ∨ e.2 = f.2 → e = f)
      · have h0 := hr P hP.1 hP.2
        convert h0 using 2
        rw [Finset.sum_filter, Finset.sum_filter]
        unfold D
        refine Finset.sum_congr (by ext; simp) ?_
        intro π _
        simp only [wt]
        split_ifs <;> first | rfl | (exfalso; tauto) | congr!
      · have hz : D (wt H) P = 0 := by
          unfold D
          apply Finset.sum_eq_zero
          intro π _
          by_cases h1 : ∀ e ∈ P, π e.1 = e.2
          · rw [if_pos h1]
            simp only [wt]
            rw [if_neg]
            intro h2
            apply hP
            refine ⟨fun e he => ?_, fun e he f hf hef => ?_⟩
            · have := h2 e.1; rwa [h1 e he] at this
            · rcases hef with h | h
              · have h3 := h1 e he; have h4 := h1 f hf
                rw [h] at h3; exact Prod.ext h (h3.symm.trans h4)
              · have h3 := h1 e he; have h4 := h1 f hf
                have : π e.1 = π f.1 := by rw [h3, h4, h]
                exact Prod.ext (π.injective this) h
          · rw [if_neg h1]
        rw [hz]; simp
    have hLw := fwd m d (wt H) hRw
    intro M b Z
    have h0 := hLw M b Z
    rw [Finset.sum_filter, Finset.sum_filter]
    convert h0 using 1
    refine Finset.sum_congr (by ext; simp) ?_
    intro π _
    simp only [hdec, cnt, chi, wt]
    by_cases hA : ∀ i, (i, π i) ∈ H <;>
      by_cases hB : ∀ i, (((M i).filter (fun e => π e.1 = e.2)).card % 2 = 1 ↔ b i = true) <;>
      by_cases hC : (Z.filter (fun e => π e.1 = e.2)).card % 2 = 1 <;>
      simp [hA, hB, hC]

end PEqualNP.Outside.L_pcx_604

open PEqualNP.Outside.L_pcx_604 in
theorem PEqualNP.Outside.L_pcx_604 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n d : ℕ) (m : ℤ),
  let E := Fin n × Fin n
  let S := Equiv.Perm (Fin n)
  ∀ H : Finset E,
    let boards := (Finset.univ : Finset S).filter (fun π => ∀ i, (i, π i) ∈ H)
    let read := fun (M : Finset E) (π : S) =>
      decide (((M.filter (fun e => π e.1 = e.2)).card % 2) = 1)
    (∀ (M : Fin d → Finset E) (b : Fin d → Bool) (Z : Finset E),
      m ∣ ∑ π ∈ boards.filter (fun π => ∀ i, read (M i) π = b i),
        (if read Z π then -(Equiv.Perm.sign π : ℤ) else (Equiv.Perm.sign π : ℤ))) ↔
    ∀ P : Finset E, P ⊆ H →
      (∀ e ∈ P, ∀ f ∈ P, e.1 = f.1 ∨ e.2 = f.2 → e = f) →
      m ∣ (2 : ℤ) ^ (P.card - d) *
        (∑ π ∈ boards.filter (fun π => ∀ e ∈ P, π e.1 = e.2), (Equiv.Perm.sign π : ℤ))) := by
  dsimp only
  intro n d m H
  convert PEqualNP.Outside.L_pcx_604.main_default n d m H
