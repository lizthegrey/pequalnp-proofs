import Mathlib
import PEqualNP.Defs

open Polynomial Matrix

namespace PEqualNP.Outside.L_lib_7368_aux

variable {R : Type} [CommRing R]


lemma not_sq_binom [IsDomain R] (h2 : (2 : R) ≠ 0) {a b : R} (ha : a ≠ 0) (hb : b ≠ 0)
    {m k : ℕ} (hmk : m < k) (q : R[X]) (hq : q * q = C a * X ^ m + C b * X ^ k) : False := by
  have hc : ∀ i, (q * q).coeff i = (if i = m then a else 0) + (if i = k then b else 0) := by
    intro i; rw [hq, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  have hq0 : q ≠ 0 := by
    rintro rfl
    have := hc m
    rw [if_pos rfl, if_neg hmk.ne, add_zero, zero_mul, coeff_zero] at this
    exact ha this.symm
  have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq0
  have hk : k = q.natDegree + q.natDegree := by
    have hk1 : k ≤ (q * q).natDegree := le_natDegree_of_ne_zero (by
      rw [hc, if_neg hmk.ne', if_pos rfl, zero_add]; exact hb)
    rw [natDegree_mul hq0 hq0] at hk1
    have h5 : (q * q).coeff (q.natDegree + q.natDegree) ≠ 0 := by
      rw [coeff_mul_degree_add_degree]; exact mul_ne_zero hlc hlc
    rw [hc] at h5
    by_cases h3 : q.natDegree + q.natDegree = k
    · exact h3.symm
    by_cases h4 : q.natDegree + q.natDegree = m
    · omega
    rw [if_neg h4, if_neg h3, add_zero] at h5
    exact absurd rfl h5
  have htc : q.trailingCoeff ≠ 0 := mt trailingCoeff_eq_zero.mp hq0
  have htm : q.natTrailingDegree + q.natTrailingDegree ≤ m := by
    have : (q * q).natTrailingDegree ≤ m := natTrailingDegree_le_of_ne_zero (by
      rw [hc, if_pos rfl, if_neg hmk.ne, add_zero]; exact ha)
    rwa [natTrailingDegree_mul hq0 hq0] at this
  have hmt : m = q.natTrailingDegree + q.natTrailingDegree := by
    have h5 : (q * q).coeff (q.natTrailingDegree + q.natTrailingDegree) ≠ 0 := by
      rw [coeff_mul_natTrailingDegree_add_natTrailingDegree]; exact mul_ne_zero htc htc
    rw [hc] at h5
    by_cases h4 : q.natTrailingDegree + q.natTrailingDegree = m
    · exact h4.symm
    rw [if_neg h4, if_neg (by omega), add_zero] at h5
    exact absurd rfl h5
  have htd : q.natTrailingDegree ≠ q.natDegree := by omega
  have hq' : q.eraseLead.coeff q.natTrailingDegree = q.trailingCoeff := by
    rw [eraseLead_coeff_of_ne _ htd]; rfl
  have hq'0 : q.eraseLead ≠ 0 := fun h => htc (by rw [← hq', h, coeff_zero])
  have hjd : q.eraseLead.natDegree < q.natDegree := by
    rcases q.eraseLead_natDegree_lt_or_eraseLead_eq_zero with h | h
    · exact h
    · exact absurd h hq'0
  have htj : q.natTrailingDegree ≤ q.eraseLead.natDegree :=
    le_natDegree_of_ne_zero (by rw [hq']; exact htc)
  have hlc' : q.eraseLead.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq'0
  have hdecomp : q * q = q.eraseLead * q.eraseLead +
      C (2 * q.leadingCoeff) * (X ^ q.natDegree * q.eraseLead) +
      C (q.leadingCoeff * q.leadingCoeff) * X ^ (q.natDegree + q.natDegree) := by
    conv_lhs => rw [← eraseLead_add_C_mul_X_pow q]
    simp only [map_mul, map_ofNat, pow_add]; ring
  have hcoef := hc (q.natDegree + q.eraseLead.natDegree)
  rw [hdecomp, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow,
    if_neg (by omega), mul_zero, add_zero,
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt natDegree_mul_le (by omega)), zero_add, add_comm q.natDegree, coeff_X_pow_mul, if_neg (by omega), if_neg (by omega), add_zero] at hcoef
  exact mul_ne_zero (mul_ne_zero h2 hlc) hlc' hcoef

lemma sq_quartic [IsDomain R] (h2 : (2 : R) ≠ 0) {u v w : R} (huw : u ≠ 0 ∨ w ≠ 0) (p : R[X])
    (h : p * p = C u + C v * X ^ 2 + C w * X ^ 4) : v ^ 2 = 4 * u * w := by
  have hc : ∀ i, (p * p).coeff i =
      (if i = 0 then u else 0) + (if i = 2 then v else 0) + (if i = 4 then w else 0) := by
    intro i; rw [h, coeff_add, coeff_add, coeff_C, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  have hp0 : p ≠ 0 := by
    rintro rfl
    rcases huw with hu | hw
    · have := hc 0; simp at this; exact hu this.symm
    · have := hc 4; simp at this; exact hw this.symm
  have hdeg : p.natDegree ≤ 2 := by
    have h5 : (p * p).coeff (p.natDegree + p.natDegree) ≠ 0 := by
      rw [coeff_mul_degree_add_degree]
      exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp0) (leadingCoeff_ne_zero.mpr hp0)
    rw [hc] at h5
    by_contra hlt
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at h5
    simp at h5
  have p3 : p.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have p4 : p.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have c0 := hc 0
  have c1 := hc 1
  have c2 := hc 2
  have c3 := hc 3
  have c4 := hc 4
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_zero] at c0 c1 c2 c3 c4
  norm_num [p3, p4] at c0 c1 c2 c3 c4
  have hp1 : p.coeff 1 = 0 := by
    by_contra hp1
    have e1 : (2 * p.coeff 1) * p.coeff 0 = 0 := by linear_combination c1
    have e3 : (2 * p.coeff 1) * p.coeff 2 = 0 := by linear_combination c3
    have h21 : 2 * p.coeff 1 ≠ 0 := mul_ne_zero h2 hp1
    have z0 := (mul_eq_zero.mp e1).resolve_left h21
    have z2 := (mul_eq_zero.mp e3).resolve_left h21
    rcases huw with hu | hw
    · exact hu (by rw [← c0, z0]; ring)
    · exact hw (by rw [← c4, z2]; ring)
  rw [hp1] at c2
  linear_combination (-(2 * p.coeff 0 * p.coeff 2) - v) * c2 + 4 * p.coeff 2 ^ 2 * c0 + 4 * u * c4


lemma det_update {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [CommRing K]
    (T : Matrix ι ι K) (U Y : Matrix ι (Fin 2) K) (V : Matrix (Fin 2) ι K)
    (hT : T.det = 1) (hY : T * Y = U) : (T - U * V).det = (1 - V * Y).det := by
  have : T - U * V = T * (1 - Y * V) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hY]
  rw [this, det_mul, hT, one_mul, det_one_sub_mul_comm]

section
variable (r s : ℕ) (w1 w2 : ℕ → R)

def Pm : Matrix (Fin (r + s + 3)) (Fin (r + s + 3)) R :=
    Matrix.of (fun (i j : Fin (r + s + 3)) =>
      if i.val < r + 1 ∧ j.val = i.val + 1 then w1 i.val
      else if r + 2 ≤ i.val ∧ i.val < r + s + 2 ∧ j.val = i.val + 1 then w2 (i.val - (r + 1))
      else if i.val = r + s + 2 ∧ j.val = 0 then w2 (s + 1)
      else 0)
def Qm : Matrix (Fin (r + s + 3)) (Fin (r + s + 3)) R :=
    Matrix.of (fun (i j : Fin (r + s + 3)) =>
      if (i.val = 0 ∧ j.val = r + 1) ∨ (i.val = r + 1 ∧ j.val = 0) then w1 (r + 1)
      else 0)
def Sm : Matrix (Fin (r + s + 3)) (Fin (r + s + 3)) R :=
    Matrix.of (fun (i j : Fin (r + s + 3)) =>
      if (i.val = 0 ∧ j.val = r + 2) ∨ (i.val = r + 2 ∧ j.val = 0) then w2 0
      else 0)
def Bm : Matrix (Fin (r + s + 3) ⊕ Fin (r + s + 3)) (Fin (r + s + 3) ⊕ Fin (r + s + 3)) R :=
    Matrix.fromBlocks (Pm r s w1 w2) (Qm r s w1) (Sm r s w2) (Matrix.transpose (Pm r s w1 w2))

def idx : Fin (r + s + 3) ⊕ Fin (r + s + 3) → ℕ
  | .inl i => i.val
  | .inr i => i.val

def sig : Fin (r + s + 3) ⊕ Fin (r + s + 3) → Fin (r + s + 3) ⊕ Fin (r + s + 3)
  | .inl i => if i.val = r + 1 then .inr ⟨0, by omega⟩
      else if h : i.val + 1 < r + s + 3 then .inl ⟨i.val + 1, h⟩ else .inl ⟨0, by omega⟩
  | .inr i => if i.val = r + 2 then .inl ⟨0, by omega⟩
      else .inr ⟨i.val - 1, by have := i.isLt; omega⟩

def wt : Fin (r + s + 3) ⊕ Fin (r + s + 3) → R
  | .inl i => if i.val ≤ r + 1 then w1 i.val else w2 (i.val - (r + 1))
  | .inr i => if i.val ≤ r + 1 then w1 (i.val - 1) else w2 (i.val - (r + 2))

def phi : Fin (r + s + 3) ⊕ Fin (r + s + 3) → ℕ
  | .inl i => if i.val = 0 then 2 * (r + s + 3) else i.val
  | .inr i => if i.val = 0 then 2 * (r + s + 3) + 1 else 2 * (r + s + 3) - i.val

lemma row (x y : Fin (r + s + 3) ⊕ Fin (r + s + 3)) (hx : idx r s x ≠ 0) :
    Bm r s w1 w2 x y = if y = sig r s x then wt r s w1 w2 x else 0 := by
  rcases x with i | i <;> rcases y with j | j <;>
    simp only [idx] at hx <;>
    simp only [Bm, Pm, Qm, Sm, sig, wt, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, transpose_apply, of_apply] <;>
    have := i.isLt <;> have := j.isLt <;>
    split_ifs <;>
    (try simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Fin.ext_iff, Fin.val_mk] at *) <;>
    first | omega | rfl | (congr 1 <;> omega)

lemma phi_sig (x : Fin (r + s + 3) ⊕ Fin (r + s + 3)) (hx : idx r s x ≠ 0) :
    phi r s x < phi r s (sig r s x) := by
  rcases x with i | i <;> simp only [idx] at hx <;> have := i.isLt <;>
    simp only [sig] <;> split_ifs <;> simp only [phi, Fin.val_mk] <;> split_ifs <;> omega

lemma phi_inj : Function.Injective (phi r s) := by
  intro x y h
  rcases x with i | i <;> rcases y with j | j <;> have := i.isLt <;> have := j.isLt <;>
    simp only [phi] at h <;> split_ifs at h <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Fin.ext_iff] <;> omega


lemma aux0 (a b : ℕ) (p w q : R) (ha : a = b + 1) (hp : p = w * q) :
    (X : R[X]) ^ a * C p = X * C w * (X ^ b * C q) := by
  subst ha hp; rw [pow_succ, map_mul]; ring

lemma aux1 (a : ℕ) (p w : R) (ha : a = 1) (hp : p = w) :
    (X : R[X]) ^ a * C p = X * C w := by
  subst ha hp; ring

lemma Ico_step (f : ℕ → R) (a b c d : ℕ) (h1 : a < b) (h2 : c = a) (h3 : d = a + 1) :
    ∏ k ∈ Finset.Ico a b, f k = f c * ∏ k ∈ Finset.Ico d b, f k := by
  subst h2 h3; exact Finset.prod_eq_prod_Ico_succ_bot h1 f

lemma range_step (f : ℕ → R) (a c d : ℕ) (h1 : 0 < a) (h2 : c = a - 1) (h3 : d = a - 1) :
    ∏ k ∈ Finset.range a, f k = f c * ∏ k ∈ Finset.range d, f k := by
  subst h2 h3; obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  simp [Finset.prod_range_succ, mul_comm]

lemma Ico_one (f : ℕ → R) (a b c : ℕ) (h : b = a + 1) (hc : c = a) :
    ∏ k ∈ Finset.Ico a b, f k = f c := by
  subst h hc; simp

lemma range_one (f : ℕ → R) (a c : ℕ) (h : a = 1) (hc : c = 0) :
    ∏ k ∈ Finset.range a, f k = f c := by
  subst h hc; simp

noncomputable def Ym : Matrix (Fin (r + s + 3) ⊕ Fin (r + s + 3)) (Fin 2) R[X]
  | .inl i, l => if l.val = 0 then
        (if i.val = 0 then 1 else if r + 2 ≤ i.val then
          X ^ (r + s + 3 - i.val) * C (∏ k ∈ Finset.Ico (i.val - (r + 1)) (s + 2), w2 k) else 0)
      else (if 1 ≤ i.val ∧ i.val ≤ r + 1 then
          X ^ (r + 2 - i.val) * C (∏ k ∈ Finset.Ico i.val (r + 2), w1 k) else 0)
  | .inr i, l => if l.val = 0 then
        (if r + 2 ≤ i.val then X ^ (i.val - (r + 1)) * C (∏ k ∈ Finset.range (i.val - (r + 1)), w2 k)
          else 0)
      else (if i.val ≤ r + 1 then X ^ i.val * C (∏ k ∈ Finset.range i.val, w1 k) else 0)

lemma Yrec_gen (x y : Fin (r + s + 3) ⊕ Fin (r + s + 3)) (w : R) (hs : sig r s x = y)
    (hw : wt r s w1 w2 x = w)
    (h : ∀ l, Ym r s w1 w2 x l = X * C w * Ym r s w1 w2 y l) (l : Fin 2) :
    Ym r s w1 w2 x l = X * C (wt r s w1 w2 x) * Ym r s w1 w2 (sig r s x) l := by
  rw [hs, hw]; exact h l

lemma Yrec (x : Fin (r + s + 3) ⊕ Fin (r + s + 3)) (hx : idx r s x ≠ 0) (l : Fin 2) :
    Ym r s w1 w2 x l = X * C (wt r s w1 w2 x) * Ym r s w1 w2 (sig r s x) l := by
  rcases x with i | i <;> simp only [idx] at hx <;> have hi := i.isLt
  · rcases (show i.val ≤ r ∨ i.val = r + 1 ∨ (r + 2 ≤ i.val ∧ i.val ≤ r + s + 1) ∨
        i.val = r + s + 2 by omega) with h | h | h | h
    · refine Yrec_gen r s w1 w2 _ (.inl ⟨i.val + 1, by omega⟩) (w1 i.val)
        (by simp only [sig]; rw [ite_eq_right (by omega), dite_eq_left (by omega)])
        (by simp only [wt]; rw [ite_eq_left (by omega)]) (fun l => ?_) l
      fin_cases l <;> simp only [Ym, Fin.val_mk, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte] <;>
        split_ifs <;>
        (first | (exfalso; omega) | (exfalso; simp at *; done) | (simp; done) | (simp only [pow_zero, Finset.range_zero, Finset.prod_empty, map_one, mul_one]; refine aux1 _ _ _ (by omega) ?_; first | exact Ico_one _ _ _ _ (by omega) (by omega) | exact range_one _ _ _ (by omega) (by omega)) | (refine aux0 _ _ _ _ _ (by omega) ?_; first | exact Ico_step _ _ _ _ _ (by omega) (by omega) (by omega) | exact range_step _ _ _ _ (by omega) (by omega) (by omega)) | (refine aux1 _ _ _ (by omega) ?_; first | exact Ico_one _ _ _ _ (by omega) (by omega) | exact range_one _ _ _ (by omega) (by omega)))
    · refine Yrec_gen r s w1 w2 _ (.inr ⟨0, by omega⟩) (w1 i.val)
        (by simp only [sig]; rw [ite_eq_left (by omega)])
        (by simp only [wt]; rw [ite_eq_left (by omega)]) (fun l => ?_) l
      fin_cases l <;> simp only [Ym, Fin.val_mk, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte] <;>
        split_ifs <;>
        (first | (exfalso; omega) | (exfalso; simp at *; done) | (simp; done) | (simp only [pow_zero, Finset.range_zero, Finset.prod_empty, map_one, mul_one]; refine aux1 _ _ _ (by omega) ?_; first | exact Ico_one _ _ _ _ (by omega) (by omega) | exact range_one _ _ _ (by omega) (by omega)) | (refine aux0 _ _ _ _ _ (by omega) ?_; first | exact Ico_step _ _ _ _ _ (by omega) (by omega) (by omega) | exact range_step _ _ _ _ (by omega) (by omega) (by omega)) | (refine aux1 _ _ _ (by omega) ?_; first | exact Ico_one _ _ _ _ (by omega) (by omega) | exact range_one _ _ _ (by omega) (by omega)))
    · refine Yrec_gen r s w1 w2 _ (.inl ⟨i.val + 1, by omega⟩) (w2 (i.val - (r + 1)))
        (by simp only [sig]; rw [ite_eq_right (by omega), dite_eq_left (by omega)])
        (by simp only [wt]; rw [ite_eq_right (by omega)]) (fun l => ?_) l
      fin_cases l <;> simp only [Ym, Fin.val_mk, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte] <;>
        split_ifs <;>
        (first | (exfalso; omega) | (exfalso; simp at *; done) | (simp; done) | (simp only [pow_zero, Finset.range_zero, Finset.prod_empty, map_one, mul_one]; refine aux1 _ _ _ (by omega) ?_; first | exact Ico_one _ _ _ _ (by omega) (by omega) | exact range_one _ _ _ (by omega) (by omega)) | (refine aux0 _ _ _ _ _ (by omega) ?_; first | exact Ico_step _ _ _ _ _ (by omega) (by omega) (by omega) | exact range_step _ _ _ _ (by omega) (by omega) (by omega)) | (refine aux1 _ _ _ (by omega) ?_; first | exact Ico_one _ _ _ _ (by omega) (by omega) | exact range_one _ _ _ (by omega) (by omega)))
    · refine Yrec_gen r s w1 w2 _ (.inl ⟨0, by omega⟩) (w2 (i.val - (r + 1)))
        (by simp only [sig]; rw [ite_eq_right (by omega), dite_eq_right (by omega)])
        (by simp only [wt]; rw [ite_eq_right (by omega)]) (fun l => ?_) l
      fin_cases l <;> simp only [Ym, Fin.val_mk, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte] <;>
        split_ifs <;>
        (first | (exfalso; omega) | (exfalso; simp at *; done) | (simp; done) | (simp only [pow_zero, Finset.range_zero, Finset.prod_empty, map_one, mul_one]; refine aux1 _ _ _ (by omega) ?_; first | exact Ico_one _ _ _ _ (by omega) (by omega) | exact range_one _ _ _ (by omega) (by omega)) | (refine aux0 _ _ _ _ _ (by omega) ?_; first | exact Ico_step _ _ _ _ _ (by omega) (by omega) (by omega) | exact range_step _ _ _ _ (by omega) (by omega) (by omega)) | (refine aux1 _ _ _ (by omega) ?_; first | exact Ico_one _ _ _ _ (by omega) (by omega) | exact range_one _ _ _ (by omega) (by omega)))
  · rcases (show i.val ≤ r + 1 ∨ i.val = r + 2 ∨ r + 3 ≤ i.val by omega) with h | h | h
    · refine Yrec_gen r s w1 w2 _ (.inr ⟨i.val - 1, by omega⟩) (w1 (i.val - 1))
        (by simp only [sig]; rw [ite_eq_right (by omega)])
        (by simp only [wt]; rw [ite_eq_left (by omega)]) (fun l => ?_) l
      fin_cases l <;> simp only [Ym, Fin.val_mk, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte] <;>
        split_ifs <;>
        (first | (exfalso; omega) | (exfalso; simp at *; done) | (simp; done) | (simp only [pow_zero, Finset.range_zero, Finset.prod_empty, map_one, mul_one]; refine aux1 _ _ _ (by omega) ?_; first | exact Ico_one _ _ _ _ (by omega) (by omega) | exact range_one _ _ _ (by omega) (by omega)) | (refine aux0 _ _ _ _ _ (by omega) ?_; first | exact Ico_step _ _ _ _ _ (by omega) (by omega) (by omega) | exact range_step _ _ _ _ (by omega) (by omega) (by omega)) | (refine aux1 _ _ _ (by omega) ?_; first | exact Ico_one _ _ _ _ (by omega) (by omega) | exact range_one _ _ _ (by omega) (by omega)))
    · refine Yrec_gen r s w1 w2 _ (.inl ⟨0, by omega⟩) (w2 (i.val - (r + 2)))
        (by simp only [sig]; rw [ite_eq_left (by omega)])
        (by simp only [wt]; rw [ite_eq_right (by omega)]) (fun l => ?_) l
      fin_cases l <;> simp only [Ym, Fin.val_mk, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte] <;>
        split_ifs <;>
        (first | (exfalso; omega) | (exfalso; simp at *; done) | (simp; done) | (simp only [pow_zero, Finset.range_zero, Finset.prod_empty, map_one, mul_one]; refine aux1 _ _ _ (by omega) ?_; first | exact Ico_one _ _ _ _ (by omega) (by omega) | exact range_one _ _ _ (by omega) (by omega)) | (refine aux0 _ _ _ _ _ (by omega) ?_; first | exact Ico_step _ _ _ _ _ (by omega) (by omega) (by omega) | exact range_step _ _ _ _ (by omega) (by omega) (by omega)) | (refine aux1 _ _ _ (by omega) ?_; first | exact Ico_one _ _ _ _ (by omega) (by omega) | exact range_one _ _ _ (by omega) (by omega)))
    · refine Yrec_gen r s w1 w2 _ (.inr ⟨i.val - 1, by omega⟩) (w2 (i.val - (r + 2)))
        (by simp only [sig]; rw [ite_eq_right (by omega)])
        (by simp only [wt]; rw [ite_eq_right (by omega)]) (fun l => ?_) l
      fin_cases l <;> simp only [Ym, Fin.val_mk, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte] <;>
        split_ifs <;>
        (first | (exfalso; omega) | (exfalso; simp at *; done) | (simp; done) | (simp only [pow_zero, Finset.range_zero, Finset.prod_empty, map_one, mul_one]; refine aux1 _ _ _ (by omega) ?_; first | exact Ico_one _ _ _ _ (by omega) (by omega) | exact range_one _ _ _ (by omega) (by omega)) | (refine aux0 _ _ _ _ _ (by omega) ?_; first | exact Ico_step _ _ _ _ _ (by omega) (by omega) (by omega) | exact range_step _ _ _ _ (by omega) (by omega) (by omega)) | (refine aux1 _ _ _ (by omega) ?_; first | exact Ico_one _ _ _ _ (by omega) (by omega) | exact range_one _ _ _ (by omega) (by omega)))

noncomputable def Nx : Matrix (Fin (r + s + 3) ⊕ Fin (r + s + 3)) (Fin (r + s + 3) ⊕ Fin (r + s + 3)) R[X] :=
  fun x y => if idx r s x = 0 then 0 else C (Bm r s w1 w2 x y)

noncomputable def Um : Matrix (Fin (r + s + 3) ⊕ Fin (r + s + 3)) (Fin 2) R[X]
  | .inl i, l => if i.val = 0 ∧ l.val = 0 then 1 else 0
  | .inr i, l => if i.val = 0 ∧ l.val = 1 then 1 else 0

def hubOf (l : Fin 2) : Fin (r + s + 3) ⊕ Fin (r + s + 3) :=
  if l.val = 0 then .inl ⟨0, by omega⟩ else .inr ⟨0, by omega⟩

noncomputable def Vm : Matrix (Fin 2) (Fin (r + s + 3) ⊕ Fin (r + s + 3)) R[X] :=
  fun l y => X * C (Bm r s w1 w2 (hubOf r s l) y)

lemma decomp : ((1 : Matrix _ _ R[X]) - (X : R[X]) • (Bm r s w1 w2).map C) =
    (1 - (X : R[X]) • Nx r s w1 w2) - Um (R := R) r s * Vm r s w1 w2 := by
  refine Matrix.ext fun x y => ?_
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  rcases x with i | i <;> by_cases hi : i.val = 0
  · obtain ⟨v, hv⟩ := i
    simp only at hi
    subst hi
    simp [Nx, Um, Vm, hubOf, idx]
  · simp [Nx, Um, Vm, hubOf, idx, hi]
  · obtain ⟨v, hv⟩ := i
    simp only at hi
    subst hi
    simp [Nx, Um, Vm, hubOf, idx]
  · simp [Nx, Um, Vm, hubOf, idx, hi]

lemma Nx_eq (x y : Fin (r + s + 3) ⊕ Fin (r + s + 3)) :
    Nx r s w1 w2 x y = if idx r s x = 0 then 0 else if y = sig r s x then C (wt r s w1 w2 x) else 0 := by
  unfold Nx
  by_cases h1 : idx r s x = 0
  · simp [h1]
  · rw [if_neg h1, if_neg h1, row r s w1 w2 x y h1]
    split_ifs <;> simp

lemma Nx_diag (x : Fin (r + s + 3) ⊕ Fin (r + s + 3)) : Nx r s w1 w2 x x = 0 := by
  rw [Nx_eq]
  split_ifs with h1 h2
  · rfl
  · have := phi_sig r s x h1
    rw [← h2] at this
    exact absurd this (lt_irrefl _)
  · rfl

lemma detT : (1 - (X : R[X]) • Nx r s w1 w2).det = 1 := by
  have hbt : BlockTriangular (1 - (X : R[X]) • Nx r s w1 w2) (phi r s) := by
    intro x y hlt
    have hne : x ≠ y := fun h => by subst h; exact lt_irrefl _ hlt
    rw [Matrix.sub_apply, one_apply_ne hne, Matrix.smul_apply, Nx_eq]
    split_ifs with h1 h2
    · simp
    · subst h2; exact absurd (lt_trans hlt (phi_sig r s x h1)) (lt_irrefl _)
    · simp
  rw [hbt.det]
  apply Finset.prod_eq_one
  intro a _
  have : (1 - (X : R[X]) • Nx r s w1 w2).toSquareBlock (phi r s) a = 1 := by
    refine Matrix.ext fun ⟨i, hi⟩ ⟨j, hj⟩ => ?_
    simp only [toSquareBlock_def, submatrix_apply]
    by_cases hij : i = j
    · subst hij; simp [Nx_diag]
    · have : (⟨i, hi⟩ : {x // phi r s x = a}) ≠ ⟨j, hj⟩ := fun h => hij (congrArg Subtype.val h)
      exact absurd (phi_inj r s (hi.trans hj.symm)) hij
  rw [this, det_one]

lemma TY : (1 - (X : R[X]) • Nx r s w1 w2) * Ym r s w1 w2 = Um r s := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  refine Matrix.ext fun x l => ?_
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply]
  simp only [Nx_eq, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, smul_eq_mul]
  by_cases hx : idx r s x = 0
  · simp only [hx, if_true, Finset.sum_const_zero, mul_zero, sub_zero]
    rcases x with i | i <;> simp only [idx] at hx <;> fin_cases l <;>
      simp [Ym, Um, hx]
  · simp only [hx, if_false, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Yrec r s w1 w2 x hx l]
    have hU : Um (R := R) r s x l = 0 := by
      rcases x with i | i <;> simp only [idx] at hx <;> simp [Um, hx]
    rw [hU]; ring

lemma row0 (y : Fin (r + s + 3) ⊕ Fin (r + s + 3)) :
    (C (Bm r s w1 w2 (.inl ⟨0, by omega⟩) y) : R[X]) =
      (if y = .inl ⟨1, by omega⟩ then C (w1 0) else 0) +
      (if y = .inr ⟨r + 1, by omega⟩ then C (w1 (r + 1)) else 0) := by
  rcases y with j | j <;> have := j.isLt <;>
    simp only [Bm, Pm, Qm, Sm, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, transpose_apply, of_apply, Fin.val_mk] <;>
    split_ifs <;>
    (try simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Fin.ext_iff, Fin.val_mk, true_and,
      false_and, and_false, or_false, false_or, not_false_eq_true, not_true_eq_false, zero_add,
      Nat.lt_irrefl, nonpos_iff_eq_zero] at *) <;>
    first | (exfalso; omega) | (simp; done) | (simp_all; done) | (simp_all; omega)

lemma row1 (y : Fin (r + s + 3) ⊕ Fin (r + s + 3)) :
    (C (Bm r s w1 w2 (.inr ⟨0, by omega⟩) y) : R[X]) =
      (if y = .inl ⟨r + 2, by omega⟩ then C (w2 0) else 0) +
      (if y = .inr ⟨r + s + 2, by omega⟩ then C (w2 (s + 1)) else 0) := by
  rcases y with j | j <;> have := j.isLt <;>
    simp only [Bm, Pm, Qm, Sm, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, transpose_apply, of_apply, Fin.val_mk] <;>
    split_ifs <;>
    (try simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Fin.ext_iff, Fin.val_mk, true_and,
      false_and, and_false, or_false, false_or, not_false_eq_true, not_true_eq_false, zero_add,
      Nat.lt_irrefl, nonpos_iff_eq_zero] at *) <;>
    first | (exfalso; omega) | (simp; done) | (simp_all; done) | (simp_all; omega)

lemma VY_apply (l m : Fin 2) : (Vm r s w1 w2 * Ym r s w1 w2) l m =
    ∑ y, X * C (Bm r s w1 w2 (hubOf r s l) y) * Ym r s w1 w2 y m := by
  simp [Matrix.mul_apply, Vm]

lemma VY0 (m : Fin 2) : (Vm r s w1 w2 * Ym r s w1 w2) 0 m =
    X * (C (w1 0) * Ym r s w1 w2 (.inl ⟨1, by omega⟩) m +
      C (w1 (r + 1)) * Ym r s w1 w2 (.inr ⟨r + 1, by omega⟩) m) := by
  rw [VY_apply]
  have : hubOf r s 0 = .inl ⟨0, by omega⟩ := by simp [hubOf]
  rw [this]
  simp only [mul_assoc, row0, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.mul_sum, mul_add]

lemma VY1 (m : Fin 2) : (Vm r s w1 w2 * Ym r s w1 w2) 1 m =
    X * (C (w2 0) * Ym r s w1 w2 (.inl ⟨r + 2, by omega⟩) m +
      C (w2 (s + 1)) * Ym r s w1 w2 (.inr ⟨r + s + 2, by omega⟩) m) := by
  rw [VY_apply]
  have : hubOf r s 1 = .inr ⟨0, by omega⟩ := by simp [hubOf]
  rw [this]
  simp only [mul_assoc, row1, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.mul_sum, mul_add]

lemma charpolyRev_B : (Bm r s w1 w2).charpolyRev =
    1 - C (4 * ((∏ k ∈ Finset.range (r + 2), w1 k) * (∏ k ∈ Finset.range (s + 2), w2 k))) *
      X ^ (r + s + 4) := by
  rw [Matrix.charpolyRev, decomp, det_update _ _ (Ym r s w1 w2) _ (detT r s w1 w2) (TY r s w1 w2),
    det_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), VY0, VY1]
  have e1 : Ym r s w1 w2 (.inl ⟨1, by omega⟩) 0 = 0 := by
    simp only [Ym, Fin.val_mk, Fin.val_one, Fin.val_zero, Fin.isValue]; split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp_all; done)
  have e2 : Ym r s w1 w2 (.inr ⟨r + 1, by omega⟩) 0 = 0 := by
    simp only [Ym, Fin.val_mk, Fin.val_one, Fin.val_zero, Fin.isValue]; split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp_all; done)
  have e3 : Ym r s w1 w2 (.inl ⟨r + 2, by omega⟩) 1 = 0 := by
    simp only [Ym, Fin.val_mk, Fin.val_one, Fin.val_zero, Fin.isValue]; split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp_all; done)
  have e4 : Ym r s w1 w2 (.inr ⟨r + s + 2, by omega⟩) 1 = 0 := by
    simp only [Ym, Fin.val_mk, Fin.val_one, Fin.val_zero, Fin.isValue]; split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp_all; done)
  have e5 : Ym r s w1 w2 (.inl ⟨1, by omega⟩) 1 = X ^ (r + 1) * C (∏ k ∈ Finset.Ico 1 (r + 2), w1 k) := by
    simp only [Ym, Fin.val_mk, Fin.val_one, Fin.val_zero, Fin.isValue]; split_ifs <;> first | (exfalso; omega) | (exfalso; simp_all; done) | skip
    rw [show r + 2 - 1 = r + 1 by omega]
  have e6 : Ym r s w1 w2 (.inr ⟨r + 1, by omega⟩) 1 = X ^ (r + 1) * C (∏ k ∈ Finset.range (r + 1), w1 k) := by
    simp only [Ym, Fin.val_mk, Fin.val_one, Fin.val_zero, Fin.isValue]; split_ifs <;> first | (exfalso; omega) | (exfalso; simp_all; done) | rfl
  have e7 : Ym r s w1 w2 (.inl ⟨r + 2, by omega⟩) 0 = X ^ (s + 1) * C (∏ k ∈ Finset.Ico 1 (s + 2), w2 k) := by
    simp only [Ym, Fin.val_mk, Fin.val_one, Fin.val_zero, Fin.isValue]; split_ifs <;> first | (exfalso; omega) | (exfalso; simp_all; done) | skip
    rw [show r + s + 3 - (r + 2) = s + 1 by omega, show r + 2 - (r + 1) = 1 by omega]
  have e8 : Ym r s w1 w2 (.inr ⟨r + s + 2, by omega⟩) 0 = X ^ (s + 1) * C (∏ k ∈ Finset.range (s + 1), w2 k) := by
    simp only [Ym, Fin.val_mk, Fin.val_one, Fin.val_zero, Fin.isValue]; split_ifs <;> first | (exfalso; omega) | (exfalso; simp_all; done) | skip
    rw [show r + s + 2 - (r + 1) = s + 1 by omega]
  have p1 : ∏ k ∈ Finset.range (r + 2), w1 k = w1 0 * ∏ k ∈ Finset.Ico 1 (r + 2), w1 k := by
    rw [Finset.range_eq_Ico, Finset.prod_eq_prod_Ico_succ_bot (by omega)]
  have p2 : ∏ k ∈ Finset.range (s + 2), w2 k = w2 0 * ∏ k ∈ Finset.Ico 1 (s + 2), w2 k := by
    rw [Finset.range_eq_Ico, Finset.prod_eq_prod_Ico_succ_bot (by omega)]
  have p3 : ∏ k ∈ Finset.range (r + 2), w1 k = (∏ k ∈ Finset.range (r + 1), w1 k) * w1 (r + 1) :=
    Finset.prod_range_succ _ _
  have p4 : ∏ k ∈ Finset.range (s + 2), w2 k = (∏ k ∈ Finset.range (s + 1), w2 k) * w2 (s + 1) :=
    Finset.prod_range_succ _ _
  simp only [Fin.isValue, e1, e2, e3, e4, e5, e6, e7, e8]
  have key : C (4 * ((∏ k ∈ Finset.range (r + 2), w1 k) * (∏ k ∈ Finset.range (s + 2), w2 k))) =
      (C (w1 0 * ∏ k ∈ Finset.Ico 1 (r + 2), w1 k) + C ((∏ k ∈ Finset.range (r + 1), w1 k) * w1 (r + 1))) *
      (C (w2 0 * ∏ k ∈ Finset.Ico 1 (s + 2), w2 k) + C ((∏ k ∈ Finset.range (s + 1), w2 k) * w2 (s + 1))) := by
    rw [← p1, ← p3, ← p2, ← p4]; simp only [map_mul, map_ofNat]; ring
  rw [key]; simp only [map_mul]; ring

end

lemma charpoly_reflect {n : Type} [Fintype n] [DecidableEq n] [Nontrivial R] (M : Matrix n n R) :
    M.charpoly = reflect (Fintype.card n) M.charpolyRev := by
  rw [← reverse_charpoly, reverse, charpoly_natDegree_eq_dim, reflect_reflect]

theorem part1 (R : Type) [CommRing R] (a b c d : R) :
  let P : Matrix (Fin 2) (Fin 2) R :=
    Matrix.of (fun (i j : Fin 2) =>
      if i.val = 0 ∧ j.val = 1 then a
      else if i.val = 1 ∧ j.val = 0 then d
      else 0)
  let Q : Matrix (Fin 2) (Fin 2) R :=
    Matrix.of (fun (i j : Fin 2) => if i.val ≠ j.val then b else 0)
  let S : Matrix (Fin 2) (Fin 2) R :=
    Matrix.of (fun (i j : Fin 2) => if i.val ≠ j.val then c else 0)
  let A4 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
    Matrix.fromBlocks P Q S (Matrix.transpose P)
  let revA4 : Polynomial R :=
    Matrix.det
      ((1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (Polynomial R)) -
        ((Polynomial.X : Polynomial R) • Matrix.map A4 (fun x => Polynomial.C x)))
  Matrix.charpoly A4 =
    ((Polynomial.X : Polynomial R) ^ 2 - Polynomial.C (a * d + b * c)) ^ 2 -
      Polynomial.C ((4 : R) * a * b * c * d) ∧
  revA4 =
    ((1 : Polynomial R) -
      Polynomial.C (a * d + b * c) * (Polynomial.X : Polynomial R) ^ 2) ^ 2 -
      Polynomial.C ((4 : R) * a * b * c * d) * (Polynomial.X : Polynomial R) ^ 4 ∧
  ((∀ x y : R, x * y = 0 → x = 0 ∨ y = 0) →
    (2 : R) ≠ 0 → a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
    (¬ ∃ p : Polynomial R, Matrix.charpoly A4 = p * p) ∧
    (¬ ∃ q : Polynomial R, revA4 = q * q)) := by
  intro P Q S A4 revA4
  have hrev : revA4 = 1 - C (2 * (a * d + b * c)) * X ^ 2 +
      C ((a * d + b * c) ^ 2 - 4 * a * b * c * d) * X ^ 4 := by
    show A4.charpolyRev = _
    have h : reindex finSumFinEquiv finSumFinEquiv (1 - (X : R[X]) • A4.map C) =
        !![1, -X * C a, 0, -X * C b; -X * C d, 1, -X * C b, 0; 0, -X * C c, 1, -X * C d;
           -X * C c, 0, -X * C a, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A4, P, Q, S, finSumFinEquiv, Fin.addCases, one_apply]
    rw [Matrix.charpolyRev, ← Matrix.det_reindex_self finSumFinEquiv, h, det_succ_row_zero]
    simp [Fin.sum_univ_succ, det_fin_three, Fin.succAbove]
    simp only [show (C (2:R) : R[X]) = 2 from map_ofNat C 2, show (C (4:R) : R[X]) = 4 from map_ofNat C 4]
    ring
  have hch : A4.charpoly = X ^ 4 - C (2 * (a * d + b * c)) * X ^ 2 +
      C ((a * d + b * c) ^ 2 - 4 * a * b * c * d) := by
    nontriviality R
    rw [charpoly_reflect, show A4.charpolyRev = revA4 from rfl, hrev]
    simp only [Fintype.card_sum, Fintype.card_fin, reflect_add, reflect_sub, reflect_one,
      reflect_C_mul_X_pow]
    rw [revAt_le (by norm_num), revAt_le (by norm_num)]
    norm_num
  refine ⟨?_, ?_, fun hz h2 ha hb hc hd => ?_⟩
  · rw [hch]; simp only [map_sub, map_mul, map_add, map_pow, map_ofNat]; ring
  · rw [hrev]; simp only [map_sub, map_mul, map_add, map_pow, map_ofNat]; ring
  · have : Nontrivial R := ⟨⟨2, 0, h2⟩⟩
    have : NoZeroDivisors R := ⟨fun {x y} h => hz x y h⟩
    have : IsDomain R := NoZeroDivisors.to_isDomain R
    have h16 : (2 : R) ^ 4 * (a * b * c * d) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ h2) (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd)
    constructor
    · rintro ⟨p, hp⟩
      have hv := sq_quartic h2 (Or.inr one_ne_zero) p
        (u := (a * d + b * c) ^ 2 - 4 * a * b * c * d) (v := -(2 * (a * d + b * c))) (w := 1)
        (by rw [← hp, hch]; simp only [map_neg, map_one]; ring)
      exact h16 (by linear_combination hv)
    · rintro ⟨p, hp⟩
      have hv := sq_quartic h2 (Or.inl one_ne_zero) p
        (u := 1) (v := -(2 * (a * d + b * c))) (w := (a * d + b * c) ^ 2 - 4 * a * b * c * d)
        (by rw [← hp, hrev]; simp only [map_neg, map_one]; ring)
      exact h16 (by linear_combination hv)

theorem part2 (R : Type) [CommRing R] (r s : ℕ) (w1 w2 : ℕ → R) :
  let P : Matrix (Fin (r + s + 3)) (Fin (r + s + 3)) R :=
    Matrix.of (fun (i j : Fin (r + s + 3)) =>
      if i.val < r + 1 ∧ j.val = i.val + 1 then w1 i.val
      else if r + 2 ≤ i.val ∧ i.val < r + s + 2 ∧ j.val = i.val + 1 then w2 (i.val - (r + 1))
      else if i.val = r + s + 2 ∧ j.val = 0 then w2 (s + 1)
      else 0)
  let Q : Matrix (Fin (r + s + 3)) (Fin (r + s + 3)) R :=
    Matrix.of (fun (i j : Fin (r + s + 3)) =>
      if (i.val = 0 ∧ j.val = r + 1) ∨ (i.val = r + 1 ∧ j.val = 0) then w1 (r + 1)
      else 0)
  let S : Matrix (Fin (r + s + 3)) (Fin (r + s + 3)) R :=
    Matrix.of (fun (i j : Fin (r + s + 3)) =>
      if (i.val = 0 ∧ j.val = r + 2) ∨ (i.val = r + 2 ∧ j.val = 0) then w2 0
      else 0)
  let B : Matrix (Fin (r + s + 3) ⊕ Fin (r + s + 3)) (Fin (r + s + 3) ⊕ Fin (r + s + 3)) R :=
    Matrix.fromBlocks P Q S (Matrix.transpose P)
  let W : R :=
    (Finset.prod (Finset.range (r + 2)) w1) * (Finset.prod (Finset.range (s + 2)) w2)
  let revB : Polynomial R :=
    Matrix.det
      ((1 : Matrix (Fin (r + s + 3) ⊕ Fin (r + s + 3))
          (Fin (r + s + 3) ⊕ Fin (r + s + 3)) (Polynomial R)) -
        ((Polynomial.X : Polynomial R) • Matrix.map B (fun x => Polynomial.C x)))
  Matrix.charpoly B =
    (Polynomial.X : Polynomial R) ^ (2 * (r + s + 3)) -
      Polynomial.C ((4 : R) * W) * (Polynomial.X : Polynomial R) ^ (r + s + 2) ∧
  revB =
    (1 : Polynomial R) -
      Polynomial.C ((4 : R) * W) * (Polynomial.X : Polynomial R) ^ (r + s + 4) ∧
  ((∀ x y : R, x * y = 0 → x = 0 ∨ y = 0) →
    (2 : R) ≠ 0 → W ≠ 0 →
    (¬ ∃ p : Polynomial R, Matrix.charpoly B = p * p) ∧
    (¬ ∃ q : Polynomial R, revB = q * q)) := by
  intro P Q S B W revB
  have hrev : revB = 1 - C (4 * W) * X ^ (r + s + 4) := charpolyRev_B r s w1 w2
  have hch : B.charpoly = X ^ (2 * (r + s + 3)) - C (4 * W) * X ^ (r + s + 2) := by
    nontriviality R
    rw [charpoly_reflect, show B.charpolyRev = revB from rfl, hrev]
    simp only [Fintype.card_sum, Fintype.card_fin, reflect_sub, reflect_one, reflect_C_mul_X_pow]
    rw [revAt_le (by omega), show r + s + 3 + (r + s + 3) = 2 * (r + s + 3) by ring,
      show 2 * (r + s + 3) - (r + s + 4) = r + s + 2 by omega]
  refine ⟨hch, hrev, fun hz h2 hW => ?_⟩
  have : Nontrivial R := ⟨⟨2, 0, h2⟩⟩
  have : NoZeroDivisors R := ⟨fun {x y} h => hz x y h⟩
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  have h4W : -(4 * W) ≠ 0 := by
    rw [neg_ne_zero, show (4 : R) = 2 * 2 by norm_num]
    exact mul_ne_zero (mul_ne_zero h2 h2) hW
  constructor
  · rintro ⟨p, hp⟩
    exact not_sq_binom h2 h4W one_ne_zero (m := r + s + 2) (k := 2 * (r + s + 3)) (by omega) p
      (by rw [← hp, hch]; simp only [map_neg, map_one]; ring)
  · rintro ⟨p, hp⟩
    exact not_sq_binom h2 one_ne_zero h4W (m := 0) (k := r + s + 4) (by omega) p
      (by rw [← hp, hrev]; simp only [map_neg, map_one]; ring)

end PEqualNP.Outside.L_lib_7368_aux

theorem PEqualNP.Outside.L_lib_7368 : ((∀ (R : Type) [CommRing R] (a b c d : R),
  let P : Matrix (Fin 2) (Fin 2) R :=
    Matrix.of (fun (i j : Fin 2) =>
      if i.val = 0 ∧ j.val = 1 then a
      else if i.val = 1 ∧ j.val = 0 then d
      else 0)
  let Q : Matrix (Fin 2) (Fin 2) R :=
    Matrix.of (fun (i j : Fin 2) => if i.val ≠ j.val then b else 0)
  let S : Matrix (Fin 2) (Fin 2) R :=
    Matrix.of (fun (i j : Fin 2) => if i.val ≠ j.val then c else 0)
  let A4 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
    Matrix.fromBlocks P Q S (Matrix.transpose P)
  let revA4 : Polynomial R :=
    Matrix.det
      ((1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (Polynomial R)) -
        ((Polynomial.X : Polynomial R) • Matrix.map A4 (fun x => Polynomial.C x)))
  Matrix.charpoly A4 =
    ((Polynomial.X : Polynomial R) ^ 2 - Polynomial.C (a * d + b * c)) ^ 2 -
      Polynomial.C ((4 : R) * a * b * c * d) ∧
  revA4 =
    ((1 : Polynomial R) -
      Polynomial.C (a * d + b * c) * (Polynomial.X : Polynomial R) ^ 2) ^ 2 -
      Polynomial.C ((4 : R) * a * b * c * d) * (Polynomial.X : Polynomial R) ^ 4 ∧
  ((∀ x y : R, x * y = 0 → x = 0 ∨ y = 0) →
    (2 : R) ≠ 0 → a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
    (¬ ∃ p : Polynomial R, Matrix.charpoly A4 = p * p) ∧
    (¬ ∃ q : Polynomial R, revA4 = q * q))) ∧
(∀ (R : Type) [CommRing R] (r s : ℕ) (w1 w2 : ℕ → R),
  let P : Matrix (Fin (r + s + 3)) (Fin (r + s + 3)) R :=
    Matrix.of (fun (i j : Fin (r + s + 3)) =>
      if i.val < r + 1 ∧ j.val = i.val + 1 then w1 i.val
      else if r + 2 ≤ i.val ∧ i.val < r + s + 2 ∧ j.val = i.val + 1 then w2 (i.val - (r + 1))
      else if i.val = r + s + 2 ∧ j.val = 0 then w2 (s + 1)
      else 0)
  let Q : Matrix (Fin (r + s + 3)) (Fin (r + s + 3)) R :=
    Matrix.of (fun (i j : Fin (r + s + 3)) =>
      if (i.val = 0 ∧ j.val = r + 1) ∨ (i.val = r + 1 ∧ j.val = 0) then w1 (r + 1)
      else 0)
  let S : Matrix (Fin (r + s + 3)) (Fin (r + s + 3)) R :=
    Matrix.of (fun (i j : Fin (r + s + 3)) =>
      if (i.val = 0 ∧ j.val = r + 2) ∨ (i.val = r + 2 ∧ j.val = 0) then w2 0
      else 0)
  let B : Matrix (Fin (r + s + 3) ⊕ Fin (r + s + 3)) (Fin (r + s + 3) ⊕ Fin (r + s + 3)) R :=
    Matrix.fromBlocks P Q S (Matrix.transpose P)
  let W : R :=
    (Finset.prod (Finset.range (r + 2)) w1) * (Finset.prod (Finset.range (s + 2)) w2)
  let revB : Polynomial R :=
    Matrix.det
      ((1 : Matrix (Fin (r + s + 3) ⊕ Fin (r + s + 3))
          (Fin (r + s + 3) ⊕ Fin (r + s + 3)) (Polynomial R)) -
        ((Polynomial.X : Polynomial R) • Matrix.map B (fun x => Polynomial.C x)))
  Matrix.charpoly B =
    (Polynomial.X : Polynomial R) ^ (2 * (r + s + 3)) -
      Polynomial.C ((4 : R) * W) * (Polynomial.X : Polynomial R) ^ (r + s + 2) ∧
  revB =
    (1 : Polynomial R) -
      Polynomial.C ((4 : R) * W) * (Polynomial.X : Polynomial R) ^ (r + s + 4) ∧
  ((∀ x y : R, x * y = 0 → x = 0 ∨ y = 0) →
    (2 : R) ≠ 0 → W ≠ 0 →
    (¬ ∃ p : Polynomial R, Matrix.charpoly B = p * p) ∧
    (¬ ∃ q : Polynomial R, revB = q * q)))) :=
  ⟨fun R _ a b c d => PEqualNP.Outside.L_lib_7368_aux.part1 R a b c d,
   fun R _ r s w1 w2 => PEqualNP.Outside.L_lib_7368_aux.part2 R r s w1 w2⟩
