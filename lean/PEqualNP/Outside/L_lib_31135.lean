import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31135

def Nl : List (List ℕ) := [[11, 12], [15, 16], [17, 18], [4, 20], [5, 21], [6, 22], [23, 24], [29, 30], [33, 34], [10, 35], [36, 37], [1, 12, 13], [2, 13, 14], [1, 2, 14], [1, 2], [2, 3, 16], [2, 3], [3, 18, 19], [3, 4, 19], [3, 4], [4, 5], [5, 6], [6, 7], [7, 24, 25], [8, 25, 26], [7, 26, 27], [8, 27, 28], [7, 8, 28], [7, 8], [8, 30, 31], [9, 31, 32], [8, 9, 32], [8, 9], [9, 10, 34], [9, 10], [0, 10], [0, 37, 38], [0, 1, 38], [0, 1]]

def Hyp (M : List (List ℕ)) : Prop :=
  ∀ v : ℕ, v < 39 → (∀ w ∈ Nl.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 39 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card

def AK (M : List (List ℕ)) (K : List (ℕ × List ℕ)) : Prop := ∀ x ∈ K, ∃ w ∈ x.2, w ∈ M.getD x.1 []

theorem extra (M : List (List ℕ)) (h : Hyp M) (v : ℕ) (hv : v < 39) (hN : (Nl.getD v []).length ≤ 2) :
    ∃ w, w < 39 ∧ w ≠ v ∧ w ∉ Nl.getD v [] ∧ w ∈ M.getD v [] := by
  obtain ⟨_, h2, h3⟩ := h v hv
  by_contra hne
  push_neg at hne
  have hsub : (M.getD v []).toFinset ⊆ (Nl.getD v []).toFinset := by
    intro w hw
    rw [List.mem_toFinset] at hw ⊢
    obtain ⟨hw1, hw2⟩ := h2 w hw
    by_contra hc
    exact hne w hw1 hw2 hc hw
  have hc := Finset.card_le_card hsub
  have hl : (Nl.getD v []).toFinset.card ≤ 2 := by
    exact (List.toFinset_card_le _).trans hN
  omega

def Y0 (v : ℕ) : List ℕ := (List.range 39).filter (fun w => w != v && !(Nl.getD v []).contains w)

def K0 : List (ℕ × List ℕ) := ((List.range 39).filter (fun v => decide ((Nl.getD v []).length ≤ 2))).map (fun v => (v, Y0 v))

theorem init (M : List (List ℕ)) (h : Hyp M) : AK M K0 := by
  intro x hx
  simp only [K0, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hx
  obtain ⟨v, ⟨hv, hN⟩, rfl⟩ := hx
  obtain ⟨w, hw, hwv, hwN, hwM⟩ := extra M h v hv hN
  refine ⟨w, ?_, hwM⟩
  simp only [Y0, List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq,
    Bool.not_eq_true', List.contains_iff_mem]
  refine ⟨hw, hwv, ?_⟩
  simpa using hwN

theorem split {M : List (List ℕ)} {K : List (ℕ × List ℕ)} {G : Prop} (hK : AK M K) (v : ℕ)
    (Y Y1 Y2 : List ℕ) (hm : K.contains (v, Y) = true)
    (hs : Y.all (fun w => Y1.contains w || Y2.contains w) = true)
    (H1 : AK M ((v, Y1) :: K) → G) (H2 : AK M ((v, Y2) :: K) → G) : G := by
  have hm' : (v, Y) ∈ K := by simpa using hm
  obtain ⟨w, hwY, hwM⟩ := hK _ hm'
  have := List.all_eq_true.1 hs w hwY
  simp only [Bool.or_eq_true, List.contains_iff_mem] at this
  rcases this with h1 | h2
  · refine H1 ?_
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨w, h1, hwM⟩
    · exact hK x hx
  · refine H2 ?_
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨w, h2, hwM⟩
    · exact hK x hx

def cl (K : List (ℕ × List ℕ)) (X : List ℕ) : Bool :=
  X.all (fun v => (decide (v < 39) && (Nl.getD v []).any (fun w => X.contains w)) ||
    K.any (fun f => f.1 == v && f.2.all (fun w => X.contains w)))

theorem cl_ok (M : List (List ℕ)) (h : Hyp M) {K : List (ℕ × List ℕ)} (hK : AK M K) (X : List ℕ)
    (hc : cl K X = true) : ∀ v ∈ X, ∃ w ∈ X, w ∈ M.getD v [] := by
  intro v hv
  have := List.all_eq_true.1 hc v hv
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.contains_iff_mem, List.all_eq_true, beq_iff_eq] at this
  rcases this with ⟨hv24, w, hwN, hwX⟩ | ⟨f, hf, rfl, hsub⟩
  · exact ⟨w, hwX, (h v hv24).1 w hwN⟩
  · obtain ⟨w, hwY, hwM⟩ := hK f hf
    exact ⟨w, hsub w hwY, hwM⟩

def chk (K : List (ℕ × List ℕ)) (A B : List ℕ) : Bool :=
  A.contains 19 && B.contains 30 && A.all (fun v => !B.contains v) && cl K A && cl K B

theorem leaf (M : List (List ℕ)) (h : Hyp M) {K : List (ℕ × List ℕ)} (hK : AK M K) (A B : List ℕ)
    (hc : chk K A B = true) :
    ∃ p q : ℕ → ℕ, p 0 = 19 ∧ q 0 = 30 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  classical
  simp only [chk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hc
  obtain ⟨⟨⟨⟨h4, h7⟩, hd⟩, hA'⟩, hB'⟩ := hc
  have hA := cl_ok M h hK A hA'
  have hB := cl_ok M h hK B hB'
  let f : ℕ → ℕ := fun v => if hv : v ∈ A then Classical.choose (hA v hv) else v
  let g : ℕ → ℕ := fun v => if hv : v ∈ B then Classical.choose (hB v hv) else v
  have hf : ∀ v ∈ A, f v ∈ A ∧ f v ∈ M.getD v [] := fun v hv => by
    simp only [f, dif_pos hv]; exact Classical.choose_spec (hA v hv)
  have hg : ∀ v ∈ B, g v ∈ B ∧ g v ∈ M.getD v [] := fun v hv => by
    simp only [g, dif_pos hv]; exact Classical.choose_spec (hB v hv)
  have hp : ∀ i, f^[i] 19 ∈ A := by
    intro i
    induction i with
    | zero => simpa using h4
    | succ i ih => rw [Function.iterate_succ_apply']; exact (hf _ ih).1
  have hq : ∀ i, g^[i] 30 ∈ B := by
    intro i
    induction i with
    | zero => simpa using h7
    | succ i ih => rw [Function.iterate_succ_apply']; exact (hg _ ih).1
  refine ⟨fun i => f^[i] 19, fun i => g^[i] 30, rfl, rfl, fun i => ⟨?_, ?_⟩, fun i j he => ?_⟩
  · simp only [Function.iterate_succ_apply']; exact (hf _ (hp i)).2
  · simp only [Function.iterate_succ_apply']; exact (hg _ (hq i)).2
  · have h1 := hd _ (hp i)
    simp only at he
    rw [he] at h1
    have h2 := hq j
    simp [h2] at h1

end PEqualNP.Outside.L_lib_31135

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem PEqualNP.Outside.L_lib_31135 : (
  let N : List (List ℕ) := [[11, 12], [15, 16], [17, 18], [4, 20], [5, 21], [6, 22], [23, 24], [29, 30], [33, 34], [10, 35], [36, 37], [1, 12, 13], [2, 13, 14], [1, 2, 14], [1, 2], [2, 3, 16], [2, 3], [3, 18, 19], [3, 4, 19], [3, 4], [4, 5], [5, 6], [6, 7], [7, 24, 25], [8, 25, 26], [7, 26, 27], [8, 27, 28], [7, 8, 28], [7, 8], [8, 30, 31], [9, 31, 32], [8, 9, 32], [8, 9], [9, 10, 34], [9, 10], [0, 10], [0, 37, 38], [0, 1, 38], [0, 1]]
  ∀ M : List (List ℕ), M.length = 39 →
    (∀ v : ℕ, v < 39 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 39 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 19 ∧ q 0 = 30 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hlen h
  have hK := L_lib_31135.init M h
  refine L_lib_31135.split hK 14 [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [0, 3, 5, 7, 9, 11, 13, 15, 19, 20, 22, 24, 26, 28, 29, 31, 33, 35, 36, 38] [4, 6, 8, 10, 12, 16, 17, 18, 21, 23, 25, 27, 30, 32, 34, 37] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 3, 5, 7, 9, 11, 13, 14, 15, 19, 20, 22, 24, 26, 28, 29, 31, 33, 35, 36, 38] [1, 2, 4, 6, 8, 10, 12, 16, 18, 21, 23, 25, 27, 30, 32, 34, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 14 [4, 6, 8, 10, 12, 16, 17, 18, 21, 23, 25, 27, 30, 32, 34, 37] [16, 17, 23, 27, 30, 32] [4, 6, 8, 10, 12, 18, 21, 25, 34, 37] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 2, 4, 6, 8, 10, 15, 18, 19, 21, 24, 25, 26, 33, 34, 36, 37] [0, 3, 5, 7, 9, 11, 13, 14, 16, 17, 20, 22, 23, 27, 28, 29, 30, 31, 32, 35, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 14 [4, 6, 8, 10, 12, 18, 21, 25, 34, 37] [12, 18, 25] [4, 6, 8, 10, 21, 34, 37] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 2, 4, 6, 8, 10, 15, 17, 19, 21, 24, 27, 31, 34, 37, 38] [0, 3, 5, 7, 9, 12, 13, 14, 16, 18, 20, 22, 25, 28, 30, 32, 33, 35, 36] (by decide)
  intro hK
  refine L_lib_31135.split hK 14 [4, 6, 8, 10, 21, 34, 37] [34, 37] [4, 6, 8, 10, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 2, 3, 5, 6, 7, 8, 10, 11, 15, 18, 19, 20, 23, 29, 33, 36, 38] [0, 9, 12, 14, 30, 32, 34, 35, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 4 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [0, 2, 7, 9, 12, 14, 15, 17, 19, 22, 23, 25, 26, 27, 28, 29, 31, 33, 35] [1, 3, 6, 8, 10, 11, 13, 16, 18, 20, 24, 30, 32, 34, 36, 37, 38] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 7, 9, 12, 14, 15, 17, 19, 22, 23, 25, 26, 27, 28, 29, 31, 33, 35] [1, 3, 5, 6, 8, 10, 16, 18, 20, 21, 24, 30, 32, 34, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 4 [1, 3, 6, 8, 10, 11, 13, 16, 18, 20, 24, 30, 32, 34, 36, 37, 38] [11, 13, 18, 24, 36] [1, 3, 6, 8, 10, 16, 20, 30, 32, 34, 37, 38] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 7, 9, 11, 13, 18, 19, 24, 26, 28, 29, 31, 33, 35, 36] [1, 3, 5, 6, 8, 10, 12, 14, 16, 17, 20, 23, 25, 27, 30, 32, 34, 37, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 4 [1, 3, 6, 8, 10, 16, 20, 30, 32, 34, 37, 38] [30, 38] [1, 3, 6, 8, 10, 16, 20, 32, 34, 37] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 3, 5, 7, 8, 10, 11, 13, 14, 15, 16, 19, 20, 22, 24, 25, 26, 27, 28, 29, 31, 33, 34, 36, 37] [0, 2, 4, 9, 12, 18, 30, 35, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 4 [1, 3, 6, 8, 10, 16, 20, 32, 34, 37] [37] [1, 3, 6, 8, 10, 16, 20, 32, 34] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 7, 9, 12, 13, 17, 19, 22, 29, 31, 33, 35, 37] [1, 3, 5, 6, 8, 10, 11, 14, 15, 16, 18, 20, 24, 25, 27, 30, 32, 34, 36, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 4 [1, 3, 6, 8, 10, 16, 20, 32, 34] [34] [1, 3, 6, 8, 10, 16, 20, 32] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 7, 9, 11, 13, 18, 19, 22, 23, 26, 27, 28, 29, 31, 34, 35] [1, 3, 5, 6, 8, 10, 12, 14, 15, 16, 17, 20, 24, 30, 32, 33, 37, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 4 [1, 3, 6, 8, 10, 16, 20, 32] [32] [1, 3, 6, 8, 10, 16, 20] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 9, 11, 13, 17, 19, 32, 35, 36, 38] [1, 3, 5, 6, 7, 8, 10, 12, 14, 16, 20, 21, 22, 24, 25, 26, 28, 29, 30, 31, 34, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 4 [1, 3, 6, 8, 10, 16, 20] [16] [1, 3, 6, 8, 10, 20] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [2, 4, 12, 14, 16, 18, 19] [1, 3, 5, 7, 9, 10, 13, 15, 20, 22, 29, 30, 31, 32, 35, 36, 37, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 20 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [1, 3, 6, 8, 10, 11, 13, 15, 19, 21, 23, 24, 26, 27, 28, 29, 33, 36, 37] [0, 2, 7, 9, 12, 14, 16, 17, 18, 22, 25, 30, 31, 32, 34, 35, 38] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 3, 6, 8, 10, 11, 13, 15, 19, 20, 21, 23, 24, 26, 27, 28, 29, 33, 36, 37] [0, 2, 4, 5, 7, 9, 12, 14, 18, 22, 25, 30, 31, 32, 35] (by decide)
  intro hK
  refine L_lib_31135.split hK 20 [0, 2, 7, 9, 12, 14, 16, 17, 18, 22, 25, 30, 31, 32, 34, 35, 38] [14, 25, 30, 32, 34] [0, 2, 7, 9, 12, 16, 17, 18, 22, 31, 35, 38] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 5, 7, 9, 11, 13, 18, 19, 21, 22, 24, 26, 28, 29, 31, 35, 38] [1, 3, 6, 8, 10, 14, 15, 20, 23, 25, 27, 30, 32, 33, 34, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 20 [0, 2, 7, 9, 12, 16, 17, 18, 22, 31, 35, 38] [12, 17] [0, 2, 7, 9, 16, 18, 22, 31, 35, 38] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 5, 6, 7, 9, 11, 13, 16, 18, 19, 22, 24, 25, 29, 31, 34, 35] [1, 3, 8, 10, 12, 14, 15, 17, 20, 26, 27, 30, 32, 33, 36, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 20 [0, 2, 7, 9, 16, 18, 22, 31, 35, 38] [31, 38] [0, 2, 7, 9, 16, 18, 22, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 3, 6, 8, 10, 11, 15, 19, 20, 23, 25, 26, 28, 29, 31, 33, 36, 38] [0, 2, 4, 5, 7, 9, 12, 14, 16, 18, 21, 22, 27, 30, 32, 34, 35, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 20 [0, 2, 7, 9, 16, 18, 22, 35] [18] [0, 2, 7, 9, 16, 22, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 6, 7, 9, 12, 14, 17, 19, 21, 22, 24, 25, 28, 29, 31, 35] [1, 3, 8, 10, 11, 15, 18, 20, 27, 30, 32, 33, 36, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 20 [0, 2, 7, 9, 16, 22, 35] [16] [0, 2, 7, 9, 22, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [3, 15, 16, 19, 20] [0, 2, 4, 6, 7, 8, 9, 10, 12, 13, 18, 21, 23, 29, 30, 32, 34, 36, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 16 [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [1, 4, 6, 8, 10, 14, 19, 21, 23, 24, 25, 26, 29, 31, 32, 33, 36, 37, 38] [0, 5, 7, 9, 11, 12, 13, 15, 17, 18, 20, 22, 27, 28, 30, 34, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 4, 6, 8, 10, 14, 16, 19, 21, 23, 24, 25, 26, 29, 31, 32, 33, 36, 37, 38] [0, 2, 3, 5, 7, 9, 12, 13, 15, 18, 20, 22, 27, 28, 30, 34, 35] (by decide)
  intro hK
  refine L_lib_31135.split hK 16 [0, 5, 7, 9, 11, 12, 13, 15, 17, 18, 20, 22, 27, 28, 30, 34, 35] [13, 15, 28, 30] [0, 5, 7, 9, 11, 12, 17, 18, 20, 22, 27, 34, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 5, 7, 9, 11, 12, 18, 19, 21, 22, 24, 25, 27, 29, 31, 34, 35, 36] [1, 8, 10, 13, 14, 15, 16, 28, 30, 32, 33, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 16 [0, 5, 7, 9, 11, 12, 17, 18, 20, 22, 27, 34, 35] [12, 17, 27] [0, 5, 7, 9, 11, 18, 20, 22, 34, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 4, 6, 8, 10, 12, 14, 16, 17, 19, 21, 24, 26, 27, 28, 33, 36, 38] [0, 2, 3, 5, 7, 9, 11, 13, 15, 18, 20, 22, 23, 29, 30, 31, 35, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 16 [0, 5, 7, 9, 11, 18, 20, 22, 34, 35] [11] [0, 5, 7, 9, 18, 20, 22, 34, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 3, 5, 7, 9, 12, 17, 19, 20, 22, 25, 27, 28, 29, 31, 34, 35] [1, 4, 6, 8, 10, 11, 15, 16, 21, 24, 26, 30, 32, 33, 36, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 16 [0, 5, 7, 9, 18, 20, 22, 34, 35] [34] [0, 5, 7, 9, 18, 20, 22, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 4, 6, 8, 10, 16, 19, 21, 23, 24, 29, 31, 34, 37] [0, 2, 3, 5, 7, 9, 11, 12, 13, 14, 17, 18, 20, 22, 27, 28, 30, 32, 35, 36] (by decide)
  intro hK
  refine L_lib_31135.split hK 16 [0, 5, 7, 9, 18, 20, 22, 35] [18] [0, 5, 7, 9, 20, 22, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 3, 5, 7, 9, 11, 12, 14, 17, 19, 20, 22, 25, 26, 27, 29, 31, 35, 38] [1, 4, 6, 8, 10, 15, 16, 18, 21, 23, 24, 28, 30, 32, 33, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 4 [1, 3, 6, 8, 10, 20] [3] [1, 6, 8, 10, 20] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [3, 4, 15, 18, 19] [0, 1, 5, 6, 7, 9, 12, 13, 16, 20, 22, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 16 [0, 5, 7, 9, 20, 22, 35] [5] [0, 7, 9, 20, 22, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 3, 7, 9, 11, 13, 14, 15, 17, 19, 20, 22, 23, 25, 29, 31, 34, 35, 37] [1, 4, 5, 6, 8, 10, 16, 24, 27, 28, 30, 32, 33, 36, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 22 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [1, 3, 5, 8, 10, 11, 13, 14, 15, 20, 23, 25, 27, 30, 32, 34, 36, 37, 38] [0, 2, 4, 9, 12, 16, 17, 18, 19, 21, 24, 26, 28, 29, 31, 33, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 6, 7, 9, 12, 18, 19, 21, 24, 26, 28, 29, 31, 33, 35] [1, 3, 5, 8, 10, 11, 13, 14, 15, 20, 22, 23, 25, 27, 30, 32, 34, 36, 37, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 22 [0, 2, 4, 9, 12, 16, 17, 18, 19, 21, 24, 26, 28, 29, 31, 33, 35] [16, 19, 26, 29, 31, 33] [0, 2, 4, 9, 12, 17, 18, 21, 24, 28, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 3, 5, 8, 10, 16, 19, 20, 22, 26, 29, 31, 33, 36, 38] [0, 2, 4, 6, 7, 9, 11, 13, 14, 15, 18, 21, 23, 25, 27, 28, 30, 32, 35] (by decide)
  intro hK
  refine L_lib_31135.split hK 22 [0, 2, 4, 9, 12, 17, 18, 21, 24, 28, 35] [12, 18, 24, 28] [0, 2, 4, 9, 17, 21, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 6, 7, 9, 11, 13, 15, 17, 19, 21, 23, 29, 31, 35, 38] [1, 3, 5, 8, 10, 12, 14, 16, 18, 20, 22, 24, 27, 28, 30, 32, 33, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 22 [0, 2, 4, 9, 17, 21, 35] [17] [0, 2, 4, 9, 21, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 3, 5, 8, 10, 13, 14, 15, 17, 19, 20, 22, 24, 28, 31, 33, 37, 38] [0, 2, 4, 6, 7, 9, 12, 16, 18, 21, 23, 26, 27, 30, 32, 35, 36] (by decide)
  intro hK
  refine L_lib_31135.split hK 20 [0, 2, 7, 9, 22, 35] [7] [0, 2, 9, 22, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 3, 7, 8, 10, 11, 13, 15, 19, 20, 23, 26, 27, 28, 29, 31, 32, 34, 36, 37, 38] [0, 2, 4, 5, 9, 12, 14, 18, 21, 22, 30, 35] (by decide)
  intro hK
  refine L_lib_31135.split hK 5 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [1, 3, 8, 10, 11, 13, 15, 19, 20, 23, 25, 27, 29, 31, 32, 33, 34, 36, 37] [0, 2, 4, 7, 9, 12, 14, 16, 17, 18, 21, 24, 26, 28, 30, 35, 38] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 3, 5, 8, 10, 11, 13, 15, 19, 20, 23, 25, 27, 29, 31, 32, 33, 34, 36, 37] [0, 2, 4, 6, 7, 9, 12, 16, 18, 21, 22, 24, 26, 28, 30, 35, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 5 [0, 2, 4, 7, 9, 12, 14, 16, 17, 18, 21, 24, 26, 28, 30, 35, 38] [14, 18, 26, 30, 38] [0, 2, 4, 7, 9, 12, 16, 17, 21, 24, 28, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 6, 7, 9, 12, 13, 17, 19, 21, 23, 24, 25, 28, 29, 31, 33, 35] [1, 3, 5, 8, 10, 11, 14, 15, 18, 20, 26, 27, 30, 32, 34, 36, 37, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 5 [0, 2, 4, 7, 9, 12, 16, 17, 21, 24, 28, 35] [16, 17] [0, 2, 4, 7, 9, 12, 21, 24, 28, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 3, 5, 8, 10, 16, 17, 19, 20, 32, 34, 36, 38] [0, 2, 4, 6, 7, 9, 11, 13, 15, 18, 21, 23, 24, 26, 27, 28, 29, 30, 31, 33, 35] (by decide)
  intro hK
  refine L_lib_31135.split hK 5 [0, 2, 4, 7, 9, 12, 21, 24, 28, 35] [12, 28] [0, 2, 4, 7, 9, 21, 24, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 3, 5, 8, 10, 12, 14, 15, 19, 20, 26, 28, 33, 37, 38] [0, 2, 4, 6, 7, 9, 11, 13, 18, 21, 24, 25, 30, 31, 34, 35] (by decide)
  intro hK
  refine L_lib_31135.split hK 5 [0, 2, 4, 7, 9, 21, 24, 35] [24] [0, 2, 4, 7, 9, 21, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 6, 7, 9, 12, 13, 17, 19, 21, 23, 25, 27, 28, 29, 31, 33, 35, 36, 38] [1, 3, 5, 8, 10, 15, 20, 24, 26, 30, 32, 34, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 20 [0, 2, 9, 22, 35] [22] [0, 2, 9, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 3, 6, 8, 10, 11, 16, 17, 19, 20, 22, 24, 29, 32, 33, 37, 38] [0, 2, 4, 5, 7, 9, 12, 18, 21, 25, 26, 27, 30, 34, 35] (by decide)
  intro hK
  refine L_lib_31135.split hK 16 [0, 7, 9, 20, 22, 35] [22] [0, 7, 9, 20, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 4, 5, 6, 8, 10, 15, 16, 19, 22, 24, 28, 29, 34, 36, 37, 38] [0, 2, 3, 7, 9, 12, 13, 14, 17, 18, 20, 23, 25, 26, 27, 30, 31, 32, 33, 35] (by decide)
  intro hK
  refine L_lib_31135.split hK 28 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [0, 2, 4, 6, 9, 11, 13, 15, 17, 18, 21, 24, 25, 27, 30, 31, 32, 35] [1, 3, 5, 10, 12, 14, 16, 19, 20, 22, 23, 26, 29, 33, 34, 36, 37, 38] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 3, 5, 7, 8, 10, 12, 14, 16, 19, 20, 22, 23, 26, 29, 33, 34, 37, 38] [0, 2, 4, 6, 9, 11, 13, 15, 17, 18, 21, 24, 25, 27, 28, 30, 31, 32, 35] (by decide)
  intro hK
  refine L_lib_31135.split hK 28 [1, 3, 5, 10, 12, 14, 16, 19, 20, 22, 23, 26, 29, 33, 34, 36, 37, 38] [12, 16, 19, 23, 26, 36, 38] [1, 3, 5, 10, 14, 20, 22, 29, 33, 34, 37] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 6, 11, 12, 13, 16, 18, 19, 21, 23, 24, 26, 28, 35, 36, 38] [1, 3, 5, 7, 8, 10, 15, 17, 20, 22, 29, 30, 31, 32, 33, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 28 [1, 3, 5, 10, 14, 20, 22, 29, 33, 34, 37] [29, 34] [1, 3, 5, 10, 14, 20, 22, 33, 37] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 6, 9, 11, 12, 13, 18, 19, 21, 23, 25, 26, 28, 29, 31, 34, 35] [1, 3, 5, 7, 8, 10, 14, 16, 20, 22, 24, 27, 30, 32, 33, 36, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 28 [1, 3, 5, 10, 14, 20, 22, 33, 37] [33] [1, 3, 5, 10, 14, 20, 22, 37] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 3, 5, 7, 8, 10, 13, 14, 16, 19, 20, 22, 23, 29, 32, 34, 36, 37] [0, 2, 4, 6, 9, 11, 12, 17, 18, 21, 24, 25, 27, 28, 30, 33, 35] (by decide)
  intro hK
  refine L_lib_31135.split hK 28 [1, 3, 5, 10, 14, 20, 22, 37] [37] [1, 3, 5, 10, 14, 20, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 6, 12, 16, 18, 19, 21, 24, 25, 27, 28, 35, 37] [1, 3, 5, 7, 8, 10, 13, 15, 17, 20, 22, 23, 29, 30, 31, 34, 36, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 28 [1, 3, 5, 10, 14, 20, 22] [14] [1, 3, 5, 10, 20, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [2, 4, 6, 14, 17, 19, 21, 23, 25, 26, 28] [1, 3, 5, 7, 8, 10, 11, 15, 18, 20, 22, 24, 30, 31, 32, 33, 34, 35, 37, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 8 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38] [0, 2, 4, 6, 11, 12, 17, 19, 21, 23, 24, 25, 27, 28, 29, 32, 37] [1, 3, 5, 7, 9, 10, 13, 14, 15, 16, 18, 20, 22, 26, 30, 31, 35, 36, 38] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 6, 8, 11, 12, 17, 19, 21, 23, 24, 25, 27, 28, 29, 32, 37] [1, 3, 5, 7, 9, 10, 13, 14, 15, 20, 22, 30, 31, 35, 36, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 8 [1, 3, 5, 7, 9, 10, 13, 14, 15, 16, 18, 20, 22, 26, 30, 31, 35, 36, 38] [13, 15, 18, 30] [1, 3, 5, 7, 9, 10, 14, 16, 20, 22, 26, 31, 35, 36, 38] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 3, 5, 7, 9, 10, 11, 14, 16, 19, 20, 22, 26, 27, 29, 31, 35, 36, 38] [0, 2, 4, 6, 8, 12, 13, 15, 18, 21, 24, 30, 32, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 8 [1, 3, 5, 7, 9, 10, 14, 16, 20, 22, 26, 31, 35, 36, 38] [16, 26, 35, 36] [1, 3, 5, 7, 9, 10, 14, 20, 22, 31, 38] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 6, 8, 11, 12, 16, 17, 19, 21, 24, 25, 26, 28, 35, 36] [1, 3, 5, 7, 9, 10, 13, 14, 15, 18, 20, 22, 27, 30, 31, 32, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 8 [1, 3, 5, 7, 9, 10, 14, 20, 22, 31, 38] [38] [1, 3, 5, 7, 9, 10, 14, 20, 22, 31] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 6, 8, 11, 12, 17, 19, 21, 24, 27, 28, 38] [1, 3, 5, 7, 9, 10, 15, 16, 18, 20, 22, 29, 30, 33, 35, 36, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 8 [1, 3, 5, 7, 9, 10, 14, 20, 22, 31] [31] [1, 3, 5, 7, 9, 10, 14, 20, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [4, 6, 8, 19, 21, 24, 26, 28, 29, 31] [0, 2, 3, 5, 7, 9, 12, 13, 14, 15, 17, 18, 20, 22, 23, 25, 27, 30, 32, 34, 35, 36] (by decide)
  intro hK
  refine L_lib_31135.split hK 8 [1, 3, 5, 7, 9, 10, 14, 20, 22] [14] [1, 3, 5, 7, 9, 10, 20, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 1, 3, 5, 7, 9, 11, 15, 17, 19, 20, 22, 24, 26, 28, 29, 31, 34, 35, 37, 38] [2, 4, 6, 8, 13, 14, 18, 21, 23, 25, 27, 30, 32] (by decide)
  intro hK
  refine L_lib_31135.split hK 38 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37] [2, 4, 6, 8, 10, 12, 14, 16, 17, 19, 21, 23, 24, 28, 31, 33, 37] [3, 5, 7, 9, 11, 13, 15, 18, 20, 22, 25, 26, 27, 29, 30, 32, 34, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [2, 4, 6, 8, 10, 12, 14, 16, 17, 19, 21, 23, 24, 28, 31, 33, 37, 38] [0, 1, 3, 5, 7, 9, 11, 15, 18, 20, 22, 25, 29, 30, 35, 36] (by decide)
  intro hK
  refine L_lib_31135.split hK 38 [3, 5, 7, 9, 11, 13, 15, 18, 20, 22, 25, 26, 27, 29, 30, 32, 34, 35, 36] [13, 18, 25, 27, 30, 32, 36] [3, 5, 7, 9, 11, 15, 20, 22, 26, 29, 34, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 1, 3, 5, 7, 9, 11, 16, 19, 20, 22, 24, 26, 28, 29, 31, 34, 35] [2, 4, 6, 8, 10, 13, 14, 17, 18, 21, 23, 25, 27, 30, 32, 33, 36, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 38 [3, 5, 7, 9, 11, 15, 20, 22, 26, 29, 34, 35] [15, 34] [3, 5, 7, 9, 11, 20, 22, 26, 29, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [2, 4, 6, 8, 10, 15, 17, 19, 21, 23, 25, 27, 34, 36, 38] [0, 1, 3, 5, 7, 9, 12, 14, 16, 18, 20, 22, 24, 26, 28, 29, 30, 31, 33, 35, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 38 [3, 5, 7, 9, 11, 20, 22, 26, 29, 35] [5, 29] [3, 7, 9, 11, 20, 22, 26, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [4, 5, 6, 8, 10, 19, 21, 24, 27, 29, 32, 33, 36, 38] [0, 1, 2, 3, 7, 9, 11, 15, 17, 20, 23, 25, 26, 28, 30, 35, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 38 [3, 7, 9, 11, 20, 22, 26, 35] [26] [3, 7, 9, 11, 20, 22, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 3, 5, 6, 7, 9, 12, 15, 17, 19, 20, 22, 23, 27, 29, 31, 34, 35] [8, 10, 24, 26, 30, 32, 33, 36, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 38 [3, 7, 9, 11, 20, 22, 35] [11] [3, 7, 9, 20, 22, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 1, 3, 5, 7, 9, 12, 14, 15, 19, 20, 22, 26, 27, 29, 31, 35] [2, 4, 6, 8, 10, 11, 13, 17, 18, 21, 23, 24, 30, 32, 33, 34, 36, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 32 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38] [1, 3, 5, 7, 10, 12, 14, 15, 18, 20, 22, 23, 25, 27, 30, 31, 37] [0, 2, 4, 6, 11, 13, 16, 17, 19, 21, 24, 26, 28, 29, 33, 34, 35, 36, 38] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 6, 8, 9, 11, 13, 16, 17, 19, 21, 24, 33, 34, 35, 36, 38] [1, 3, 5, 7, 10, 12, 14, 15, 18, 20, 22, 23, 25, 27, 30, 31, 32, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 32 [0, 2, 4, 6, 11, 13, 16, 17, 19, 21, 24, 26, 28, 29, 33, 34, 35, 36, 38] [19, 24, 26, 28, 29, 38] [0, 2, 4, 6, 11, 13, 16, 17, 21, 33, 34, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 3, 5, 7, 12, 14, 15, 19, 20, 22, 24, 26, 28, 29, 31, 32, 38] [0, 2, 4, 6, 8, 9, 10, 11, 13, 18, 21, 23, 25, 27, 30, 33, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 32 [0, 2, 4, 6, 11, 13, 16, 17, 21, 33, 34, 35, 36] [11, 13, 34] [0, 2, 4, 6, 16, 17, 21, 33, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 6, 8, 9, 12, 14, 17, 19, 21, 24, 25, 27, 28, 33, 35, 36, 38] [1, 3, 5, 7, 10, 11, 13, 15, 18, 20, 22, 29, 30, 31, 32, 34, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 32 [0, 2, 4, 6, 16, 17, 21, 33, 35, 36] [16, 17] [0, 2, 4, 6, 21, 33, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 6, 8, 9, 10, 11, 13, 15, 18, 19, 21, 23, 24, 25, 27, 28, 31, 34, 36, 37] [1, 3, 5, 7, 12, 14, 16, 17, 20, 22, 30, 32, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 32 [0, 2, 4, 6, 21, 33, 35, 36] [33] [0, 2, 4, 6, 21, 35, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 6, 8, 9, 11, 13, 17, 19, 21, 24, 29, 31, 34, 35] [1, 3, 5, 7, 10, 12, 14, 16, 18, 20, 22, 23, 27, 30, 32, 33, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 32 [0, 2, 4, 6, 21, 35, 36] [36] [0, 2, 4, 6, 21, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 3, 5, 7, 13, 14, 16, 19, 20, 22, 27, 29, 31, 32, 36, 37, 38] [0, 2, 4, 6, 8, 9, 12, 18, 21, 23, 25, 26, 30, 34, 35] (by decide)
  intro hK
  refine L_lib_31135.split hK 21 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [0, 2, 4, 7, 9, 12, 13, 16, 17, 19, 22, 27, 28, 29, 31, 35, 37] [1, 3, 8, 10, 11, 14, 15, 18, 20, 23, 24, 25, 26, 30, 32, 33, 34, 36, 38] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 7, 9, 12, 13, 16, 17, 19, 21, 22, 27, 28, 29, 31, 35, 37] [1, 3, 5, 6, 8, 10, 11, 14, 15, 18, 20, 23, 24, 30, 32, 33, 36, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 21 [1, 3, 8, 10, 11, 14, 15, 18, 20, 23, 24, 25, 26, 30, 32, 33, 34, 36, 38] [11, 14, 18, 30, 32] [1, 3, 8, 10, 15, 20, 23, 24, 25, 26, 33, 34, 36, 38] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 3, 5, 7, 8, 10, 15, 19, 20, 22, 26, 27, 28, 29, 31, 33, 34, 37, 38] [0, 2, 4, 9, 11, 12, 13, 14, 16, 18, 21, 30, 32, 35] (by decide)
  intro hK
  refine L_lib_31135.split hK 21 [1, 3, 8, 10, 15, 20, 23, 24, 25, 26, 33, 34, 36, 38] [34, 36, 38] [1, 3, 8, 10, 15, 20, 23, 24, 25, 26, 33] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 9, 12, 16, 17, 19, 21, 32, 34, 35, 36, 38] [1, 3, 5, 7, 8, 10, 13, 15, 18, 20, 22, 24, 25, 26, 27, 29, 30, 31, 33, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 21 [1, 3, 8, 10, 15, 20, 23, 24, 25, 26, 33] [15, 24, 26] [1, 3, 8, 10, 20, 23, 25, 33] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 7, 9, 11, 12, 15, 18, 19, 21, 22, 24, 26, 28, 29, 31, 35] [1, 3, 5, 6, 8, 10, 16, 20, 23, 25, 27, 30, 32, 34, 36, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 21 [1, 3, 8, 10, 20, 23, 25, 33] [33] [1, 3, 8, 10, 20, 23, 25] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 3, 5, 6, 8, 10, 15, 19, 20, 23, 25, 27, 31, 32, 34, 36, 38] [0, 2, 4, 7, 9, 12, 16, 18, 21, 22, 26, 28, 29, 30, 33, 35] (by decide)
  intro hK
  refine L_lib_31135.split hK 21 [1, 3, 8, 10, 20, 23, 25] [25] [1, 3, 8, 10, 20, 23] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 7, 9, 11, 12, 15, 18, 19, 21, 22, 25, 27, 29, 31, 35] [1, 3, 5, 6, 8, 10, 16, 20, 24, 26, 30, 32, 34, 36, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 19 [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [0, 2, 5, 7, 9, 12, 14, 17, 20, 22, 24, 26, 28, 29, 31, 35, 36] [1, 6, 8, 10, 11, 13, 15, 16, 18, 21, 23, 25, 27, 30, 32, 33, 34, 37, 38] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 5, 7, 9, 12, 14, 17, 19, 20, 22, 24, 26, 28, 29, 31, 35, 36] [1, 3, 4, 6, 8, 10, 11, 13, 15, 18, 21, 23, 25, 27, 30, 32, 33, 34, 37, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 19 [1, 6, 8, 10, 11, 13, 15, 16, 18, 21, 23, 25, 27, 30, 32, 33, 34, 37, 38] [11, 13, 16, 33, 38] [1, 6, 8, 10, 15, 18, 21, 23, 25, 27, 30, 32, 34, 37] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 9, 11, 13, 16, 17, 19, 29, 31, 33, 35, 38] [1, 3, 5, 7, 8, 10, 15, 20, 22, 25, 26, 27, 28, 30, 32, 34, 36, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 19 [1, 6, 8, 10, 15, 18, 21, 23, 25, 27, 30, 32, 34, 37] [15, 27, 37] [1, 6, 8, 10, 18, 21, 23, 25, 30, 32, 34] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 7, 9, 12, 13, 14, 15, 17, 19, 26, 27, 28, 29, 31, 35, 37] [1, 3, 4, 6, 8, 10, 11, 16, 18, 20, 21, 24, 30, 32, 34, 36, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 19 [1, 6, 8, 10, 18, 21, 23, 25, 30, 32, 34] [18, 32, 34] [1, 6, 8, 10, 21, 23, 25, 30] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 9, 12, 16, 18, 19, 32, 34, 35] [1, 3, 4, 5, 7, 8, 10, 11, 13, 14, 15, 17, 21, 22, 23, 26, 29, 30, 31, 33, 37, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 19 [1, 6, 8, 10, 21, 23, 25, 30] [25] [1, 6, 8, 10, 21, 23, 30] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 5, 7, 9, 12, 13, 14, 17, 19, 22, 25, 27, 29, 31, 34, 35] [1, 3, 4, 6, 8, 10, 11, 15, 16, 18, 20, 21, 23, 24, 28, 30, 32, 33, 36, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 3 [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [1, 6, 8, 10, 11, 16, 18, 21, 23, 25, 26, 27, 30, 32, 33, 36, 38] [0, 2, 5, 7, 9, 12, 13, 14, 15, 17, 19, 22, 24, 28, 29, 31, 34, 35, 37] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 5, 7, 9, 12, 13, 15, 17, 19, 22, 28, 29, 31, 34, 35, 37] [1, 3, 6, 8, 10, 11, 16, 18, 21, 23, 25, 26, 27, 30, 32, 33, 36, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 3 [0, 2, 5, 7, 9, 12, 13, 14, 15, 17, 19, 22, 24, 28, 29, 31, 34, 35, 37] [13, 14, 15, 17, 19, 28, 31, 37] [0, 2, 5, 7, 9, 12, 22, 24, 29, 34, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 3, 8, 10, 13, 14, 15, 17, 19, 28, 31, 33, 37, 38] [0, 2, 4, 6, 7, 9, 12, 16, 18, 21, 24, 25, 26, 27, 30, 32, 35, 36] (by decide)
  intro hK
  refine L_lib_31135.split hK 3 [0, 2, 5, 7, 9, 12, 22, 24, 29, 34, 35] [7, 24, 29, 34] [0, 2, 5, 9, 12, 22, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 3, 6, 7, 8, 10, 11, 16, 19, 23, 24, 27, 29, 31, 33, 34, 36, 38] [0, 2, 4, 5, 9, 12, 14, 17, 18, 20, 21, 22, 30, 35, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 3 [0, 2, 5, 9, 12, 22, 35] [12] [0, 2, 5, 9, 22, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 6, 7, 9, 11, 13, 17, 19, 21, 22, 23, 24, 25, 29, 31, 34, 35, 38] [1, 3, 8, 10, 12, 14, 15, 16, 26, 27, 28, 30, 32, 33, 36, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 2 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [0, 5, 7, 9, 12, 14, 20, 22, 27, 28, 29, 30, 32, 34, 35, 38] [1, 3, 4, 6, 8, 10, 11, 13, 15, 16, 19, 21, 23, 24, 25, 26, 31, 33, 36, 37] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 3, 4, 6, 8, 10, 11, 15, 16, 17, 19, 21, 23, 24, 31, 33, 37] [0, 2, 5, 7, 9, 12, 14, 20, 22, 27, 28, 29, 30, 32, 34, 35, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 2 [1, 3, 4, 6, 8, 10, 11, 13, 15, 16, 19, 21, 23, 24, 25, 26, 31, 33, 36, 37] [13, 16, 23, 26, 36] [1, 3, 4, 6, 8, 10, 11, 15, 19, 21, 24, 25, 31, 33, 37] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 3, 4, 6, 8, 10, 11, 14, 15, 19, 21, 22, 24, 33, 37] [0, 2, 7, 9, 12, 13, 16, 23, 26, 27, 28, 30, 32, 34, 35, 36] (by decide)
  intro hK
  refine L_lib_31135.split hK 2 [1, 3, 4, 6, 8, 10, 11, 15, 19, 21, 24, 25, 31, 33, 37] [11, 15, 33] [1, 3, 4, 6, 8, 10, 19, 21, 24, 25, 31, 37] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 3, 4, 6, 7, 8, 10, 13, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 31, 34, 36, 38] [0, 2, 9, 11, 12, 14, 15, 30, 33, 35] (by decide)
  intro hK
  refine L_lib_31135.split hK 2 [1, 3, 4, 6, 8, 10, 19, 21, 24, 25, 31, 37] [21, 25, 31] [1, 3, 4, 6, 8, 10, 19, 24, 37] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 3, 4, 6, 8, 10, 11, 15, 16, 19, 20, 24, 27, 33, 37] [0, 2, 5, 7, 9, 12, 14, 21, 22, 23, 25, 28, 29, 30, 31, 35] (by decide)
  intro hK
  refine L_lib_31135.split hK 34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38] [0, 2, 4, 6, 8, 11, 12, 17, 18, 21, 23, 25, 27, 30, 32, 35] [1, 3, 5, 7, 13, 14, 15, 16, 19, 20, 22, 24, 26, 28, 29, 31, 33, 36, 37, 38] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 3, 5, 7, 9, 10, 13, 15, 16, 19, 20, 22, 24, 26, 28, 29, 31, 36, 38] [0, 2, 4, 6, 8, 11, 12, 17, 18, 21, 23, 25, 27, 30, 32, 34, 35] (by decide)
  intro hK
  refine L_lib_31135.split hK 34 [1, 3, 5, 7, 13, 14, 15, 16, 19, 20, 22, 24, 26, 28, 29, 31, 33, 36, 37, 38] [13, 14, 15, 24, 36, 38] [1, 3, 5, 7, 16, 19, 20, 22, 26, 28, 29, 31, 33, 37] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 3, 5, 7, 9, 10, 16, 19, 20, 22, 23, 25, 29, 31, 33, 37] [0, 2, 4, 6, 8, 12, 13, 14, 15, 18, 21, 24, 30, 32, 34, 36, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 34 [1, 3, 5, 7, 16, 19, 20, 22, 26, 28, 29, 31, 33, 37] [19, 26, 28, 29] [1, 3, 5, 7, 16, 20, 22, 31, 33, 37] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [2, 4, 6, 8, 12, 17, 19, 21, 24, 26, 28, 29, 34] [0, 1, 3, 5, 7, 9, 11, 13, 14, 15, 18, 20, 22, 23, 25, 30, 32, 33, 35, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 34 [1, 3, 5, 7, 16, 20, 22, 31, 33, 37] [1, 33] [3, 5, 7, 16, 20, 22, 31, 37] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [3, 5, 7, 9, 10, 16, 19, 20, 22, 28, 29, 31, 35, 37, 38] [1, 2, 4, 6, 8, 12, 15, 18, 21, 23, 25, 27, 30, 32, 33, 34] (by decide)
  intro hK
  refine L_lib_31135.split hK 34 [3, 5, 7, 16, 20, 22, 31, 37] [31] [3, 5, 7, 16, 20, 22, 37] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [4, 6, 8, 19, 21, 23, 24, 31, 32, 33, 34] [0, 2, 3, 5, 7, 9, 10, 11, 13, 17, 20, 22, 28, 29, 30, 35, 36] (by decide)
  intro hK
  refine L_lib_31135.split hK 34 [3, 5, 7, 16, 20, 22, 37] [16] [3, 5, 7, 20, 22, 37] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [2, 4, 6, 8, 16, 18, 19, 21, 24, 33, 34] [0, 1, 3, 5, 7, 9, 11, 12, 14, 15, 20, 22, 23, 25, 26, 28, 29, 30, 35, 36, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 14 [4, 6, 8, 10, 21] [10] [4, 6, 8, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 3, 5, 7, 8, 15, 19, 20, 22, 24, 25, 26, 28, 29, 31, 32, 33, 34, 37, 38] [0, 9, 10, 12, 13, 14, 30, 36] (by decide)
  intro hK
  refine L_lib_31135.split hK 34 [3, 5, 7, 20, 22, 37] [20] [3, 5, 7, 22, 37] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [4, 6, 8, 19, 20, 21, 23, 25, 27, 34] [0, 2, 3, 5, 7, 9, 11, 13, 16, 17, 22, 24, 26, 28, 29, 30, 33, 35, 36] (by decide)
  intro hK
  refine L_lib_31135.split hK 34 [3, 5, 7, 22, 37] [37] [3, 5, 7, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 3, 5, 7, 9, 10, 12, 14, 15, 16, 19, 20, 22, 23, 25, 28, 29, 31, 33, 36, 38] [0, 2, 4, 6, 8, 11, 13, 17, 18, 21, 24, 26, 30, 32, 34, 35, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 32 [0, 2, 4, 6, 21, 35] [2] [0, 4, 6, 21, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 2, 3, 5, 7, 10, 11, 13, 16, 17, 19, 20, 22, 28, 29, 31, 32, 37] [0, 4, 6, 8, 9, 12, 14, 18, 21, 23, 25, 26, 30, 33, 34, 35, 36] (by decide)
  intro hK
  refine L_lib_31135.split hK 28 [1, 3, 5, 10, 20, 22] [10] [1, 3, 5, 20, 22] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 6, 9, 10, 11, 12, 16, 17, 19, 21, 23, 25, 26, 28, 29, 31, 36, 38] [1, 3, 5, 7, 8, 13, 14, 15, 20, 22, 27, 30, 32, 34, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 1 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [4, 6, 8, 10, 11, 21, 24, 25, 27, 28, 30, 32, 33, 34, 36, 38] [0, 2, 3, 5, 7, 9, 12, 13, 14, 17, 18, 19, 20, 22, 23, 26, 29, 31, 35, 37] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 3, 5, 7, 9, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 29, 31, 35] [1, 4, 6, 8, 10, 11, 21, 24, 25, 27, 28, 30, 32, 33, 34, 36, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 1 [0, 2, 3, 5, 7, 9, 12, 13, 14, 17, 18, 19, 20, 22, 23, 26, 29, 31, 35, 37] [5, 14, 18, 19, 22, 23, 26, 31, 37] [0, 2, 3, 7, 9, 12, 13, 17, 20, 29, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 4, 5, 6, 8, 10, 14, 18, 19, 22, 23, 25, 26, 28, 31, 34, 37] [0, 2, 3, 7, 9, 11, 12, 13, 17, 20, 27, 29, 30, 33, 35, 36] (by decide)
  intro hK
  refine L_lib_31135.split hK 1 [0, 2, 3, 7, 9, 12, 13, 17, 20, 29, 35] [13, 29] [0, 2, 3, 7, 9, 12, 17, 20, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 4, 6, 8, 10, 13, 14, 18, 19, 21, 23, 24, 29, 33, 34, 36, 38] [0, 2, 3, 5, 7, 9, 12, 15, 17, 20, 22, 25, 27, 28, 30, 32, 35, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 1 [0, 2, 3, 7, 9, 12, 17, 20, 35] [12] [0, 2, 3, 7, 9, 17, 20, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 4, 6, 8, 10, 12, 14, 19, 21, 24, 25, 26, 29, 31, 34, 36, 37] [0, 2, 3, 5, 7, 9, 11, 13, 17, 20, 22, 27, 28, 30, 33, 35, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 1 [0, 2, 3, 7, 9, 17, 20, 35] [20] [0, 2, 3, 7, 9, 17, 35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 4, 6, 8, 10, 19, 20, 21, 24, 25, 27, 29, 33, 36, 37] [0, 2, 3, 5, 7, 9, 12, 16, 18, 22, 23, 28, 30, 31, 34, 35] (by decide)
  intro hK
  refine L_lib_31135.split hK 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [3, 5, 7, 9, 19, 20, 22, 23, 25, 27, 28, 29, 31, 34, 35, 37] [1, 2, 4, 6, 8, 10, 13, 14, 15, 16, 17, 18, 21, 24, 26, 30, 32, 33, 36, 38] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 3, 5, 7, 9, 19, 20, 22, 23, 25, 27, 28, 29, 31, 34, 35, 37] [1, 2, 4, 6, 8, 10, 13, 14, 15, 16, 18, 21, 24, 26, 30, 32, 33, 36, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 0 [1, 2, 4, 6, 8, 10, 13, 14, 15, 16, 17, 18, 21, 24, 26, 30, 32, 33, 36, 38] [15, 18, 24, 26, 30, 33, 36, 38] [1, 2, 4, 6, 8, 10, 13, 14, 16, 17, 21, 32] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 2, 4, 6, 8, 10, 11, 12, 13, 16, 17, 19, 21, 23, 25, 27, 29, 34, 37] [0, 3, 5, 7, 9, 15, 18, 20, 22, 24, 26, 28, 30, 33, 35, 36, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 0 [1, 2, 4, 6, 8, 10, 13, 14, 16, 17, 21, 32] [16] [1, 2, 4, 6, 8, 10, 13, 14, 17, 21, 32] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 3, 5, 7, 9, 16, 19, 20, 22, 24, 26, 28, 29, 31, 33, 35, 38] [1, 2, 4, 6, 8, 10, 12, 13, 15, 18, 21, 23, 25, 27, 30, 32, 34, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 0 [1, 2, 4, 6, 8, 10, 13, 14, 17, 21, 32] [17] [1, 2, 4, 6, 8, 10, 13, 14, 21, 32] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 2, 4, 6, 8, 10, 11, 13, 16, 18, 19, 21, 23, 24, 26, 27, 32, 34, 36, 37] [0, 3, 5, 7, 9, 15, 17, 20, 22, 25, 30, 35, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38] [2, 4, 6, 8, 12, 14, 18, 21, 23, 24, 25, 26, 27, 30, 32, 34] [0, 1, 3, 5, 7, 9, 11, 13, 15, 16, 17, 19, 20, 22, 28, 29, 31, 33, 35, 38] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 1, 3, 5, 7, 9, 11, 15, 19, 20, 22, 29, 31, 35, 37] [2, 4, 6, 8, 10, 12, 14, 18, 21, 23, 24, 25, 26, 27, 30, 32, 34] (by decide)
  intro hK
  refine L_lib_31135.split hK 10 [0, 1, 3, 5, 7, 9, 11, 13, 15, 16, 17, 19, 20, 22, 28, 29, 31, 33, 35, 38] [17, 28, 33] [0, 1, 3, 5, 7, 9, 11, 13, 15, 16, 19, 20, 22, 29, 31, 35, 38] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 1, 3, 5, 7, 9, 11, 13, 14, 15, 19, 20, 22, 29, 31, 35, 37] [4, 6, 8, 10, 17, 18, 21, 23, 25, 26, 27, 28, 30, 32, 33] (by decide)
  intro hK
  refine L_lib_31135.split hK 10 [0, 1, 3, 5, 7, 9, 11, 13, 15, 16, 19, 20, 22, 29, 31, 35, 38] [19, 29] [0, 1, 3, 5, 7, 9, 11, 13, 15, 16, 20, 22, 31, 35, 38] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [4, 6, 8, 10, 19, 21, 23, 25, 27, 29, 33, 34] [0, 2, 3, 5, 7, 9, 12, 14, 18, 20, 22, 24, 26, 28, 30, 32, 35, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 10 [0, 1, 3, 5, 7, 9, 11, 13, 15, 16, 20, 22, 31, 35, 38] [15] [0, 1, 3, 5, 7, 9, 11, 13, 16, 20, 22, 31, 35, 38] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 1, 3, 5, 7, 9, 11, 12, 13, 14, 16, 17, 19, 20, 22, 23, 29, 31, 35, 38] [2, 4, 6, 8, 10, 15, 18, 21, 24, 26, 27, 28, 30, 32, 33, 34] (by decide)
  intro hK
  refine L_lib_31135.split hK 9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38] [1, 3, 5, 7, 11, 13, 16, 19, 20, 22, 24, 26, 28, 29, 31, 37] [0, 2, 4, 6, 8, 12, 14, 15, 17, 18, 21, 23, 25, 27, 30, 32, 33, 34, 36, 38] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 3, 5, 7, 9, 11, 13, 16, 19, 20, 22, 24, 26, 28, 29, 31, 37] [0, 2, 4, 6, 8, 10, 12, 15, 17, 18, 21, 23, 25, 27, 30, 32, 33, 34, 36] (by decide)
  intro hK
  refine L_lib_31135.split hK 9 [0, 2, 4, 6, 8, 12, 14, 15, 17, 18, 21, 23, 25, 27, 30, 32, 33, 34, 36, 38] [14, 15, 17, 23, 27, 30, 38] [0, 2, 4, 6, 8, 12, 18, 21, 25, 32, 33, 34, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 13, 18, 19, 21, 24, 25, 26, 31, 32, 33, 36, 37] [1, 3, 5, 7, 9, 11, 14, 15, 16, 17, 20, 22, 23, 27, 30, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 9 [0, 2, 4, 6, 8, 12, 18, 21, 25, 32, 33, 34, 36] [32, 34] [0, 2, 4, 6, 8, 12, 18, 21, 25, 33, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 1, 2, 3, 5, 6, 8, 10, 11, 15, 17, 19, 20, 22, 24, 29, 31, 33, 37, 38] [7, 9, 23, 27, 28, 30, 32, 34] (by decide)
  intro hK
  refine L_lib_31135.split hK 9 [0, 2, 4, 6, 8, 12, 18, 21, 25, 33, 36] [12, 36] [0, 2, 4, 6, 8, 18, 21, 25, 33] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 3, 5, 7, 9, 12, 14, 16, 19, 20, 22, 29, 31, 36, 38] [0, 2, 4, 6, 8, 10, 11, 13, 15, 17, 18, 21, 23, 25, 27, 30, 32, 33, 34, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 9 [0, 2, 4, 6, 8, 18, 21, 25, 33] [25, 33] [0, 2, 4, 6, 8, 18, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [3, 5, 7, 9, 19, 20, 22, 23, 25, 26, 27, 29, 31, 33] [0, 1, 2, 4, 6, 8, 10, 12, 15, 16, 17, 18, 21, 24, 28, 30, 32, 34, 36, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 32 [0, 4, 6, 21, 35] [35] [0, 4, 6, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 6, 8, 9, 12, 14, 16, 18, 19, 21, 23, 24, 29, 31, 33, 34, 36, 38] [1, 3, 5, 7, 10, 11, 15, 17, 20, 22, 25, 26, 27, 30, 32, 35, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 5 [0, 2, 4, 7, 9, 21, 35] [35] [0, 2, 4, 7, 9, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 3, 5, 8, 10, 16, 19, 20, 24, 29, 33, 34, 35, 37, 38] [0, 2, 4, 6, 7, 11, 12, 15, 18, 21, 22, 23, 25, 26, 27, 28, 30, 31, 32, 36] (by decide)
  intro hK
  refine L_lib_31135.split hK 9 [0, 2, 4, 6, 8, 18, 21] [18] [0, 2, 4, 6, 8, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 6, 8, 10, 11, 13, 14, 15, 17, 19, 21, 23, 25, 27, 29, 32, 33, 34, 37] [1, 3, 5, 7, 9, 16, 18, 20, 22, 24, 26, 28, 30, 31] (by decide)
  intro hK
  refine L_lib_31135.split hK 6 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [0, 2, 4, 9, 12, 13, 14, 16, 18, 19, 21, 29, 31, 33, 35, 38] [1, 3, 5, 7, 8, 10, 11, 15, 17, 20, 22, 25, 26, 27, 28, 30, 32, 34, 36, 37] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 6, 9, 12, 13, 14, 16, 18, 19, 21, 29, 31, 33, 35, 38] [1, 3, 5, 7, 8, 10, 15, 20, 22, 25, 28, 30, 32, 34, 36, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 6 [1, 3, 5, 7, 8, 10, 11, 15, 17, 20, 22, 25, 26, 27, 28, 30, 32, 34, 36, 37] [11, 17, 30, 32, 34, 36] [1, 3, 5, 7, 8, 10, 15, 20, 22, 25, 26, 27, 28, 37] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 3, 5, 7, 8, 10, 15, 16, 19, 20, 22, 25, 26, 28, 29, 31, 33, 37] [0, 2, 4, 6, 9, 11, 12, 14, 17, 18, 21, 30, 32, 34, 35, 36] (by decide)
  intro hK
  refine L_lib_31135.split hK 6 [1, 3, 5, 7, 8, 10, 15, 20, 22, 25, 26, 27, 28, 37] [1, 15, 37] [3, 5, 7, 8, 10, 20, 22, 25, 26, 27, 28] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 1, 2, 4, 6, 11, 14, 15, 18, 19, 21, 36, 37, 38] [3, 5, 7, 8, 16, 17, 20, 22, 23, 29, 30, 31, 32, 33, 34] (by decide)
  intro hK
  refine L_lib_31135.split hK 6 [3, 5, 7, 8, 10, 20, 22, 25, 26, 27, 28] [5] [3, 7, 8, 10, 20, 22, 25, 26, 27, 28] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [4, 5, 6, 19] [0, 1, 2, 3, 7, 9, 12, 14, 15, 18, 20, 22, 24, 25, 26, 28, 30, 31, 35, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 35 [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38] [1, 3, 5, 7, 9, 12, 14, 15, 17, 20, 22, 23, 30, 31, 37] [2, 4, 6, 8, 11, 13, 16, 18, 19, 21, 24, 25, 26, 27, 28, 29, 32, 33, 34, 36, 38] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 6, 8, 10, 11, 13, 18, 19, 21, 24, 25, 27, 32, 34, 36, 38] [1, 3, 5, 7, 9, 12, 14, 15, 17, 20, 22, 23, 30, 31, 35, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 35 [2, 4, 6, 8, 11, 13, 16, 18, 19, 21, 24, 25, 26, 27, 28, 29, 32, 33, 34, 36, 38] [11, 16, 18, 28, 38] [2, 4, 6, 8, 13, 19, 21, 24, 25, 26, 27, 29, 32, 33, 34, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 13, 15, 17, 19, 21, 24, 26, 31, 32, 33, 34, 36] [1, 3, 5, 7, 9, 11, 14, 16, 18, 20, 22, 28, 30, 35, 37, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 35 [2, 4, 6, 8, 13, 19, 21, 24, 25, 26, 27, 29, 32, 33, 34, 36] [19, 27, 29, 33] [2, 4, 6, 8, 13, 21, 24, 25, 26, 32, 34, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 3, 5, 7, 9, 15, 19, 20, 22, 27, 29, 31, 33, 35] [0, 2, 4, 6, 8, 10, 11, 13, 14, 17, 18, 21, 23, 24, 25, 26, 30, 32, 34, 36] (by decide)
  intro hK
  refine L_lib_31135.split hK 35 [2, 4, 6, 8, 13, 21, 24, 25, 26, 32, 34, 36] [25, 26, 32] [2, 4, 6, 8, 13, 21, 24, 34, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 5, 6, 8, 10, 11, 13, 17, 19, 20, 21, 23, 24, 27, 33, 34, 36, 37, 38] [7, 9, 25, 26, 28, 30, 31, 32, 35] (by decide)
  intro hK
  refine L_lib_31135.split hK 35 [2, 4, 6, 8, 13, 21, 24, 34, 36] [2] [4, 6, 8, 13, 21, 24, 34, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 4, 6, 8, 10, 11, 13, 14, 19, 21, 23, 25, 26, 27, 28, 31, 32, 34, 36, 37] [1, 2, 3, 5, 7, 9, 12, 15, 16, 17, 20, 22, 30, 35, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 35 [4, 6, 8, 13, 21, 24, 34, 36] [34] [4, 6, 8, 13, 21, 24, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 6, 8, 10, 11, 13, 17, 19, 21, 24, 25, 26, 28, 29, 31, 33, 36] [1, 3, 5, 7, 9, 12, 14, 16, 20, 22, 30, 32, 34, 35, 37, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 35 [4, 6, 8, 13, 21, 24, 36] [13] [4, 6, 8, 21, 24, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 6, 8, 10, 12, 17, 19, 21, 24, 28, 29, 31, 34, 36] [1, 3, 5, 7, 9, 11, 13, 14, 15, 18, 20, 22, 30, 33, 35, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 35 [4, 6, 8, 21, 24, 36] [24] [4, 6, 8, 21, 36] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [1, 2, 4, 5, 6, 8, 10, 11, 12, 13, 14, 16, 18, 19, 21, 22, 23, 25, 27, 29, 31, 33, 36, 38] [7, 9, 24, 26, 28, 30, 32, 35] (by decide)
  intro hK
  refine L_lib_31135.split hK 35 [4, 6, 8, 21, 36] [36] [4, 6, 8, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [0, 2, 4, 6, 8, 10, 11, 12, 13, 14, 15, 17, 19, 21, 23, 24, 25, 26, 27, 28, 33, 37] [1, 3, 5, 7, 9, 16, 20, 22, 29, 30, 31, 35, 36, 38] (by decide)
  intro hK
  refine L_lib_31135.split hK 32 [0, 4, 6, 21] [0] [4, 6, 21] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [2, 4, 6, 8, 9, 11, 13, 15, 18, 19, 21, 24, 29, 33, 34, 35] [0, 1, 3, 5, 7, 10, 12, 14, 16, 20, 22, 23, 26, 27, 30, 31, 32, 37] (by decide)
  intro hK
  refine L_lib_31135.split hK 20 [0, 2, 9, 35] [0, 2, 9] [35] (by decide) (by decide) ?_ ?_
  · intro hK
    exact L_lib_31135.leaf M h hK [4, 6, 7, 18, 19, 21, 23, 25, 26, 27, 29, 31, 32] [0, 1, 2, 3, 8, 9, 10, 12, 13, 14, 16, 17, 20, 24, 30, 34, 37, 38] (by decide)
  intro hK
  exact L_lib_31135.leaf M h hK [0, 1, 3, 8, 9, 11, 12, 14, 15, 16, 19, 20, 23, 25, 27, 29, 31, 34, 35, 37, 38] [2, 4, 6, 7, 17, 18, 21, 24, 26, 28, 30, 32] (by decide)
