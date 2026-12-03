import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7549 : (∀ (n : ℕ) (N : Fin n → Finset (Fin n)) (colour : Fin n → Fin 3) (r : ℚ) (α : Fin n → Fin n → ℚ),
  (∀ v, v ∉ N v) →
  (∀ v w, w ∈ N v ↔ v ∈ N w) →
  (∀ v w, w ∈ N v → colour w ≠ colour v) →
  1 < r →
  (∀ u v, α u v = α v u) →
  (∀ u v, v ∈ N u → -r < α u v ∧ α u v < r) →
  (Finset.univ : Finset (Fin n)).sum (fun u => (N u).sum (fun v => α u v)) =
    (Finset.univ : Finset (Fin n)).sum (fun u => ((N u).card : ℚ)) →
  let x : Fin n → ℚ := fun v => if colour v = 0 then (2 : ℚ) else (-1 : ℚ);
  let y : Fin n → ℚ := fun v =>
    if colour v = 0 then (0 : ℚ) else if colour v = 1 then (1 : ℚ) else (-1 : ℚ);
  let wbh : (Fin n → ℚ) → Fin n → ℚ := fun f u =>
    (1 + (N u).sum (fun v => (α u v) ^ 2 / (r ^ 2 - (α u v) ^ 2))) * f u +
    (N u).sum (fun v => (r * α u v / (r ^ 2 - (α u v) ^ 2)) * f v);
  let wQuad : ℚ := (Finset.univ : Finset (Fin n)).sum
    (fun u => x u * wbh x u + 3 * (y u * wbh y u));
  let degSum : ℚ := (Finset.univ : Finset (Fin n)).sum (fun u => ((N u).card : ℚ));
  let uQuad : ℚ := 4 * (n : ℚ) + 2 * degSum * ((2 - r) / (r ^ 2 - 1));
  wQuad - uQuad = r * (Finset.univ : Finset (Fin n)).sum (fun u =>
    (N u).sum (fun v => (α u v - 1) ^ 2 *
      (1 / ((r - 1) ^ 2 * (r - α u v)) + 3 / ((r + 1) ^ 2 * (r + α u v))))) ∧
  uQuad ≤ wQuad) := by
  intro n N colour r α hirr hsymm hcol hr hαs hbd hmean x y wbh wQuad degSum uQuad
  have hr0 : (0 : ℚ) < r := by linarith
  have hxy : ∀ u, x u * x u + 3 * (y u * y u) = 4 := by
    intro u
    simp only [x, y]
    generalize colour u = c
    fin_cases c <;> norm_num
  have hedge : ∀ u v, v ∈ N u → x u * x v + 3 * (y u * y v) = -2 := by
    intro u v hv
    have hne := hcol u v hv
    simp only [x, y]
    generalize colour u = c at hne ⊢
    generalize colour v = d at hne ⊢
    fin_cases c <;> fin_cases d <;> simp_all <;> norm_num
  set K : ℚ := -2 * r * (r ^ 2 - 4 * r + 1) / ((r - 1) ^ 2 * (r + 1) ^ 2) with hK
  set c0 : ℚ := (2 - r) / (r ^ 2 - 1) with hc0
  have hpt : ∀ u v, v ∈ N u →
      4 * (α u v) ^ 2 / (r ^ 2 - (α u v) ^ 2) - 2 * (r * α u v / (r ^ 2 - (α u v) ^ 2)) - 2 * c0
        = r * ((α u v - 1) ^ 2 *
          (1 / ((r - 1) ^ 2 * (r - α u v)) + 3 / ((r + 1) ^ 2 * (r + α u v))))
          + K * (α u v - 1) := by
    intro u v hv
    obtain ⟨h1, h2⟩ := hbd u v hv
    generalize α u v = a at h1 h2 ⊢
    have ha1 : r - a ≠ 0 := by linarith
    have ha2 : r + a ≠ 0 := by linarith
    have ha3 : r ^ 2 - a ^ 2 ≠ 0 := by
      have : r ^ 2 - a ^ 2 = (r - a) * (r + a) := by ring
      rw [this]; exact mul_ne_zero ha1 ha2
    have hr1 : r - 1 ≠ 0 := by linarith
    have hr2 : r + 1 ≠ 0 := by linarith
    have hr3 : r ^ 2 - 1 ≠ 0 := by
      have : r ^ 2 - 1 = (r - 1) * (r + 1) := by ring
      rw [this]; exact mul_ne_zero hr1 hr2
    rw [hK, hc0]
    field_simp
    ring
  have hnn : ∀ u v, v ∈ N u → 0 ≤ (α u v - 1) ^ 2 *
      (1 / ((r - 1) ^ 2 * (r - α u v)) + 3 / ((r + 1) ^ 2 * (r + α u v))) := by
    intro u v hv
    obtain ⟨h1, h2⟩ := hbd u v hv
    have ha1 : 0 < r - α u v := by linarith
    have ha2 : 0 < r + α u v := by linarith
    have hr1 : 0 < r - 1 := by linarith
    have hr2 : 0 < r + 1 := by linarith
    positivity
  have hu : ∀ u, x u * wbh x u + 3 * (y u * wbh y u)
      = 4 + (N u).sum (fun v => 4 * (α u v) ^ 2 / (r ^ 2 - (α u v) ^ 2)
          - 2 * (r * α u v / (r ^ 2 - (α u v) ^ 2))) := by
    intro u
    simp only [wbh]
    have e1 : x u * ((N u).sum (fun v => (r * α u v / (r ^ 2 - (α u v) ^ 2)) * x v))
        + 3 * (y u * ((N u).sum (fun v => (r * α u v / (r ^ 2 - (α u v) ^ 2)) * y v)))
        = (N u).sum (fun v => (r * α u v / (r ^ 2 - (α u v) ^ 2)) * (-2)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v hv
      rw [← hedge u v hv]
      ring
    have e2 : (N u).sum (fun v => (α u v) ^ 2 / (r ^ 2 - (α u v) ^ 2)) * 4
        + (N u).sum (fun v => (r * α u v / (r ^ 2 - (α u v) ^ 2)) * (-2))
        = (N u).sum (fun v => 4 * (α u v) ^ 2 / (r ^ 2 - (α u v) ^ 2)
          - 2 * (r * α u v / (r ^ 2 - (α u v) ^ 2))) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      ring
    rw [← e2, ← e1, ← hxy u]
    ring
  have hW : wQuad = (Finset.univ : Finset (Fin n)).sum (fun u =>
      4 + (N u).sum (fun v => 4 * (α u v) ^ 2 / (r ^ 2 - (α u v) ^ 2)
          - 2 * (r * α u v / (r ^ 2 - (α u v) ^ 2)))) := by
    simp only [wQuad]
    exact Finset.sum_congr rfl (fun u _ => hu u)
  have hU : uQuad = (Finset.univ : Finset (Fin n)).sum (fun u =>
      4 + (N u).sum (fun v => 2 * c0)) := by
    simp only [uQuad, degSum]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.mul_sum, Finset.sum_mul]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro u _
      ring
  have hD : wQuad - uQuad = r * (Finset.univ : Finset (Fin n)).sum (fun u =>
      (N u).sum (fun v => (α u v - 1) ^ 2 *
        (1 / ((r - 1) ^ 2 * (r - α u v)) + 3 / ((r + 1) ^ 2 * (r + α u v))))) := by
    rw [hW, hU, ← Finset.sum_sub_distrib]
    have step : ∀ u ∈ (Finset.univ : Finset (Fin n)),
        (4 + (N u).sum (fun v => 4 * (α u v) ^ 2 / (r ^ 2 - (α u v) ^ 2)
          - 2 * (r * α u v / (r ^ 2 - (α u v) ^ 2)))) - (4 + (N u).sum (fun v => 2 * c0))
        = r * (N u).sum (fun v => (α u v - 1) ^ 2 *
            (1 / ((r - 1) ^ 2 * (r - α u v)) + 3 / ((r + 1) ^ 2 * (r + α u v))))
          + K * ((N u).sum (fun v => α u v) - ((N u).card : ℚ)) := by
      intro u _
      have hc : ((N u).card : ℚ) = (N u).sum (fun _ => (1 : ℚ)) := by simp
      rw [hc, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro v hv
      rw [hpt u v hv]
    rw [Finset.sum_congr rfl step, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_sub_distrib, hmean, sub_self, mul_zero, add_zero]
  refine ⟨hD, ?_⟩
  have : 0 ≤ wQuad - uQuad := by
    rw [hD]
    apply mul_nonneg hr0.le
    apply Finset.sum_nonneg
    intro u _
    apply Finset.sum_nonneg
    intro v hv
    exact hnn u v hv
  linarith
