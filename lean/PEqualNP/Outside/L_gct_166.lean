import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_gct_166 : (∀ (d q : ℕ) (g : Fin q → MvPolynomial (Fin d) ℂ), 1 ≤ q → (∀ j, MvPolynomial.constantCoeff (g j) = 1) → ∑ j, g j = MvPolynomial.C (q : ℂ) → ∃ s : Finset (MvPolynomial (Fin d) ℂ), Ideal.span (s : Set (MvPolynomial (Fin d) ℂ)) = Ideal.span (Set.range fun j => g j - 1) ∧ s.card + 1 ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range g))) := by
  intro d q g hq hc hsum
  set R := Set.range fun j => g j - 1 with hR
  obtain ⟨b, hbR, hbspan, hbli⟩ := exists_linearIndependent ℂ R
  have hfin : b.Finite := (Set.finite_range _).subset hbR
  have : Fintype b := hfin.fintype
  refine ⟨b.toFinset, ?_, ?_⟩
  · rw [Set.coe_toFinset]
    apply le_antisymm
    · exact Ideal.span_mono hbR
    · rw [Ideal.span_le]
      intro x hx
      have hx' : x ∈ Submodule.span ℂ b := hbspan ▸ Submodule.subset_span hx
      refine Submodule.span_induction (p := fun y _ => y ∈ Ideal.span b) ?_ ?_ ?_ ?_ hx'
      · intro y hy; exact Ideal.subset_span hy
      · exact zero_mem _
      · intro y z _ _ hy hz; exact add_mem hy hz
      · intro c y _ hy
        rw [MvPolynomial.smul_eq_C_mul]
        exact Ideal.mul_mem_left _ _ hy
  · set V := Submodule.span ℂ (Set.range g)
    have hcard : Module.finrank ℂ (Submodule.span ℂ b) = b.toFinset.card :=
      finrank_span_set_eq_card hbli
    have hone : (1 : MvPolynomial (Fin d) ℂ) ∈ V := by
      have hC : MvPolynomial.C (q : ℂ) ∈ V := by
        rw [← hsum]
        exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨j, rfl⟩
      have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      have : (1 : MvPolynomial (Fin d) ℂ) = ((q : ℂ)⁻¹) • MvPolynomial.C (q : ℂ) := by
        rw [MvPolynomial.smul_eq_C_mul, ← MvPolynomial.C_mul, inv_mul_cancel₀ hq0, MvPolynomial.C_1]
      rw [this]; exact Submodule.smul_mem _ _ hC
    have hle : Submodule.span ℂ b ≤ V := by
      rw [Submodule.span_le]
      intro x hx
      obtain ⟨j, rfl⟩ := hbR hx
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨j, rfl⟩) hone
    have hnot : (1 : MvPolynomial (Fin d) ℂ) ∉ Submodule.span ℂ b := by
      intro h1
      have : ∀ y ∈ Submodule.span ℂ b, MvPolynomial.constantCoeff y = 0 := by
        intro y hy
        refine Submodule.span_induction (p := fun y _ => MvPolynomial.constantCoeff y = 0) ?_ ?_ ?_ ?_ hy
        · intro x hx
          obtain ⟨j, rfl⟩ := hbR hx
          simp [hc j]
        · simp
        · intro y z _ _ hy hz; simp [hy, hz]
        · intro c y _ hy
          rw [MvPolynomial.smul_eq_C_mul, map_mul, hy, mul_zero]
      simpa using this 1 h1
    have hlt : Submodule.span ℂ b < V :=
      lt_of_le_of_ne hle (fun h => hnot (h ▸ hone))
    have : Module.Finite ℂ V := Module.Finite.span_of_finite ℂ (Set.finite_range g)
    have := Submodule.finrank_lt_finrank_of_lt hlt
    omega
