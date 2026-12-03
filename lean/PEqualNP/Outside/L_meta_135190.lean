import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

theorem PEqualNP.Outside.L_meta_135190 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (3683965386228784904 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) → 2 ≤ PEqualNP.NotBracket.notCount C := by
  open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
    PEqualNP.MetaComplexity.Helpers.PermInputs in
  intro C fan hC
  by_contra hlt
  rw [not_le] at hlt
  let π : Fin 6 → Fin 8 := Fin.castAdd 2
  let D := relabel 6 8 π C
  have fanD : FanInTwo D := by
    intro g hg
    simp only [D, relabel, List.mem_map] at hg
    obtain ⟨g0, hg0, rfl⟩ := hg
    simpa [relGate] using fan g0 hg0
  have cnt : PEqualNP.NotBracket.notCount D = PEqualNP.NotBracket.notCount C := by
    simp only [PEqualNP.NotBracket.notCount, D, relabel, List.filter_map, List.length_map]
    rfl
  have val : ∀ x : Fin 6 → Bool,
      (D.wires (List.ofFn x ++ [false, true])).getD (wmap 6 8 π C.output) false
        = C.eval (List.ofFn x) := by
    intro x
    have hz : List.ofFn x ++ [false, true] = List.ofFn (Fin.append x ![false, true]) := by
      rw [List.ofFn_fin_append]; simp
    have hx : (Fin.append x ![false, true]) ∘ π = x := funext fun i => Fin.append_left _ _ i
    have R := rel_fold 6 8 π C.gates _ _ (rel_init 6 8 π (Fin.append x ![false, true]))
    rw [hx] at R
    obtain ⟨_, _, R3⟩ := R
    rw [hz]
    exact R3 C.output
  obtain ⟨h, mono, bnd, same⟩ :=
    PEqualNP.MarkedInversionRank.circuit_rank (n := 6) D fanD
  have fall : ∀ a b : Fin 6 → Bool, a ≤ b →
      (3683965386228784904 : Nat).testBit (tableIndex a) = true →
      (3683965386228784904 : Nat).testBit (tableIndex b) = false → h a < h b := by
    intro a b ab fa fb
    rcases lt_or_eq_of_le (mono ab) with lt | eq
    · exact lt
    · exfalso
      have := same a b ab eq (wmap 6 8 π C.output) (by rw [val, hC]; exact fa)
      rw [val, hC, fb] at this
      exact Bool.false_ne_true this
  let p8 : Fin 6 → Bool := ![false, false, false, true, false, false]
  let p13 : Fin 6 → Bool := ![true, false, true, true, false, false]
  let p61 : Fin 6 → Bool := ![true, false, true, true, true, true]
  let p63 : Fin 6 → Bool := ![true, true, true, true, true, true]
  have l1 : p8 ≤ p13 := by intro i; fin_cases i <;> decide
  have l2 : p13 ≤ p61 := by intro i; fin_cases i <;> decide
  have l3 : p61 ≤ p63 := by intro i; fin_cases i <;> decide
  have v8 : (3683965386228784904 : Nat).testBit (tableIndex p8) = true := by
    rw [show tableIndex p8 = 8 by simp [tableIndex, Fin.sum_univ_succ, p8]]
    decide
  have v13 : (3683965386228784904 : Nat).testBit (tableIndex p13) = false := by
    rw [show tableIndex p13 = 13 by simp [tableIndex, Fin.sum_univ_succ, p13]]
    decide
  have v61 : (3683965386228784904 : Nat).testBit (tableIndex p61) = true := by
    rw [show tableIndex p61 = 61 by simp [tableIndex, Fin.sum_univ_succ, p61]]
    decide
  have v63 : (3683965386228784904 : Nat).testBit (tableIndex p63) = false := by
    rw [show tableIndex p63 = 63 by simp [tableIndex, Fin.sum_univ_succ, p63]]
    decide
  have a1 := fall _ _ l1 v8 v13
  have a2 := mono l2
  have a3 := fall _ _ l3 v61 v63
  have b := bnd p63
  rw [cnt] at b
  have : 2 ^ PEqualNP.NotBracket.notCount C ≤ 2 := by
    generalize PEqualNP.NotBracket.notCount C = k at hlt ⊢
    interval_cases k <;> norm_num
  omega
