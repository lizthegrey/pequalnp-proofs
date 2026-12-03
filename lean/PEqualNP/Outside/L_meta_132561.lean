import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.L_meta_132561_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers.PermInputs

def emb : Fin 6 → Fin 8 := Fin.castLE (by decide)

abbrev wide (C : Circuit) : Circuit := relabel 6 8 emb C

theorem wide_fan (C : Circuit) (h : FanInTwo C) : FanInTwo (wide C) := by
  intro g hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  exact ⟨(h g0 hg0).1, by simpa [relGate] using (h g0 hg0).2⟩

theorem wide_nots (C : Circuit) :
    PEqualNP.NotBracket.notCount (wide C) = PEqualNP.NotBracket.notCount C := by
  unfold PEqualNP.NotBracket.notCount wide relabel
  simp only
  induction C.gates with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, List.filter_cons, relGate]
    split <;> simp_all

theorem wide_out (C : Circuit) (x : Fin 6 → Bool) :
    ((wide C).wires (List.ofFn x ++ [false, true])).getD (wmap 6 8 emb C.output) false =
      C.eval (List.ofFn x) := by
  have base : Rel 6 8 emb (List.ofFn x) (List.ofFn x ++ [false, true]) := by
    refine ⟨by simp, by simp, ?_⟩
    intro w
    unfold wmap
    split
    · rename_i hw
      have hl : w < (List.ofFn x).length := by simpa using hw
      show (List.ofFn x ++ [false, true]).getD w false = _
      exact List.getD_append _ _ _ _ hl
    · rename_i hw
      rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]
  exact (rel_fold 6 8 emb C.gates _ _ base).2.2 C.output

def at6 (m : ℕ) : Fin 6 → Bool := fun i => m.testBit i

theorem two_nots (C : Circuit) (fan : FanInTwo C)
    (hC : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (9187202499651329928 : Nat).testBit (tableIndex x)) :
    2 ≤ PEqualNP.NotBracket.notCount C := by
  obtain ⟨r, rmono, rlt, rfix⟩ :=
    PEqualNP.MarkedInversionRank.circuit_rank (n := 6) (wide C) (wide_fan C fan)
  rw [wide_nots] at rlt

  have fall : ∀ x y : Fin 6 → Bool, x ≤ y → C.eval (List.ofFn x) = true →
      C.eval (List.ofFn y) = false → r x < r y := by
    intro x y xy hx hy
    refine lt_of_le_of_ne (rmono xy) fun same => ?_
    have up := rfix x y xy same (wmap 6 8 emb C.output)
    rw [wide_out, wide_out] at up
    rw [up hx] at hy
    exact Bool.noConfusion hy
  have b9 : C.eval (List.ofFn (at6 9)) = true := by rw [hC]; decide
  have b13 : C.eval (List.ofFn (at6 13)) = false := by rw [hC]; decide
  have b61 : C.eval (List.ofFn (at6 61)) = true := by rw [hC]; decide
  have b63 : C.eval (List.ofFn (at6 63)) = false := by rw [hC]; decide
  have s1 : at6 9 ≤ at6 13 := fun i => by revert i; decide
  have s2 : at6 13 ≤ at6 61 := fun i => by revert i; decide
  have s3 : at6 61 ≤ at6 63 := fun i => by revert i; decide
  have r1 := fall _ _ s1 b9 b13
  have r2 := rmono s2
  have r3 := fall _ _ s3 b61 b63
  have top := rlt (at6 63)
  by_contra hlt
  have k1 : PEqualNP.NotBracket.notCount C ≤ 1 := by omega
  have p1 : 2 ^ PEqualNP.NotBracket.notCount C ≤ 2 ^ 1 :=
    Nat.pow_le_pow_right (by norm_num) k1
  omega

end PEqualNP.Outside.L_meta_132561_aux

theorem PEqualNP.Outside.L_meta_132561 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (9187202499651329928 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C) :=
  fun C fan hC => PEqualNP.Outside.L_meta_132561_aux.two_nots C fan hC
