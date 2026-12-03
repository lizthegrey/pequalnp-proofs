import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.L_meta_131808_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers.PermInputs

def emb : Fin 6 → Fin 8 := Fin.castLE (by decide)

theorem fanin_emb (C : Circuit) (h : FanInTwo C) : FanInTwo (relabel 6 8 emb C) := by
  intro g hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  exact ⟨(h g0 hg0).1, by simpa [relGate] using (h g0 hg0).2⟩

theorem nots_emb (C : Circuit) :
    PEqualNP.NotBracket.notCount (relabel 6 8 emb C) = PEqualNP.NotBracket.notCount C := by
  unfold PEqualNP.NotBracket.notCount relabel
  simp only
  induction C.gates with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, List.filter_cons, relGate]
    split <;> simp_all

theorem eval_emb (C : Circuit) (y : Fin 6 → Bool) :
    ((relabel 6 8 emb C).wires (List.ofFn y ++ [false, true])).getD (wmap 6 8 emb C.output) false =
      C.eval (List.ofFn y) := by
  have hR : Rel 6 8 emb (List.ofFn y) (List.ofFn y ++ [false, true]) := by
    refine ⟨by simp, by simp, ?_⟩
    intro w
    unfold wmap
    split
    · rename_i hw
      have hl : w < (List.ofFn y).length := by simpa using hw
      show (List.ofFn y ++ [false, true]).getD w false = _
      exact List.getD_append _ _ _ _ hl
    · rename_i hw
      rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]
  exact (rel_fold 6 8 emb C.gates _ _ hR).2.2 C.output

def mask (m : ℕ) : Fin 6 → Bool := fun i => m.testBit i

theorem main (C : Circuit) (fan : FanInTwo C)
    (hC : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (6144170449593924216 : Nat).testBit (tableIndex x)) :
    2 ≤ PEqualNP.NotBracket.notCount C := by
  obtain ⟨r, hmono, hbound, hstep⟩ :=
    PEqualNP.MarkedInversionRank.circuit_rank (n := 6) (relabel 6 8 emb C) (fanin_emb C fan)
  rw [nots_emb] at hbound

  have fall : ∀ x y : Fin 6 → Bool, x ≤ y → C.eval (List.ofFn x) = true →
      C.eval (List.ofFn y) = false → r x < r y := by
    intro x y xy ex ey
    rcases lt_or_eq_of_le (hmono xy) with hlt | heq
    · exact hlt
    · have hw := hstep x y xy heq (wmap 6 8 emb C.output)
      rw [eval_emb, eval_emb] at hw
      rw [hw ex] at ey
      exact absurd ey (by decide)
  have e20 : C.eval (List.ofFn (mask 20)) = true := by rw [hC]; decide
  have e52 : C.eval (List.ofFn (mask 52)) = false := by rw [hC]; decide
  have e54 : C.eval (List.ofFn (mask 54)) = true := by rw [hC]; decide
  have e55 : C.eval (List.ofFn (mask 55)) = false := by rw [hC]; decide
  have s1 : mask 20 ≤ mask 52 := fun i => by revert i; decide
  have s2 : mask 52 ≤ mask 54 := fun i => by revert i; decide
  have s3 : mask 54 ≤ mask 55 := fun i => by revert i; decide
  have r1 := fall _ _ s1 e20 e52
  have r2 := hmono s2
  have r3 := fall _ _ s3 e54 e55
  have rb := hbound (mask 55)
  by_contra hn
  have hle : PEqualNP.NotBracket.notCount C ≤ 1 := by omega
  have hp : 2 ^ PEqualNP.NotBracket.notCount C ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hle
  omega

end PEqualNP.Outside.L_meta_131808_aux

theorem PEqualNP.Outside.L_meta_131808 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (6144170449593924216 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C) :=
  fun C fan hC => PEqualNP.Outside.L_meta_131808_aux.main C fan hC
