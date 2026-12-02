import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.L_meta_131295
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers.PermInputs

def lift : Fin 6 → Fin 8 := fun i => ⟨i.1, by omega⟩

def ptOf (m : Nat) : Fin 6 → Bool := fun i => m.testBit i

theorem pad_rel (x : Fin 6 → Bool) :
    Rel 6 8 lift (List.ofFn x) (List.ofFn x ++ [false, true]) := by
  refine ⟨by simp, by simp, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_append _ _ _ _ (by simpa [lift] using hw)]
    rfl
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp <;> omega), List.getD_eq_default _ _ (by simp <;> omega)]

theorem out_wire (C : Circuit) (x : Fin 6 → Bool) :
    ((relabel 6 8 lift C).wires (List.ofFn x ++ [false, true])).getD (wmap 6 8 lift C.output) false
      = C.eval (List.ofFn x) :=
  (rel_fold 6 8 lift C.gates _ _ (pad_rel x)).2.2 C.output

theorem fan_lift (C : Circuit) (fan : FanInTwo C) : FanInTwo (relabel 6 8 lift C) := by
  intro g hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  exact ⟨(fan g0 hg0).1, by simpa [relGate] using (fan g0 hg0).2⟩

theorem nots_lift (C : Circuit) :
    PEqualNP.NotBracket.notCount (relabel 6 8 lift C) = PEqualNP.NotBracket.notCount C := by
  simp [PEqualNP.NotBracket.notCount, relabel, List.filter_map, Function.comp_def, relGate]
  congr!

theorem index_ptOf (m : Nat) (hm : m < 64) : tableIndex (ptOf m) = m := by
  revert m
  decide

end PEqualNP.Outside.L_meta_131295

open PEqualNP.Outside.L_meta_131295 PEqualNP.MetaComplexity.Helpers.PermInputs
theorem PEqualNP.Outside.L_meta_131295 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (1121395210027313664 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C) := by
  intro C fan hev
  obtain ⟨r, rmono, rbound, rstep⟩ :=
    PEqualNP.MarkedInversionRank.circuit_rank (n := 6) _ (fan_lift C fan)
  rw [nots_lift] at rbound

  have fall : ∀ a b : Nat, a < 64 → b < 64 → ptOf a ≤ ptOf b →
      (1121395210027313664 : Nat).testBit a = true →
      (1121395210027313664 : Nat).testBit b = false → r (ptOf a) ≠ r (ptOf b) := by
    intro a b ha hb hab ta tb e
    have h := rstep _ _ hab e (wmap 6 8 lift C.output)
    rw [out_wire, out_wire, hev, hev, index_ptOf a ha, index_ptOf b hb, ta, tb] at h
    exact absurd (h rfl) (by decide)
  have s1 := fall 13 29 (by omega) (by omega) (by decide) (by decide) (by decide)
  have s2 := fall 31 63 (by omega) (by omega) (by decide) (by decide) (by decide)
  have m1 := rmono (show ptOf 13 ≤ ptOf 29 by decide)
  have m2 := rmono (show ptOf 29 ≤ ptOf 31 by decide)
  have m3 := rmono (show ptOf 31 ≤ ptOf 63 by decide)
  have top := rbound (ptOf 63)
  by_contra hc
  have : PEqualNP.NotBracket.notCount C = 0 ∨ PEqualNP.NotBracket.notCount C = 1 := by omega
  rcases this with e | e <;> rw [e] at top <;> omega
