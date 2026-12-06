import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

namespace PEqualNP.Outside.L_lib_30802_aux

inductive Tree
  | leaf (colour : Nat)
  | fork (row mask : Nat) (yes no : Tree)

abbrev Domain := Nat → Nat → Bool
def initial (N : List (List Nat)) : Domain := fun v w =>
  if 3 ≤ (N.getD v []).toFinset.card then (N.getD v []).contains w else w != v && !(N.getD v []).contains w
def cut (D : Domain) (r mask : Nat) (b : Bool) : Domain := fun v w =>
  D v w && (v != r || mask.testBit w == b)
def leafOK (N : List (List Nat)) (n s t : Nat) (D : Domain) (c : Nat) : Bool :=
  c.testBit s != c.testBit t && decide (∀ v : Fin n,
    (N.getD v []).any (fun w => c.testBit w == c.testBit v.val) = true ∨
    ∀ w : Fin n, D v w = true → c.testBit w.val = c.testBit v.val)
def check (N : List (List Nat)) (n s t : Nat) : Tree → Domain → Bool
  | .leaf c,D => leafOK N n s t D c
  | .fork r m a b,D => check N n s t a (cut D r m true) && check N n s t b (cut D r m false)

theorem completeColour {N : List (List Nat)} {n s t : Nat} (f : Fin n → Fin n)
    (tree : Tree) (D : Domain) (ok : check N n s t tree D = true)
    (valid : ∀ v : Fin n, D v (f v) = true) :
    ∃ c : Nat, c.testBit s ≠ c.testBit t ∧ ∀ v : Fin n,
      (∃ w ∈ N.getD v [], c.testBit w = c.testBit v.val) ∨ c.testBit (f v).val = c.testBit v.val := by
  induction tree generalizing D with
  | leaf c =>
    change leafOK N n s t D c = true at ok
    simp only [leafOK,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at ok
    refine ⟨c,ok.1,fun v => ?_⟩
    rcases ok.2 v with h | h
    · left
      simpa only [List.any_eq_true,beq_iff_eq] using h
    · exact Or.inr (h (f v) (valid v))
  | fork r m a b ia ib =>
    change (_ && _) = true at ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨ha,hb⟩ := ok
    by_cases hr : r < n
    · let bit := m.testBit (f ⟨r,hr⟩).val
      have pass : ∀ v : Fin n, cut D r m bit v (f v) = true := by
        intro v
        by_cases eq : v.val = r
        · have ev : v = ⟨r,hr⟩ := Fin.ext eq
          simpa [cut,bit,ev] using valid v
        · simp [cut,valid,eq]
      cases he : bit
      · exact ib _ hb (he ▸ pass)
      · exact ia _ ha (he ▸ pass)
    · apply ia _ ha
      intro v
      have diff := show v.val ≠ r by omega
      simp [cut,valid,diff]

theorem walk {N M : List (List Nat)} {n s t : Nat} (hs : s < n) (ht : t < n)
    (ext : ∀ v : Nat, v < n → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (tree : Tree) (ok : check N n s t tree (initial N) = true) :
    ∃ p q : Nat → Nat, p 0 = s ∧ q 0 = t ∧
      (∀ i, p (i+1) ∈ M.getD (p i) [] ∧ q (i+1) ∈ M.getD (q i) []) ∧ ∀ i j, p i ≠ q j := by
  classical
  have extra (v : Fin n) : ∃ w : Fin n, w.val ∈ M.getD v [] ∧ initial N v w = true := by
    obtain ⟨inc,good,large⟩ := ext v v.isLt
    by_cases rich : 3 ≤ (N.getD v []).toFinset.card
    · obtain ⟨w,mem⟩ := Finset.card_pos.mp (show 0 < (N.getD v []).toFinset.card by omega)
      have old := List.mem_toFinset.mp mem
      have wm := inc w old
      refine ⟨⟨w,(good w wm).1⟩,wm,?_⟩
      unfold initial
      rw [if_pos rich]
      exact List.contains_iff_mem.mpr old
    · have nsub : ¬ (M.getD v []).toFinset ⊆ (N.getD v []).toFinset := fun sub =>
        (by have := Finset.card_le_card sub; omega)
      obtain ⟨w,hw,hn⟩ := Finset.not_subset.mp nsub
      have wm := List.mem_toFinset.mp hw
      obtain ⟨bound,diff⟩ := good w wm
      refine ⟨⟨w,bound⟩,wm,?_⟩
      unfold initial
      rw [if_neg rich]
      simpa [diff] using (show w ∉ N.getD v [] from fun h => hn (List.mem_toFinset.mpr h))
  choose f mem valid using extra
  obtain ⟨colour,sep,keep⟩ := completeColour f tree _ ok valid
  have successor (v : Fin n) : ∃ w : Fin n, w.val ∈ M.getD v [] ∧ colour.testBit w.val = colour.testBit v.val := by
    rcases keep v with ⟨w,hw,hc⟩ | h
    · have edge := (ext v v.isLt).1 w hw
      exact ⟨⟨w,((ext v v.isLt).2.1 w edge).1⟩,edge,hc⟩
    · exact ⟨f v,mem v,h⟩
  choose step edge colourStep using successor
  let path (v : Fin n) (i : Nat) := Nat.iterate step i v
  have next (v : Fin n) (i : Nat) : path v (i+1) = step (path v i) := Function.iterate_succ_apply' step i v
  have constant (v : Fin n) (i : Nat) : colour.testBit (path v i).val = colour.testBit v.val := by
    induction i with
    | zero => rfl
    | succ i ih => rw [next,colourStep,ih]
  let u : Fin n := ⟨s,hs⟩
  let v : Fin n := ⟨t,ht⟩
  refine ⟨fun i => (path u i).val,fun i => (path v i).val,rfl,rfl,?_,?_⟩
  · intro i
    change (path u (i+1)).val ∈ M.getD (path u i).val [] ∧ (path v (i+1)).val ∈ M.getD (path v i).val []
    rw [next,next]
    exact ⟨edge _,edge _⟩
  · intro i j eq
    exact sep ((constant u i).symm.trans ((congrArg (Nat.testBit colour) eq).trans (constant v j)))

end PEqualNP.Outside.L_lib_30802_aux

namespace PEqualNP.Outside.L_lib_30802_aux
theorem template_credit_kokoro_aya_L_lib_28962 : True := trivial
def cert : Tree :=
  (.fork 14 14412457 (.leaf 14412457) (.fork 11 14396078 (.leaf 14396078) (.fork 11 14404266 (.leaf 14404266)
  (.fork 23 14414511 (.leaf 14414511) (.fork 23 31175338 (.leaf 31175338) (.fork 22 22805679 (.leaf 22805679)
  (.fork 7 18611375 (.leaf 18611375) (.fork 9 6025903 (.leaf 6025903) (.fork 9 22786730 (.leaf 22786730)
  (.fork 22 31175850 (.leaf 31175850) (.fork 20 27000623 (.leaf 27000623) (.fork 20 20690218 (.leaf 20690218)
  (.fork 20 22787370 (.leaf 22787370) (.fork 17 32243663 (.leaf 32243663) (.fork 17 20165962 (.leaf 20165962)
  (.fork 3 32047055 (.leaf 32047055) (.fork 3 19969354 (.leaf 19969354) (.fork 7 26981546 (.leaf 26981546)
  (.fork 5 25427759 (.leaf 25427759) (.fork 5 19117354 (.leaf 19117354) (.fork 5 21214506 (.leaf 21214506)
  (.fork 5 262176 (.leaf 33292255) (.fork 21 16149077 (.leaf 17405354) (.fork 21 2949200 (.leaf 30605231)
  (.fork 18 14052245 (.leaf 19502186) (.fork 18 13453973 (.leaf 20100458) (.fork 0 14387881 (.leaf 14387881)
  (.fork 6 14051925 (.leaf 19502506) (.fork 18 14961301 (.leaf 18593130) (.fork 6 852048 (.leaf 32702383)
  (.fork 8 11954517 (.leaf 21599914) (.fork 18 8670741 (.leaf 24883690) (.fork 21 10767957 (.leaf 22786474)
  (.fork 6 8670805 (.leaf 24883626) (.fork 8 2949456 (.leaf 30604975) (.fork 15 20370770 (.leaf 13183661)
  (.fork 15 19772754 (.leaf 13781677) (.fork 24 20342101 (.leaf 13212330) (.fork 18 284693 (.leaf 33269738)
  (.fork 21 2381909 (.leaf 31172522) (.fork 6 284757 (.leaf 33269674) (.fork 8 2382165 (.leaf 31172266)
  (.fork 24 19727696 (.leaf 13826735) (.fork 10 3564885 (.leaf 29989546) (.fork 18 17057813 (.leaf 16496618)
  (.fork 21 19155029 (.leaf 14399402) (.fork 6 17057877 (.leaf 16496554) (.fork 8 19155285 (.leaf 14399146)
  (.fork 10 2950480 (.leaf 30603951) (.fork 12 20338004 (.leaf 13216427) (.fork 12 19739988 (.leaf 13814443)
  (.fork 18 286743 (.leaf 33267688) (.fork 21 2383959 (.leaf 31170472) (.fork 6 286807 (.leaf 33267624)
  (.fork 8 2384215 (.leaf 31170216) (.fork 24 19162455 (.leaf 14391976) (.fork 10 2385239 (.leaf 31169192)
  (.fork 1 20338002 (.leaf 13216429) (.fork 18 294932 (.leaf 33259499) (.fork 21 2392148 (.leaf 31162283)
  (.fork 6 294996 (.leaf 33259435) (.fork 8 2392404 (.leaf 31162027) (.fork 24 19170644 (.leaf 14383787)
  (.fork 10 2393428 (.leaf 31161003) (.fork 12 19174740 (.leaf 14379691) (.fork 1 19739986 (.leaf 13814445)
  (.fork 4 204828 (.leaf 204828) (.fork 4 213020 (.leaf 213020) (.fork 15 29679555 (.fork 20 3874876
  (.leaf 3874876) (.fork 4 32243679 (.leaf 32243679) (.fork 21 3350620 (.leaf 3350620) (.leaf 30670751))))
  (.fork 4 13331101 (.leaf 13331101) (.fork 22 4980896 (.leaf 28573535) (.fork 7 786592 (.leaf 32767839)
  (.fork 23 13370016 (.leaf 20184415) (.fork 9 4981408 (.leaf 28573023) (.fork 11 13372064 (.leaf 20182367)
  (.fork 14 13388449 (.leaf 20165982) (.fork 4 13855389 (.leaf 13855389) (.fork 20 1310752 (.leaf 32243679)
  (.fork 22 6553792 (.leaf 27000639) (.fork 23 10748736 (.leaf 22805695) (.fork 11 19139904 (.leaf 14414527)
  (.fork 14 19158337 (.leaf 14396094) (.fork 9 2360128 (.leaf 31194303) (.fork 8 4456896 (.leaf 29097535)
  (.fork 24 29624000 (.leaf 3930431) (.fork 12 12851904 (.leaf 20702527) (.fork 1 12864195 (.leaf 20690236)
  (.fork 7 2359488 (.leaf 31194943) (.fork 0 19141953 (.leaf 14412478) (.fork 10 12846784 (.leaf 20707647)
  (.fork 2 32440263 (.leaf 1114168) (.leaf 19576154))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end PEqualNP.Outside.L_lib_30802_aux

theorem PEqualNP.Outside.L_lib_30802 : (
let N : List (List ℕ) := [[13, 14], [2, 15], [3, 4], [16, 17], [5, 18], [19, 20], [7, 21], [8, 22], [9, 10], [10, 23], [11, 24], [0, 12], [0, 1], [1, 2, 14], [1, 2], [2, 3], [4, 5, 17], [4, 5], [5, 6], [6, 7, 20], [6, 7], [7, 8], [8, 9], [10, 11], [11, 12]]
∀ M : List (List ℕ), M.length = 25 →
  (∀ v : ℕ, v < 25 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 25 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 18 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)
) := by
  intro N M _ ext
  exact PEqualNP.Outside.L_lib_30802_aux.walk (N:=N) (M:=M) (n:=25) (s:=3) (t:=18) (by decide) (by decide) ext PEqualNP.Outside.L_lib_30802_aux.cert (by decide +kernel)
