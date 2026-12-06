import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

namespace PEqualNP.Outside.L_lib_30836_aux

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

end PEqualNP.Outside.L_lib_30836_aux

namespace PEqualNP.Outside.L_lib_30836_aux
theorem template_credit_kokoro_aya_L_lib_28962 : True := trivial
def cert : Tree :=
  (.fork 21 2864468 (.leaf 1329835) (.fork 21 2782528 (.leaf 1411775) (.fork 1 2864466 (.leaf 1329837)
  (.fork 21 2766172 (.leaf 1428131) (.fork 1 3 (.leaf 3) (.fork 1 2782530 (.leaf 1411773) (.fork 12 767324
  (.leaf 3426979) (.fork 12 685376 (.leaf 3508927) (.fork 3 2864458 (.leaf 1329845) (.fork 21 2798960
  (.leaf 1395343) (.fork 1 2798962 (.leaf 1395341) (.fork 12 701808 (.leaf 3492495) (.fork 3 15 (.leaf 15)
  (.fork 3 2782538 (.leaf 1411765) (.fork 19 779644 (.leaf 3414659) (.fork 10 255356 (.leaf 3938947)
  (.fork 8 254332 (.leaf 3939971) (.fork 2 1428133 (.leaf 1428133) (.fork 2 7 (.leaf 7) (.fork 2 1493669
  (.leaf 1493669) (.fork 2 2097157 (.leaf 2097157) (.fork 0 1428153 (.leaf 1428153) (.fork 0 1493689
  (.leaf 1493689) (.fork 0 4097 (.leaf 4097) (.fork 0 2097153 (.leaf 2097153) (.fork 17 254076
  (.leaf 3940227) (.fork 4 1395349 (.leaf 1395349) (.fork 4 31 (.leaf 31) (.fork 4 1477269 (.leaf 1477269)
  (.fork 4 2097181 (.leaf 2097181) (.fork 20 3599018 (.leaf 595285) (.fork 20 1419936 (.leaf 2774367)
  (.fork 19 1713492 (.leaf 2480811) (.fork 18 2478763 (.leaf 2478763) (.fork 18 434848 (.leaf 3759455)
  (.fork 11 2550442 (.leaf 1643861) (.fork 11 371360 (.leaf 3822943) (.fork 9 2216619 (.leaf 2216619)
  (.fork 9 172704 (.leaf 4021599) (.fork 7 2216107 (.leaf 2216107) (.fork 7 172192 (.leaf 4022111)
  (.fork 15 49215 (.leaf 49215) (.fork 15 2150443 (.leaf 2150443) (.fork 15 40992 (.leaf 4153311)
  (.fork 6 57468 (.leaf 4136835) (.fork 5 63 (.leaf 63) (.fork 5 2101291 (.leaf 2101291) (.fork 5 8224
  (.leaf 4186079) (.fork 13 8220 (.leaf 4186083) (.fork 4 738655 (.fork 19 738655 (.leaf 738655)
  (.fork 19 2835805 (.leaf 2835805) (.fork 3 3151887 (.leaf 3151887) (.fork 1 3151875 (.leaf 3151875)
  (.fork 2 3151879 (.leaf 3151879) (.fork 18 3453602 (.leaf 740701) (.fork 0 3152897 (.leaf 3152897)
  (.fork 15 3202091 (.leaf 3202091) (.fork 9 3191466 (.leaf 1002837) (.fork 7 3190954 (.leaf 1003349)
  (.fork 5 3152939 (.leaf 3152939) (.fork 3 3414543 (.fork 19 779760 (.leaf 3414543) (.fork 1 2881010
  (.leaf 1313293) (.fork 7 3266751 (.leaf 3266751) (.fork 7 188656 (.leaf 4005647) (.fork 9 140116
  (.leaf 4054187) (.fork 7 3267755 (.leaf 3267755) (.fork 21 2881008 (.leaf 1313295) (.fork 12 783856
  (.leaf 3410447) (.fork 10 402752 (.leaf 3791551) (.fork 10 141120 (.leaf 4053183) (.fork 10 255472
  (.leaf 3938831) (.fork 8 41392 (.leaf 4152911) (.fork 9 3267263 (.fork 19 927040 (.leaf 3267263)
  (.fork 7 3528895 (.leaf 3528895) (.fork 3 3414031 (.leaf 3414031) (.fork 18 402260 (.leaf 3792043)
  (.fork 4 3366239 (.leaf 3366239) (.leaf 1917589)))))) (.fork 20 1453396 (.leaf 2740907) (.fork 4 1527125
  (.leaf 1527125) (.fork 19 1655445 (.leaf 1655445) (.fork 11 404820 (.leaf 3789483) (.fork 10 3667938
  (.leaf 526365) (.fork 7 2479295 (.leaf 2479295) (.leaf 2578255)))))))))))))))))))) (.fork 15 1362485
  (.leaf 1362485) (.fork 5 1313333 (.leaf 1313333) (.fork 15 3792171 (.fork 18 402132 (.leaf 3792171)
  (.fork 4 3152927 (.leaf 3152927) (.fork 4 1460949 (.leaf 1460949) (.fork 9 139988 (.leaf 4054315)
  (.fork 20 1452756 (.leaf 2741547) (.fork 0 1460937 (.leaf 1460937) (.fork 2 3152903 (.leaf 3152903)
  (.fork 2 1460933 (.leaf 1460933) (.fork 7 139476 (.leaf 4054827) (.fork 9 140096 (.leaf 4054207)
  (.fork 11 404180 (.leaf 3790123) (.fork 17 3325034 (.leaf 869269) (.fork 6 3193962 (.leaf 1000341)
  (.fork 10 402752 (.leaf 3791551) (.fork 18 3003071 (.fork 20 1191232 (.leaf 3003071) (.fork 15 3267903
  (.leaf 3267903) (.fork 4 3366239 (.leaf 3366239) (.leaf 1917589)))) (.fork 7 3792063 (.leaf 3792063)
  (.fork 4 3677215 (.leaf 3677215) (.fork 9 1264469 (.leaf 1264469) (.leaf 1527125)))))))))))))))))))
  (.fork 18 860884 (.leaf 3333419) (.fork 7 3792063 (.leaf 3792063) (.fork 7 73920 (.leaf 4120383)
  (.fork 19 665408 (.leaf 3528895) (.fork 9 3332927 (.leaf 3332927) (.leaf 1494325)))))))))))))))))))))
  (.fork 19 3139562 (.leaf 1054741) (.fork 0 1787201 (.leaf 1787201) (.fork 2 738631 (.leaf 738631)
  (.fork 20 2093024 (.leaf 2101279) (.fork 11 1044448 (.leaf 3149855) (.fork 10 2615274 (.leaf 1579029)
  (.fork 10 1189204 (.leaf 3005099) (.fork 21 3814720 (.leaf 379583) (.fork 15 1688895 (.leaf 1688895)
  (.fork 15 1754431 (.leaf 1754431) (.fork 15 2413611 (.leaf 2413611) (.fork 21 2831808 (.leaf 1362495)
  (.fork 7 1688767 (.leaf 1688767) (.fork 15 2742059 (.leaf 2742059) (.fork 21 3094464 (.leaf 1099839)
  (.fork 3 2049999 (.leaf 2049999) (.fork 18 1516500 (.leaf 2677803) (.leaf 1950399))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end PEqualNP.Outside.L_lib_30836_aux

theorem PEqualNP.Outside.L_lib_30836 : (
let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 13], [14, 15], [16, 17], [8, 9], [9, 10], [10, 18], [11, 19], [12, 20], [0, 21], [5, 6], [6, 7, 15], [6, 7], [7, 8, 17], [7, 8], [10, 11], [11, 12], [0, 12], [0, 1]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)
) := by
  intro N M _ ext
  exact PEqualNP.Outside.L_lib_30836_aux.walk (N:=N) (M:=M) (n:=22) (s:=0) (t:=13) (by decide) (by decide) ext PEqualNP.Outside.L_lib_30836_aux.cert (by decide +kernel)
