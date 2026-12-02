import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_gct_141 : (∃ S : Finset ℝ, 7 ≤ S.card ∧ ∀ x ∈ S, 0 < x ∧ (26281829643807702458406 * x ^ 18 - 315357758844690494658 * x ^ 35) * (7705 + 21 * x ^ 25) - (-150303984092195142770 + 673011295193275874620 * x ^ 4) * (8817 + 375016 * x ^ 13) = 0) := by
  let f : ℝ → ℝ := fun x => (26281829643807702458406 * x ^ 18 - 315357758844690494658 * x ^ 35) * (7705 + 21 * x ^ 25) - (-150303984092195142770 + 673011295193275874620 * x ^ 4) * (8817 + 375016 * x ^ 13)
  have hc : Continuous f := by fun_prop
  have up : ∀ a b : ℝ, a ≤ b → f a < 0 → 0 < f b → ∃ c, a < c ∧ c < b ∧ f c = 0 := by
    intro a b hab ha hb
    obtain ⟨c, ⟨h1, h2⟩, h3⟩ := intermediate_value_Ioo hab hc.continuousOn ⟨ha, hb⟩
    exact ⟨c, h1, h2, h3⟩
  have dn : ∀ a b : ℝ, a ≤ b → 0 < f a → f b < 0 → ∃ c, a < c ∧ c < b ∧ f c = 0 := by
    intro a b hab ha hb
    obtain ⟨c, ⟨h1, h2⟩, h3⟩ := intermediate_value_Ioo' hab hc.continuousOn ⟨hb, ha⟩
    exact ⟨c, h1, h2, h3⟩
  have v0 : 0 < f (3/4) := by norm_num [f]
  have v1 : f (153/200) < 0 := by norm_num [f]
  have v2 : 0 < f (71/80) := by norm_num [f]
  have v3 : f (47/50) < 0 := by norm_num [f]
  have v4 : 0 < f (403/400) := by norm_num [f]
  have v5 : f (91/80) < 0 := by norm_num [f]
  have v6 : 0 < f (231/200) := by norm_num [f]
  have v7 : f (29/25) < 0 := by norm_num [f]
  obtain ⟨r1, a1, b1, e1⟩ := dn _ _ (by norm_num) v0 v1
  obtain ⟨r2, a2, b2, e2⟩ := up _ _ (by norm_num) v1 v2
  obtain ⟨r3, a3, b3, e3⟩ := dn _ _ (by norm_num) v2 v3
  obtain ⟨r4, a4, b4, e4⟩ := up _ _ (by norm_num) v3 v4
  obtain ⟨r5, a5, b5, e5⟩ := dn _ _ (by norm_num) v4 v5
  obtain ⟨r6, a6, b6, e6⟩ := up _ _ (by norm_num) v5 v6
  obtain ⟨r7, a7, b7, e7⟩ := dn _ _ (by norm_num) v6 v7
  refine ⟨{r1, r2, r3, r4, r5, r6, r7}, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; intro h; rcases h with h|h|h|h|h|h <;> linarith),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; intro h; rcases h with h|h|h|h|h <;> linarith),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; intro h; rcases h with h|h|h|h <;> linarith),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; intro h; rcases h with h|h|h <;> linarith),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; intro h; rcases h with h|h <;> linarith),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; intro h; linarith),
      Finset.card_singleton]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨by linarith, e1⟩
    · exact ⟨by linarith, e2⟩
    · exact ⟨by linarith, e3⟩
    · exact ⟨by linarith, e4⟩
    · exact ⟨by linarith, e5⟩
    · exact ⟨by linarith, e6⟩
    · exact ⟨by linarith, e7⟩
