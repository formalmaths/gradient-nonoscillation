module

public import DefinableGradient.CoverOpenBandsFrontier

/-! # Optional endpoints of the interval containing a point -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Cover
open Formula Minimum OMinimal

/-- Lemma 2.37 (pre:cover), an open interval missing the frontier
stays in the open set if one point lies in that set. -/
theorem interval_inside {A : Set ℝ} (ho : IsOpen A) {s t : ℝ} (ht : t ∈ A)
    (hf : ∀ y ∈ uIcc t s, y ∉ frontier A) : s ∈ A := by
  have hs : uIcc t s ⊆ A ∪ (closure A)ᶜ := by
    intro y hy
    by_cases h : y ∈ A
    · exact Or.inl h
    · exact Or.inr (fun hp ↦ hf y hy ⟨hp, fun hi ↦ h (interior_subset hi)⟩)
  rcases hs right_mem_uIcc with h | h
  · exact h
  obtain ⟨y,_,hy,hy'⟩ := isPreconnected_uIcc A (closure A)ᶜ ho isClosed_closure.isOpen_compl
    hs ⟨t,left_mem_uIcc,ht⟩ ⟨s,right_mem_uIcc,h⟩
  exact (hy' (subset_closure hy)).elim

/-- Lemma 2.37 (pre:cover), choose the nearest finite endpoint on
either side when one exists. The missing endpoint represents infinity. -/
theorem endpoint_pair {ι : Type} {A : Set ℝ} (ho : IsOpen A) {t : ℝ}
    (ht : t ∈ A) (hf : (frontier A).Finite)
    (f : Option ι → ℝ) (hc : ∀ s ∈ frontier A, ∃ i, f (some i) = s) :
    ∃ i j : Option ι,
      (i.isSome = true → f i ∈ frontier A ∧ f i < t) ∧
      (j.isSome = true → f j ∈ frontier A ∧ t < f j) ∧
      ∀ s, (i.isSome = true → f i < s) → (j.isSome = true → s < f j) → s ∈ A := by
  have hL : ∃ i : Option ι, (i.isSome = true → f i ∈ frontier A ∧ f i < t) ∧
      ∀ y ∈ frontier A, y < t → i.isSome = true ∧ y ≤ f i := by
    by_cases h : (frontier A ∩ Iio t).Nonempty
    · obtain ⟨a,ha⟩ := (hf.inter_of_left _).isCompact.exists_isGreatest h
      obtain ⟨i,hi⟩ := hc a ha.1.1
      refine ⟨some i,?_,?_⟩
      · rw [hi]
        exact fun _ ↦ ha.1
      · rw [hi]
        exact fun y hy hyt ↦ ⟨rfl,ha.2 ⟨hy,hyt⟩⟩
    · exact ⟨none, by simp,fun y hy hyt ↦ (h ⟨y,hy,hyt⟩).elim⟩
  have hR : ∃ j : Option ι, (j.isSome = true → f j ∈ frontier A ∧ t < f j) ∧
      ∀ y ∈ frontier A, t < y → j.isSome = true ∧ f j ≤ y := by
    by_cases h : (frontier A ∩ Ioi t).Nonempty
    · obtain ⟨b,hb⟩ := (hf.inter_of_left _).isCompact.exists_isLeast h
      obtain ⟨j,hj⟩ := hc b hb.1.1
      refine ⟨some j,?_,?_⟩
      · rw [hj]
        exact fun _ ↦ hb.1
      · rw [hj]
        exact fun y hy hty ↦ ⟨rfl,hb.2 ⟨hy,hty⟩⟩
    · exact ⟨none, by simp,fun y hy hty ↦ (h ⟨y,hy,hty⟩).elim⟩
  obtain ⟨i,hi,hLi⟩ := hL
  obtain ⟨j,hj,hRj⟩ := hR
  refine ⟨i,j,hi,hj,fun s hs ht' ↦ interval_inside ho ht ?_⟩
  intro y hy hy'
  rcases lt_trichotomy y t with h | rfl | h
  · obtain ⟨h1,h2⟩ := hLi y hy' h
    exact (lt_min (hi h1).2 (hs h1)).not_ge (hy.1.trans h2)
  · exact hy'.2 (ho.interior_eq.symm ▸ ht)
  · obtain ⟨h1,h2⟩ := hRj y hy' h
    exact (max_lt (hj h1).2 (ht' h1)).not_ge (h2.trans hy.2)

#print axioms interval_inside
#print axioms endpoint_pair

end DefinableGradient.Cover
