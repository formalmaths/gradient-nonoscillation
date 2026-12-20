module

public import DefinableGradient.ScalarCollar

/-! # Cylindrical decomposition for scalar alternation -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.ScalarCounts
open Formula OMinimal Minimum


variable {S : OMinimal} {m : ℕ} {U : Set (Point m)} {A : Set (Point (m + 1))}
  {J : Set ℝ} {𝓓 : Set (Set ℝ)} {b : ℝ → Point m}

/-- Lemma 2.39 (lem:scalar-crossing), a finite list of definable incidences is
constant on a common late open base. Apply the two clauses of complete open type. -/
theorem stack_fixed_tests {ι : Type} [Finite ι] (ht : Time.IsTimeFilter J 𝓓)
    (hb : CompleteOpenType S J 𝓓 J b) (hU : S.DefSet U) (hl : J ∩ b ⁻¹' U ∈ 𝓓)
    (T : ι → Set (Point m)) (hT : ∀ i, S.DefSet (T i)) :
    ∃ V ⊆ U, IsOpen V ∧ S.DefSet V ∧ J ∩ b ⁻¹' V ∈ 𝓓 ∧
      ∀ i, V ⊆ T i ∨ Disjoint V (T i) := by
  classical
  let col (x : Point m) (i : ι) : Bool := decide (x ∈ T i)
  have hcol (c : ι → Bool) : S.DefSet {x ∈ U | col x = c} := by
    have h (i : ι) : Test S (fun x ↦ col x i = c i) := by
      cases hc : c i
      · exact iff_test (show Test S (fun x ↦ x ∈ T i) from hT i).neg
          (fun _ ↦ by simp [col])
      · exact iff_test (hT i) (fun _ ↦ by simp [col])
    exact iff_test ((show Test S (fun x ↦ x ∈ U) from hU).conj (Test.all _ h))
      (fun _ ↦ and_congr_right fun _ ↦ ⟨funext,fun e i ↦ congrFun e i⟩)
  obtain ⟨c,hc⟩ := fixed_color ht hb hl hcol
  let C := {x ∈ U | col x = c}
  refine ⟨interior C,fun _ h ↦ (interior_subset h).1,isOpen_interior,S.interior_def (hcol c),
    late_remove ht hb (hcol c) (S.interior_def (hcol c)) hc ?_,?_⟩
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (interior_subset hx).2 (interior_mono sdiff_subset hx)
  · intro i
    cases hi : c i
    · right
      apply Set.disjoint_left.mpr
      intro x hx hxi
      have e := (congrFun (interior_subset hx).2 i).trans hi
      simp [col,hxi] at e
    · left
      intro x hx
      have e := (congrFun (interior_subset hx).2 i).trans hi
      simpa [col] using e

/-- Lemma 2.39 (lem:scalar-crossing), two points of one interval avoiding the
frontier of the fiber have identical membership in the fiber. -/
theorem interval_membership {E : Set ℝ} {a b : ℝ}
    (hf : ∀ v ∈ uIcc a b, v ∉ frontier E) : a ∈ E ↔ b ∈ E := by
  have hs : uIcc a b ⊆ interior E ∪ (closure E)ᶜ := by
    intro y hy
    by_cases h : y ∈ closure E
    · exact Or.inl (by by_contra hi; exact hf y hy ⟨h,hi⟩)
    · exact Or.inr h
  have trans (a' b' : ℝ) (ha : a' ∈ uIcc a b) (hb : b' ∈ uIcc a b)
      (he : a' ∈ E) : b' ∈ E := by
    rcases hs hb with hi | hi
    · exact interior_subset hi
    rcases hs ha with h | h
    · obtain ⟨y,_,hy,hy'⟩ := isPreconnected_uIcc (interior E) (closure E)ᶜ
          isOpen_interior isClosed_closure.isOpen_compl hs ⟨a',ha,h⟩ ⟨b',hb,hi⟩
      exact (hy' (subset_closure (interior_subset hy))).elim
    · exact (h (subset_closure he)).elim
  exact ⟨trans a b left_mem_uIcc right_mem_uIcc,trans b a right_mem_uIcc left_mem_uIcc⟩

#print axioms stack_fixed_tests
#print axioms interval_membership

end DefinableGradient.ScalarCounts
