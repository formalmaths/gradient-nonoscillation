module

public import DefinableGradient.CapTestLoci

/-! # Simultaneous decisions by the complete open family -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Decision
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Levels.Choice WithLp
variable (B : Sections)
local notation "μ" => B.C.m + 1
local notation "κ" => B.C.k.val
local notation "ℓ" => (Subtype.mk μ (Nat.succ_pos _) : ℕ+)

open Polar

/-- Lemma 5.10(i) (lem:cap-tests, it:cap-decide). Every test in the
specified finite family is a definable subset of O. -/
theorem tests_data : ∀ T ∈ B.tests, T ⊆ B.O ∧ B.C.S.DefSet T := by
  intro T ht
  rcases ht with ⟨i,hi,rfl⟩|ht
  · exact ⟨fun _ h ↦ h.1,section_test B hi⟩
  obtain ⟨r,hr,ht⟩ := mem_iUnion₂.mp ht
  simp only [mem_insert_iff,mem_singleton_iff] at ht
  rcases ht with rfl|rfl|rfl
  · exact ⟨fun _ h ↦ h.1,infinite_def B hr⟩
  · exact ⟨fun _ h ↦ h.1.1,zero_def B hr⟩
  · exact ⟨fun _ h ↦ h.1.1,end_test B hr⟩

/-- Lemma 5.10(i) (lem:cap-tests, it:cap-decide). Form W by the
membership equivalences and take precisely its interior. -/
theorem common :
    ∃ U ∈ B.C.polarFamily, IsOpen U ∧ U ⊆ B.O ∧
      ∀ T ∈ B.tests, U ⊆ T ∨ U ∩ T = ∅ := by
  have hT := (polar_tests_original B.C).1
  let W := fun A : Set (Set (Point μ)) ↦
    {y ∈ B.O | ∀ T ∈ A, y ∈ T ↔ T ∈ B.C.polarFamily}
  have h (A) (ha : A.Finite) (hs : A ⊆ B.tests) : W A ∈ B.C.polarFamily := by
    induction A,ha using Set.Finite.induction_on with
    | empty =>
      have he : W ∅ = B.O := by ext; simp [W]
      exact he.symm ▸ B.base.1
    | @insert T A _ _ ih =>
      have hw := ih (subset_insert _ _ |>.trans hs)
      obtain ⟨ht,hd⟩ := tests_data B T (hs (mem_insert _ _))
      have hu := (hT.members _ B.base.1).1
      by_cases hm : T ∈ B.C.polarFamily
      · have he : W (insert T A) = W A ∩ T := by
          ext y
          simp only [W,mem_ofPred_eq,forall_mem_insert,hm,iff_true,mem_inter_iff]
          exact ⟨fun h ↦ ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h ↦ ⟨h.1.1,h.2,h.1.2⟩⟩
        rw [he]
        exact hT.inter_mem hw hm
      · have he : W (insert T A) = W A ∩ (B.C.polarDomain \ T) := by
          ext y
          simp only [W,mem_ofPred_eq,forall_mem_insert,hm,iff_false,mem_inter_iff,Set.mem_sdiff]
          exact ⟨fun h ↦ ⟨⟨h.1,h.2.2⟩,hu h.1,h.2.1⟩,fun h ↦ ⟨h.1.1,h.2.2,h.1.2⟩⟩
        rw [he]
        exact hT.inter_mem hw ((hT.choice _ (ht.trans hu) hd).resolve_left hm)
  have hw := h B.tests (tests_finite B) Subset.rfl
  have hs : W B.tests ⊆ B.O := fun _ hy ↦ hy.1
  refine ⟨_,hT.interior_mem hw,isOpen_interior,interior_subset.trans hs,fun T ht ↦ ?_⟩
  by_cases hm : T ∈ B.C.polarFamily
  · exact Or.inl fun y hy ↦ ((interior_subset hy).2 T ht).mpr hm
  · exact Or.inr (eq_empty_iff_forall_notMem.mpr fun _ hy ↦
      hm (((interior_subset hy.1).2 T ht).mp hy.2))

#print axioms tests_data
#print axioms common

end DefinableGradient.Bands.Decision
