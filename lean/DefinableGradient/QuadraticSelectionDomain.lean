module

public import DefinableGradient.QuadraticFirstSelection
public import DefinableGradient.QuadraticSecondSelection
public import DefinableGradient.QuadraticChainBase

/-! # The open domain and composite for the second differentiation -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Barrier
open OMinimal Formula NormalChart Minimum

/-- Lemma 2.55 (nri:s2:quadratic), on T=O∩(A×(0,∞)) the composite
is C¹ and definable. The set O is already contained in the positive cylinder. -/
theorem selection_domain {S : OMinimal} {m : ℕ} {k : ℕ+} {U A : Set (Point m)}
    {D : Set (Point (m + k.val))} {G : Point (m + k.val) → ℝ}
    (h : Data S m k U D G) {F O : Set (Point (m + 1))} {u : Point (m + 1) → Point k}
    (hA : IsOpen A) (hdA : S.DefSet A) (hOF : O ⊆ F) (hO : IsOpen O) (hdO : S.DefSet O)
    (hpos : ∀ z ∈ F, 0 < last m 1 z 0) (hu : S.DefMap F u) (hc : ContDiffOn ℝ 1 u O)
    (hmap : ∀ z ∈ F, concatenate (fstCoord m 1 z) (u z) ∈ D) :
    let T := O ∩ (fstCoord m 1) ⁻¹' A
    let g (z : Point (m + 1)) := G (concatenate (fstCoord m 1 z) (u z))
    IsOpen T ∧ S.DefSet T ∧ (∀ z ∈ T, fstCoord m 1 z ∈ A ∧ 0 < last m 1 z 0) ∧
      S.DefScalar T g ∧ ContDiffOn ℝ 1 g O := by
  intro T g
  have hproj : ContDiff ℝ 1 (fstCoord m 1) := (unpack m 1).contDiff.fst
  have hdT : S.DefSet T := (show Test S (fun z ↦ z ∈ O) from hdO).conj (by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rcases A.eq_empty_or_nonempty with rfl | ha
      · exact iff_test (Test.true_test S _).neg (fun _ ↦ by simp)
      · rw [ha.eq_univ]
        exact Test.true_test S _
    · exact (first m 1).mem (Nat.succ_pos _) hm hdA)
  have hreg : ContDiffOn ℝ 1 (fun z ↦ concatenate (fstCoord m 1 z) (u z)) O :=
    (unpack m k.val).symm.contDiff.comp_contDiffOn (hproj.contDiffOn.prodMk hc)
  exact ⟨hO.inter (hA.preimage hproj.continuous),hdT,fun z hz ↦ ⟨hz.2,hpos z (hOF hz.1)⟩,
    S.defMap_subset (Nat.succ_pos _) one_pos (selected_value_def h.potential.2 hu hmap) hdT
      (inter_subset_left.trans hOF), h.potential.1.comp hreg (fun z hz ↦ hmap z (hOF hz))⟩

#print axioms selection_domain
end DefinableGradient.Barrier
