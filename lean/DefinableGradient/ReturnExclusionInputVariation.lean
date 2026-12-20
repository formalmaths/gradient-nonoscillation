module

public import DefinableGradient.ReturnExclusionFieldFamily

/-! # Angular variation on an exterior time set -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C) {O : Set (Point (C.m + 1))} {ρ : ℝ}

include L in
/-- Proposition 6.8 (prop:return, eq:return-variation). Use the
one-cell partition of the whole ambient space in Theorem 4.8(v),
then intersect the chosen exterior set with the polar time preimage. -/
theorem variation (hO : O ∈ C.polarFamily) (hρ : 0 < ρ) :
    ∃ U₀ ∈ C.exterior, U₀ ⊆ times C O ∧
      ∀ s ∈ U₀, ∀ t ∈ U₀, s < t → Icc s t ⊆ U₀ →
        (∫ r in s..t, ‖deriv C.ω r‖) < ρ / 4 := by
  let A : Set (Set (Point (dim C.m C.k))) := {univ}
  have hp : A ∈ Blocks.Part univ := by
    constructor
    · rintro K hK
      rw [show K = univ from hK]
      exact ⟨Subset.rfl,univ_nonempty⟩
    intro x _
    exact ⟨univ,⟨mem_singleton _,mem_univ _⟩,fun _ h ↦ h.1⟩
  have hd : ∀ a ∈ A, C.S.DefSet a := by
    intro a ha
    rw [show a = univ from ha]
    exact Minimum.Test.true_test C.S _
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, hit, _, _⟩ :=
    order_original C L
  obtain ⟨_,hi⟩ := hit A hp (finite_singleton _) (by simp [A]) hd
  obtain ⟨U,hU,_,h⟩ := hi (ρ / 4) (div_pos hρ (by norm_num))
  refine ⟨_,(exterior_original C).1.1.inter hU hO.2.2,inter_subset_right,?_⟩
  intro s hs t ht hst hsub
  exact (h s hs.1 t ht.1 hst.le (hsub.trans inter_subset_left)).2

#print axioms variation


end DefinableGradient.Polar.Exclusion
