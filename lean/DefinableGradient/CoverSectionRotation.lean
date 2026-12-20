module

public import DefinableGradient.CoverSection
public import DefinableGradient.CoverPatch
public import DefinableGradient.BlockRotateRank

/-! # Rotation invariance of coordinate dimension -/

@[expose] public section
noncomputable section
open Set WithLp
namespace DefinableGradient.Cover
variable {S : OMinimal} {m n : ℕ} {E : Set (Point n)}

/-- Lemma 2.37 (pre:cover), each coordinate projection with interior
yields an immersed patch, including projections to the point. -/
theorem projected_patch (hd : S.DefSet E) (i : Fin m ↪ Fin n)
    (hi : (interior (select i '' E)).Nonempty) : Patch E m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨_, hx⟩ := hi
    obtain ⟨x, hx, _⟩ := interior_subset hx
    exact ⟨univ, fun _ ↦ x, isOpen_univ, univ_nonempty, contDiffOn_const,
      fun _ _ ↦ hx, fun _ _ ↦ Function.injective_of_subsingleton _⟩
  · exact patch_of_projection hm (i ⟨0, hm⟩).pos hd i hi

/-- Lemma 2.37 (pre:cover), preserve lower bounds on dimension by
rotating the parametrization and finding an invertible minor. -/
theorem dimension_le_rotated (hd : S.DefSet E) (R : Point n ≃ₗᵢ[ℝ] Point n) :
    dimension E ≤ dimension (R '' E) := by
  apply sSup_le
  rintro _ ⟨k, i, rfl, hi⟩
  obtain ⟨V, f, ho, hv, hf, ht, hr⟩ := patch_rotate (projected_patch hd i hi) R
  exact parametrized_dimension ho hv hf ht hr

/-- Lemma 2.37 (pre:cover), invariance of the dimension of a definable
set under the permitted orthogonal coordinate changes. -/
theorem dimension_rotate (hd : S.DefSet E) (R : Point n ≃ₗᵢ[ℝ] Point n) :
    dimension (R '' E) = dimension E := by
  refine le_antisymm ?_ (dimension_le_rotated hd R)
  have hh := dimension_le_rotated (rotate_defSet hd R) R.symm
  simpa only [image_image, R.symm_apply_apply, image_id'] using hh

#print axioms projected_patch
#print axioms dimension_le_rotated
#print axioms dimension_rotate

end DefinableGradient.Cover

