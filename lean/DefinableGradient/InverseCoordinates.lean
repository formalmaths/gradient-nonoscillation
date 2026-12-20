module

public import DefinableGradient.RankTube

/-! # Euclidean coordinates on the source of the normal chart -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient.NormalChart
open Formula Minimum OMinimal

variable {m k : ℕ} {δ : Point m → ℝ} {U : Set (Point m)}

/-- Lemma 2.45 (nri:s2:inverse). Split the Euclidean coordinates linearly. -/
def unpack (m k : ℕ) : Point (m + k) ≃L[ℝ] Point m × Point k :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z ↦ (fstCoord m k z, last m k z)
      invFun := joint
      left_inv := fun z ↦ split_coords z
      right_inv := fun z ↦ Prod.ext (fstCoord_concat z.1 z.2) (last_concat z.1 z.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

@[simp] theorem unpack_cat (x : Point m) (y : Point k) :
    unpack m k (concatenate x y) = (x,y) :=
  Prod.ext (fstCoord_concat x y) (last_concat x y)

@[simp] theorem cat_unpack (z : Point (m + k)) :
    concatenate (unpack m k z).1 (unpack m k z).2 = z := split_coords z

theorem continuous_delta (hδ : ∀ u v, |δ u - δ v| ≤ ‖u - v‖) : Continuous δ := by
  apply LipschitzWith.continuous (K := 1)
  exact LipschitzWith.of_dist_le_mul (fun u v ↦ by
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] using
      (show dist (δ u) (δ v) ≤ dist u v by rw [Real.dist_eq, dist_eq_norm]; exact hδ u v))

theorem open_U (hδ : ∀ u v, |δ u - δ v| ≤ ‖u - v‖) (hU : U = {u | 0 < δ u}) : IsOpen U :=
  hU.symm ▸ isOpen_lt continuous_const (continuous_delta hδ)

#print axioms unpack_cat
#print axioms cat_unpack
#print axioms continuous_delta
#print axioms open_U
end DefinableGradient.NormalChart
