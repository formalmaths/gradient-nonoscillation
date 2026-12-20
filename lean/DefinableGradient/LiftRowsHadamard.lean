module

public import DefinableGradient.LiftRowsBound

/-! # Finiteness of the determinant supremum -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Sample
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace
variable (C : DataLift) {b c : Point C.m} {y z v : Point (C.m + 1)}
    {Y : Mat (C.m + 1)} {i : Fin C.q}

/-- Lemma 4.11 (nri:pk:lift). Hadamard's inequality, obtained by
evaluating the Euclidean volume form on the rows. -/
theorem hadamard {p : ℕ} (M : Mat p) :
    |M.det| ≤ ∏ j, ‖(toLp 2 (M j) : Point p)‖ := by
  let _ : Fact (Module.finrank ℝ (Point p) = p) := ⟨by simp [Point]⟩
  let e := EuclideanSpace.basisFun (Fin p) ℝ
  let r := fun j ↦ (toLp 2 (M j) : Point p)
  have he : e.toBasis.toMatrix r = Mᵀ := rfl
  have h := e.toBasis.orientation.abs_volumeForm_apply_le r
  rw [Orientation.volumeForm_robust' _ e,Module.Basis.det_apply,he,det_transpose] at h
  exact h

/-- Lemma 4.11 (nri:pk:lift). Uniform upper bound on the determinant
values at one b, without any maximum-attainment hypothesis. -/
theorem det_bdd (hb : b ∈ C.U) :
    BddAbove ((fun Y ↦ |Y.det|) '' matrices C b) := by
  obtain ⟨K,hK,h⟩ := rows_bound C hb
  refine ⟨∏ _ : Fin (C.m + 1), K,?_⟩
  rintro _ ⟨Y,hY,rfl⟩
  exact (hadamard Y).trans (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
    (fun j _ ↦ h _ (hY j)))

#print axioms hadamard
#print axioms det_bdd

end DefinableGradient.Lift.Sample
