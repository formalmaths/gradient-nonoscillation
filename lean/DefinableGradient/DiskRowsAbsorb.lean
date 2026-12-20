module

public import DefinableGradient.DiskRowsInverse

/-! # Absorbing the normal speed -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskRows
open Matrix OMinimal Formula Minimum DiskMetric

variable (C : Anchored) {y : Point C.m}

/-- Lemma 3.17 (lem:disk-rows, eq:disk:absorbed), absorb the term
σλ‖Z‖ first, then insert the resulting estimate in both components. -/
theorem absorbed (hy : y ∈ C.W) (c p : Point C.m) (Z q : Point C.k)
    {α σ ε J : ℝ} (hα : 1 ≤ α) (hj : 0 ≤ J) (hσ : 0 < σ) (hh : σ ≤ 1 / 2)
    (he : 2 * tau C * σ = ε)
    (hs : max ‖toEuclideanLin (C.G y) c + p‖ ‖C.a y • Z + q‖ ≤ C.a y * (α * J + σ * ‖Z‖)) :
    max ‖c + toEuclideanLin (C.G y)⁻¹ p‖ ‖C.a y • Z + q‖ ≤
      ε * ‖q‖ + 2 * tau C * α * C.a y * J := by
  have ha := C.width.2.1 y (C.baseW.1.1 hy)
  have ht := (tau_bound C).1
  have hτ : 0 < tau C := by linarith
  have hp : 0 < α := by linarith
  have hz : C.a y * ‖Z‖ ≤ 2 * ‖q‖ + 2 * α * C.a y * J := by
    have tri := norm_sub_le (C.a y • Z + q) q
    rw [add_sub_cancel_right,norm_smul,Real.norm_of_nonneg ha.le] at tri
    have half := mul_le_mul_of_nonneg_right hh (mul_nonneg ha.le (norm_nonneg Z))
    linarith only [tri,half,(max_le_iff.mp hs).2]
  have bound : tau C * (C.a y * (α * J + σ * ‖Z‖)) ≤
      ε * ‖q‖ + 2 * tau C * α * C.a y * J := by
    rw [← he]
    have hz' := mul_le_mul_of_nonneg_left hz (show 0 ≤ tau C * σ by positivity)
    have half := mul_le_mul_of_nonneg_right hh (show 0 ≤ tau C * α * C.a y * J by positivity)
    linarith only [hz',half]
  refine max_le ((first_bound C hy c p).trans
    ((mul_le_mul_of_nonneg_left (max_le_iff.mp hs).1 hτ.le).trans bound)) ?_
  exact (max_le_iff.mp hs).2.trans ((le_mul_of_one_le_left (by positivity) ht).trans bound)

#print axioms absorbed

end DefinableGradient.NormalChart.DiskRows
