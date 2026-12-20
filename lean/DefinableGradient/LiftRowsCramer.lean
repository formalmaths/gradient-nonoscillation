module

public import DefinableGradient.LiftRowsSelect

/-! # Cramer coefficients for all sampled rows -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Sample
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace
variable (C : DataLift) {b c : Point C.m} {y z v : Point (C.m + 1)}
    {Y : Mat (C.m + 1)} {i : Fin C.q}

/-- Lemma 4.11 (nri:pk:lift, eq:lift-coefficients). Cramer's rule
for the j-th coefficient of a row, by replacing row j of Y. -/
theorem cramer (hb : b ∈ C.U) (hy : Y ∈ matrices C b)
    (hh : maximumDet C b ≤ 2 * |Y.det|) {r : Point (C.m + 1)} (hr : r ∈ rows C b) :
    IsUnit Y.det ∧ (r.ofLp ᵥ* Y⁻¹) ᵥ* Y = r.ofLp ∧ ∀ j,
      |(r.ofLp ᵥ* Y⁻¹) j| ≤ maximumDet C b / |Y.det| ∧ maximumDet C b / |Y.det| ≤ 2 := by
  have hp : 0 < |Y.det| := by linarith [(positive C hb).2]
  have hu := isUnit_iff_ne_zero.mpr (abs_pos.mp hp)
  let c := r.ofLp ᵥ* Y⁻¹
  have hc : c ᵥ* Y = r.ofLp := by
    unfold c
    rw [vecMul_vecMul,nonsing_inv_mul _ hu,vecMul_one]
  refine ⟨hu,hc,fun j ↦ ⟨(le_div_iff₀ hp).mpr ?_,(div_le_iff₀ hp).mpr hh⟩⟩
  have hM : Rows.replace j c * Y ∈ matrices C b := by
    rw [Rows.replace,updateRow_mul,Matrix.one_mul,hc]
    intro k
    by_cases he : k = j
    · subst k
      rw [updateRow_self]
      exact hr
    rw [updateRow_ne he]
    exact hy k
  have h := le_csSup (det_bdd C hb) (mem_image_of_mem (fun M ↦ |M.det|) hM)
  change |(Rows.replace j c * Y).det| ≤ maximumDet C b at h
  rw [det_mul,Rows.replace_det,abs_mul] at h
  exact h

#print axioms cramer

end DefinableGradient.Lift.Sample
