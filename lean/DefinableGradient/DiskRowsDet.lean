module

public import DefinableGradient.DiskRowsAxis

/-! # Nonsingularity on the radial slice -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskRows
open Matrix OMinimal Formula Minimum DiskMetric

variable (C : Anchored) {y : Point C.m} {R : ℝ}

/-- Lemma 3.17(ii) (lem:disk-rows, it:disk:radial, eq:disk:radial-pull),
the derivative of the inverse of θ cancels Dθ, so Dζ is injective. -/
theorem radial_det (hy : y ∈ C.W) (hR : R ∈ C.I) :
    LinearMap.det (fderiv ℝ C.ζ (y, R)).toLinearMap ≠ 0 := by
  have hx : (y,R • C.e) ∈ C.W ×ˢ C.D := ⟨hy,in_disk C hR⟩
  have hi := (C.inverse.2.2.1.contDiffAt
    (C.images.1.mem_nhds (mem_image_of_mem _ hx))).differentiableAt (by norm_num)
  have hd := (theta_derivative C hy (in_disk C hR)).1
  have hl := ((hi.hasFDerivAt.comp _ hd.hasFDerivAt).congr_of_eventuallyEq (f₁ := id) (by
    filter_upwards [(ProfileJet.lift_regular C).1.mem_nhds hx] with w hw
    exact (C.inverse.1 hw).symm)).unique (hasFDerivAt_id _)
  have hcancel (x : Point C.m × ℝ) :
      fderiv ℝ C.invθ (C.θ (y,R • C.e)) (includeAxis C (fderiv ℝ C.ζ (y,R) x)) =
        includeAxis C x := by
    rw [← (radial_lift C hy hR).2 x]
    exact DFunLike.congr_fun hl (includeAxis C x)
  apply IsUnit.ne_zero
  rw [← LinearMap.isUnit_iff_isUnit_det,LinearMap.isUnit_iff_ker_eq_bot,
    LinearMap.ker_eq_bot]
  intro x z he
  change fderiv ℝ C.ζ (y,R) x = fderiv ℝ C.ζ (y,R) z at he
  rw [← project_include C x,← project_include C z,← hcancel x,← hcancel z,he]

#print axioms radial_det

end DefinableGradient.NormalChart.DiskRows
