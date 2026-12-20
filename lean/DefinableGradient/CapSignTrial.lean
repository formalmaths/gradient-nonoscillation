module

public import DefinableGradient.CapSignSelector

/-! # The prescribed base gradient and its selected approximation -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Downward
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar
variable (D : ComparisonData) {y : Point (D.C.m + 1)} {s : ℝ}
  {z : Point D.C.k}
local notation "μ" => D.C.m + 1
local notation "κ₀" => D.C.k.val
local notation "∂s" => deriv (fun r ↦ D.F (y,r)) s
local notation "Jσ" => jacobian (fun x ↦ D.σ (x,s)) y

/-- Lemma 5.13 (nri:cap:sign, it:cap-small). Subtract the selected
base vector and apply the inverse metric to the transposed selector term. -/
theorem trial (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius) :
    toEuclideanLin (D.L.gbar y) (D.trial y s - D.V (y,s)) =
      toEuclideanLin Jσᵀ (D.P (y,s)) ∧
    D.L.a y * ‖D.trial y s - D.V (y, s)‖ ≤ D.C.H * D.b * ‖D.P (y, s)‖ := by
  obtain ⟨ho,hu,_,ht⟩ := Square.domain D hy
  obtain ⟨hp,hb⟩ := Comparison.metric_bounds D.C D.L
  have hg := isUnit_iff_ne_zero.mpr (hp y hu).2.det_pos.ne'
  have he : toEuclideanLin (D.L.gbar y) (D.trial y s - D.V (y,s)) =
      toEuclideanLin Jσᵀ (D.P (y,s)) := by
    rw [map_sub,ComparisonData.trial,← Rotation.act_mul,mul_nonsing_inv _ hg,
      Rotation.act_one,(D.derivatives y ho s hs).1,add_sub_cancel_left]
  refine ⟨he,?_⟩
  have hf := congrArg (toEuclideanLin (D.L.gbar y)⁻¹) he
  rw [← Rotation.act_mul,nonsing_inv_mul _ hg,Rotation.act_one] at hf
  have hi := (le_max_right _ _).trans (hb y hu)
  have ha : ‖toEuclideanLin Jσᵀ (D.P (y,s))‖ ≤ ‖Jσ‖ * ‖D.P (y,s)‖ := by
    rw [← conjTranspose_eq_transpose_of_trivial,← l2_opNorm_conjTranspose Jσ]
    exact Freezing.action le_rfl _
  have hH := zero_le_one.trans D.C.bounds.1
  rw [hf]
  calc
    _ ≤ D.L.a y * (D.C.H * (‖Jσ‖ * ‖D.P (y,s)‖)) :=
      mul_le_mul_of_nonneg_left ((Freezing.action hi _).trans
        (mul_le_mul_of_nonneg_left ha hH)) ht.le
    _ = D.C.H * (D.L.a y * ‖Jσ‖) * ‖D.P (y,s)‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (selector D hy hs).2 hH) (norm_nonneg _)

#print axioms trial

end DefinableGradient.Bands.Downward
