module

public import DefinableGradient.PolarHeightLower
public import DefinableGradient.ExceptionalProfileFlat

/-! # The normalized height and graph remainder -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Height
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open FrameRows ExteriorOrder

variable (C : Excursions.Data) {t : ℝ} {y : Point C.m}

open FrameCalc FrameSmooth
variable {Ξ : Mat C.k} {S : Matrix (Fin C.k) (Fin C.m) ℝ}

variable {E : Set (Point (C.m + 1))} {τ : ℝ}

/-- Theorem 4.8 (nri:polar). The late set 𝔘 of physical graph coordinates. -/
def good (E : Set (Point (C.m + 1))) := {t ∈ times C E | base C t ∈ C.U}

/-- Theorem 4.8 (nri:polar). The normalized height above the graph. -/
def normalized (t : ℝ) := (C.ρ t)⁻¹ • (height C t - C.h (base C t))

/-- Theorem 4.8 (nri:polar, eq:polar-remainder). Estimate the error
by freezing Dh at B on the whole closed ball. -/
theorem taylor (ht : t ∈ C.positiveTimes) (hτ : 0 < τ)
    (hf : ∀ y : Point C.m, ‖y - C.B t‖ ≤ C.H * C.ρ t →
      y ∈ C.U ∧ ‖transverse C y - Ξ‖ + ‖jacobian C.h y - S‖ < τ) :
    ‖C.h (base C t) - C.h (C.B t) -
      toEuclideanLin (jacobian C.h (C.B t)) (base C t - C.B t)‖ ≤ 2 * τ * C.H * C.ρ t := by
  let x := C.B t
  let r := C.H * C.ρ t
  have hr : 0 ≤ r := mul_nonneg (zero_le_one.trans C.bounds.1) (le_of_lt ht.2)
  have hc : x ∈ Metric.closedBall x r := Metric.mem_closedBall_self hr
  have hz : base C t ∈ Metric.closedBall x r := by
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (horizontal C ht).1
  have h (y) (hy : y ∈ Metric.closedBall x r) :
      y ∈ C.U ∧ ‖jacobian C.h y - S‖ < τ := by
    rw [Metric.mem_closedBall,dist_eq_norm] at hy
    have h := hf y hy
    exact ⟨h.1,(le_add_of_nonneg_left (norm_nonneg _)).trans_lt h.2⟩
  have hd (y) (hy : y ∈ Metric.closedBall x r) :
      ‖fderiv ℝ C.h y - fderiv ℝ C.h x‖ ≤ 2 * τ := by
    rw [← Foot.jac_sub_norm]
    have hh := norm_sub_le (jacobian C.h y - S) (jacobian C.h x - S)
    rw [sub_sub_sub_cancel_right] at hh
    linarith [(h _ hy).2,(h _ hc).2]
  have hm := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le'
    (fun y hy ↦ (C.graph.1.contDiffAt
      (C.base.1.mem_nhds (h _ hy).1)).differentiableAt (by norm_num)) hd hc hz
  rw [jacobian,LinearEquiv.apply_symm_apply,mul_assoc (2 * τ)]
  exact hm.trans (mul_le_mul_of_nonneg_left (horizontal C ht).1 (by positivity))

/-- Theorem 4.8 (nri:polar, eq:polar-remainder). Divide by the positive
radius and estimate the action of the transverse matrix difference. -/
theorem normalized_bound (ht : t ∈ C.positiveTimes) (hτ : 0 < τ)
    (hf : ∀ y : Point C.m, ‖y - C.B t‖ ≤ C.H * C.ρ t →
      y ∈ C.U ∧ ‖transverse C y - Ξ‖ + ‖jacobian C.h y - S‖ < τ) :
    ‖normalized C t - toEuclideanLin Ξ (C.ω t)‖ ≤ (2 * C.H + 1) * τ := by
  have hr : 0 < C.ρ t := ht.2
  have hu : C.ρ t • normalized C t = height C t - C.h (base C t) :=
    smul_inv_smul₀ hr.ne' _
  have hm := taylor C ht hτ hf
  have he := (horizontal C ht).2
  have h₀ : ‖C.B t - C.B t‖ ≤ C.H * C.ρ t := by
    rw [sub_self,norm_zero]
    exact mul_nonneg (zero_le_one.trans C.bounds.1) hr.le
  have hd : ‖transverse C (C.B t) - Ξ‖ ≤ τ :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hf _ h₀).2.le
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (toEuclideanLin (transverse C (C.B t)) (C.ω t)) _).trans ?_
  have h₁ : ‖normalized C t - toEuclideanLin (transverse C (C.B t)) (C.ω t)‖ ≤ 2 * τ * C.H := by
    apply le_of_mul_le_mul_right _ hr
    rw [mul_comm _ (C.ρ t),← norm_smul_of_nonneg hr.le,smul_sub,hu]
    rw [← neg_sub, norm_neg]
    rw [show C.ρ t • toEuclideanLin (transverse C (C.B t)) (C.ω t) =
      height C t - C.h (C.B t) -
        toEuclideanLin (jacobian C.h (C.B t)) (base C t - C.B t) by rw [he,add_sub_cancel_left]]
    convert hm using 2
    abel
  have h₂ : ‖toEuclideanLin (transverse C (C.B t)) (C.ω t) -
      toEuclideanLin Ξ (C.ω t)‖ ≤ τ := by
    have h : ‖toEuclideanLin (transverse C (C.B t) - Ξ) (C.ω t)‖ ≤
        ‖transverse C (C.B t) - Ξ‖ * ‖C.ω t‖ := l2_opNorm_mulVec _ (C.ω t).ofLp
    rw [map_sub,LinearMap.sub_apply,(Comparison.direction C ht).2.2,mul_one] at h
    exact h.trans hd
  exact (add_le_add h₁ h₂).trans_eq (by ring)

#print axioms good
#print axioms normalized
#print axioms taylor
#print axioms normalized_bound

end DefinableGradient.Polar.Height
