module

public import DefinableGradient.CapDetectTrial

/-! # The sign and size of the label test -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Detection
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar WithLp InnerProductSpace
variable (D : HessianData) {y : Point (D.C.m + 1)} {s : ℝ} {j : Fin (D.C.m + 1)}
local notation "m₀" => D.C.m + 1
local notation "G₀" => D.L.gbar y
local notation "g₀" => toEuclideanLin (D.L.gbar y)
local notation "t₀" => D.L.a y
local notation "γ₀" => deriv (fun r ↦ D.F (y,r)) s
local notation "ζ₀" => D.φ j y s
local notation "w₀" => D.trial y s
local notation "e₀" => (EuclideanSpace.single (Fin.last D.C.m) (1 : ℝ) : Point m₀)
local notation "H₀" => toEuclideanLin (D.R y)ᵀ (EuclideanSpace.single j 1)
local notation "u₀" => toEuclideanLin G₀⁻¹ (toEuclideanLin (D.R y)ᵀ (EuclideanSpace.single j 1))
local notation "v₀" => (D.φ j y s)⁻¹ • (toEuclideanLin G₀⁻¹
  (toEuclideanLin (D.R y)ᵀ (EuclideanSpace.single j 1)))
local notation "d₀" => fderiv ℝ (fun x ↦ D.F (x,s)) y e₀
local notation "Hj" => Lift.row D.R j y
local notation "∇H" => dualRow D.L.gbar D.R j y
local notation "Γ₀" => Lift.correction D.L.gbar y
local notation "F₀" => (fun x ↦ D.F (x,s))
local notation "h₀" => hessian D.L.gbar (fun x ↦ D.F (x,s)) y
local notation "dg" => fderiv ℝ D.L.gbar y
local notation "W₁" => (fun x ↦ D.trial x s)
local notation "R₁" => (fun x ↦ Lift.row D.R j x (D.trial x s))
local notation "γ₁" => (fun x ↦ deriv (fun r ↦ D.F (x,r)) s)
local notation "φ₁" => (fun x ↦ D.φ j x s)
local notation "res₀" => Cap.residual (D.tensor y s) (D.mixed y s)
local notation "θ₀" => D.theta y s v₀
local notation "δ₀" => deriv (D.φ j y) s
local notation "δ₁" => deriv (fun r ↦ |D.φ j y r|) s

/-- Lemma 5.18 (nri:detect, eq:cap-row-sign). The label identity
gives the signed value of Θ at the proposed witness, and hence its
magnitude after multiplication by the absolute ratio. -/
theorem theta_sign (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius)
    (he : |D.φ j y s| = D.ratio y s) (hr : D.ratio y s ∈ Icc D.b (2 * D.b))
    (hreg : D.reg y s j) :
    δ₁ ≠ 0 ∧ θ₀ = γ₀ * ζ₀⁻¹ * δ₀ ∧ θ₀ = γ₀ * |ζ₀|⁻¹ * δ₁ ∧
    0 < Real.sign δ₁ * θ₀ ∧ 0 < |θ₀| ∧ |ζ₀| * |θ₀| = γ₀ * |δ₀| := by
  have hγ := (Downward.slope D.toComparisonData hy hs).1
  have hn := (witness_size D hy he hr).1
  have hd := exit_nonzero D y s j he hr hreg
  have hf := (label_phi_diff D (j := j) hy hs).hasDerivAt
  have hu : θ₀ = γ₀ * ζ₀⁻¹ * δ₀ := by
    rw [ComparisonData.theta,real_inner_smul_right,label_identity D hy hs]
    field_simp
    ring
  have ha : θ₀ = γ₀ * |ζ₀|⁻¹ * δ₁ := by
    rw [hu]
    change _ = _ * deriv ((|·|) ∘ D.φ j y) s
    rcases lt_or_gt_of_ne hn with h|h
    · rw [abs_of_neg h,((hasDerivAt_abs_neg h).comp s hf).deriv,inv_neg]
      ring
    · rw [abs_of_pos h,((hasDerivAt_abs_pos h).comp s hf).deriv,one_mul]
  have hp : 0 < γ₀ * |ζ₀|⁻¹ := mul_pos hγ (inv_pos.mpr (abs_pos.mpr hn))
  refine ⟨hd,hu,ha,?_,?_,?_⟩
  · rw [ha]
    rcases lt_or_gt_of_ne hd with h|h
    · rw [Real.sign_of_neg h,neg_one_mul]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg hp h)
    · rw [Real.sign_of_pos h,one_mul]
      exact mul_pos hp h
  · rw [ha]
    exact abs_pos.mpr (mul_ne_zero hp.ne' hd)
  · rw [hu,abs_mul,abs_mul,abs_of_pos hγ,abs_inv]
    have hz := abs_pos.mpr hn
    field_simp

#print axioms theta_sign

end DefinableGradient.Bands.Detection
