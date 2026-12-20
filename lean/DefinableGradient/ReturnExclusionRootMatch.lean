module

public import DefinableGradient.ReturnExclusionRootAxis
import Mathlib.Tactic.Linarith

/-! # Proposition 6.8 (prop:return), matching the independent root with the disk equation -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data)

open WidthVisits
variable {a : Point C.m → ℝ} {U : Set (Point C.m)}
    (ha : a ∈ C.accessed) (hm : 1 ≤ C.m) (hU : U ∈ C.baseFamily) (ho : IsOpen U)
    (hc : ContDiffOn ℝ 3 a U)
    (hcol : ∀ y ∈ U, ∀ v : Point C.k, ‖v‖ < C.η * Metric.infDist y Uᶜ →
      (y, v) ∈ tube C U)

local notation "D₀" => (unitDisk (width C ha hm hU ho hc hcol))

/-- Proposition 6.8 (prop:return), eq:return-fixed-foot. At radius
‖z‖ the independent vector in eq:return-root is twice the residual
in eq:disk:jet for the actual width and gradient. -/
theorem residual_match (y x : Point C.m) (z : Point C.k) :
    rootResidual C (y, a y, gradient a y) ‖z‖ x =
      (2 : ℝ) • (D₀).𝓡 (y, a y, gradient a y, z, x) := by
  let d := (a y)⁻¹ • (C.P x - C.P y)
  let u := toEuclideanLin (C.M (C.P y)) d
  let r := 1 - ‖z‖ ^ 2 - ⟪d,u⟫
  change (2 : ℝ) • toEuclideanLin (jacobian C.P y)ᵀ u - r • gradient a y =
    (2 : ℝ) • (toEuclideanLin ((jacobian C.P y)ᵀ * C.M (C.P y)) d -
      ((2 : ℝ)⁻¹ * r) • gradient a y)
  rw [rectangular_action,smul_sub,smul_smul,← mul_assoc,mul_inv_cancel₀ two_ne_zero,one_mul]

#print axioms residual_match

/-- Proposition 6.8 (prop:return), eq:return-fixed-foot. The closed
width ball lies inside U′. Thus restricting to U′ neither loses nor
creates any root in the original strict ball. -/
theorem roots_match {y : Point C.m} (hb : Metric.closedBall y (a y) ⊆ U)
    (z : Point C.k) :
    rootSet C (y, a y, gradient a y) ‖z‖ =
      ProfileJet.roots D₀ y (a y) (gradient a y) z := by
  ext x
  change (x ∈ C.U ∧ ‖x - y‖ < a y ∧ rootResidual C (y,a y,gradient a y) ‖z‖ x = 0) ↔
    (x ∈ U ∧ ‖x - y‖ < a y ∧ (D₀).𝓡 (y,a y,gradient a y,z,x) = 0)
  have hz (w : Point C.m) : (2 : ℝ) • w = 0 ↔ w = 0 := by
    rw [smul_eq_zero,or_iff_right two_ne_zero]
  rw [residual_match C ha hm hU ho hc hcol]
  exact ⟨fun h ↦ ⟨hb (by rw [Metric.mem_closedBall,dist_eq_norm]; exact h.2.1.le),
      h.2.1,(hz _).mp h.2.2⟩,
    fun h ↦ ⟨hU.1 h.1,h.2.1,(hz _).mpr h.2.2⟩⟩

#print axioms roots_match

/-- Proposition 6.8 (prop:return), eq:return-root-id. A positive
radius with the displayed singleton root gives the same placement Y
in the encoded coordinates of the polar domain. -/
theorem root_identity {y u : Point C.m} {R : ℝ} (hr : 0 < R)
    (h : rootSet C (y, a y, gradient a y) R = {u}) :
    R ∈ uniqueRadii C (y, a y, gradient a y) ∧
      rootPoint C (y, a y, gradient a y) R = concatenate u (singletonCoord (R * a y)) := by
  have hu : R ∈ uniqueRadii C (y,a y,gradient a y) := ⟨hr,encard_eq_one.mpr ⟨_,h⟩⟩
  refine ⟨hu,?_⟩
  rw [mul_comm R,root_value C hu (x := u) (by rw [h]; exact mem_singleton _)]

#print axioms root_identity

end DefinableGradient.Polar.Exclusion

