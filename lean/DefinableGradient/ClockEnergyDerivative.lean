module

public import DefinableGradient.ClockEnergyFlow
public import DefinableGradient.RestrictedField
import Mathlib.Tactic.Linarith

/-! # Dissipation of the oriented energy -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Observations.Clock
open Matrix AbsolutelyContinuousOnInterval

variable (C : Clock) {z : ℝ}

/-- Corollary 8.2 (nri:clocks, eq:obs-energy).
The energy quadratic form is strictly positive at each nonzero velocity. -/
theorem metric_pos {w v : Point C.n} (hw : w ∈ C.U) (hv : v ≠ 0) :
    0 < ⟪v, toEuclideanLin (C.M w) v⟫ := by
  have hn : v.ofLp ≠ 0 := fun h ↦ hv (congrArg (WithLp.toLp 2) h)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  exact (C.hM.2 _ hw).2.dotProduct_mulVec_pos hn

/-- Corollary 8.2 (nri:clocks, eq:obs-energy).
Compute the energy derivative by the chain rule. The two factors of z
cancel, and the metric field equation supplies the minus sign. -/
theorem energy_derivative (hz : z ∈ C.Z) :
    let O := oriented C.I z
    let x := turn C.θ z
    let μ := fun r ↦ C.rate (z * r)
    let h := fun r ↦ z * C.F (x r)
    (∀ᵐ r : ℝ, r ∈ O → deriv h r =
      -(μ r) * ⟪C.X (x r), toEuclideanLin (C.M (x r)) (C.X (x r))⟫ ∧ deriv h r ≤ 0) := by
  intro O x μ h
  filter_upwards [(C.turn_flow hz).2] with r hr
  intro hro
  have hw := C.turn_maps hz hro
  have hd := (C.hF.1.contDiffAt (C.hU.1.mem_nhds hw)).differentiableAt one_ne_zero
  have he : deriv h r = z * fderiv ℝ C.F (x r) ((μ r * z) • C.X (x r)) :=
    ((hd.hasFDerivAt.comp_hasDerivAt r (hr hro)).const_mul z).deriv
  have hx : -toEuclideanLin (C.M (x r)) (C.X (x r)) = gradient C.F (x r) :=
    (field_equation _ _ (C.hM.2 _ hw).2).mpr (C.fields.2.2 _ hw).1
  have h₁ : deriv h r = -(μ r) *
      ⟪C.X (x r), toEuclideanLin (C.M (x r)) (C.X (x r))⟫ := by
    rw [he, ← inner_gradient_left, ← hx, real_inner_smul_right, inner_neg_left,
      real_inner_comm]
    rcases C.hZ.2 z hz with rfl | rfl <;> ring
  refine ⟨h₁, ?_⟩
  have hi : r ∈ (fun r ↦ z * r) ⁻¹' interior C.I := by rw [← C.oriented_eq hz]; exact hro
  have hm : 0 ≤ μ r := C.hrate.1 _ hi
  rw [h₁]
  apply mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm)
  by_cases hv : C.X (x r) = 0
  · simp [hv]
  · exact (C.metric_pos hw hv).le

/-- Corollary 8.2 (nri:clocks, after eq:obs-energy).
The fundamental theorem of calculus integrates the sign of the derivative
over every closed subinterval of zJ. -/
theorem energy_antitone (hz : z ∈ C.Z) :
    AntitoneOn (fun r ↦ z * C.F (turn C.θ z r)) (oriented C.I z) := by
  let h := fun r ↦ z * C.F (turn C.θ z r)
  intro a ha b hb hab
  have hs := (convex_iff_ordConnected.mp (C.oriented_convex hz)).out ha hb
  have hn : 0 ≤ᵐ[volume.restrict (Icc a b)] (fun t ↦ -deriv h t) := by
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [C.energy_derivative hz] with r hr
    exact fun ht ↦ neg_nonneg.mpr (hr (hs ht)).2
  have hi := intervalIntegral.integral_nonneg_of_ae_restrict hab hn
  rw [intervalIntegral.integral_neg, (C.energy_ac hz a ha b hb hab).integral_deriv_eq_sub] at hi
  exact sub_nonpos.mp (neg_nonneg.mp hi)

#print axioms metric_pos
#print axioms energy_derivative
#print axioms energy_antitone

end DefinableGradient.Observations.Clock
