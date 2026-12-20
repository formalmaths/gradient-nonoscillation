module

public import DefinableGradient.CapDetectDual

/-! # The radial covector in the polar metric -/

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

/-- Lemma 5.18 (nri:detect, eq:sphere-metric). Raising a covector
and applying the metric recovers that covector. -/
theorem raise_id (hy : y ∈ D.O) (p : Point m₀) :
    g₀ (toEuclideanLin G₀⁻¹ p) = p := by
  have hg := ((Comparison.metric_bounds D.C D.L).1 y (D.base.2.2 hy).1).2
  rw [← Rotation.act_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg.det_pos.ne'),
    Rotation.act_one]

/-- Lemma 5.18 (nri:detect, eq:cap-dual). The last component of the
polar metric action is the last component of the vector. -/
theorem last_action (hy : y ∈ D.O) (w : Point m₀) :
    Lift.last (g₀ w) = Lift.last w := by
  conv_lhs => rw [← split_polar w,D.L.metric y (D.base.2.2 hy).1]
  exact Fin.append_right _ (singletonCoord (Lift.last w)).ofLp 0

/-- Lemma 5.18 (nri:detect, eq:cap-dual). The radial direction has
dual norm one and its pairing with W is the t derivative of F. -/
theorem radial (hy : y ∈ D.B) (s : ℝ) :
    (∀ c, fderiv ℝ D.L.a y c = Lift.last c) ∧
    D.dualNorm y (gradient D.L.a y) = 1 ∧
    fderiv ℝ D.L.a y (D.trial y s) = fderiv ℝ (fun x ↦ D.F (x,s)) y e₀ := by
  have ho := (Square.domain D.toComparisonData hy).1
  let π := (EuclideanSpace.proj (Fin.last D.C.m) : Point m₀ →L[ℝ] ℝ)
  have h : D.L.a =ᶠ[𝓝 y] π :=
    (D.base.2.1.eventually_mem ho).mono (fun z hz ↦ D.L.radius _ (D.base.2.2 hz).1)
  have ha (c) : fderiv ℝ D.L.a y c = Lift.last c := by
    rw [h.fderiv_eq,π.hasFDerivAt.fderiv]
    rfl
  have he : gradient D.L.a y = e₀ := by
    apply ext_inner_right ℝ
    intro c
    rw [inner_gradient_left,ha,real_inner_comm _ e₀,EuclideanSpace.inner_single_right]
    simp [Lift.last]
  have hl (p : Point m₀) : Lift.last (toEuclideanLin G₀⁻¹ p) = Lift.last p := by
    rw [← last_action D ho (toEuclideanLin G₀⁻¹ p),raise_id D ho]
  refine ⟨ha,?_,?_⟩
  · rw [ComparisonData.dualNorm,inner_gradient_left,ha,hl,he]
    simp [Lift.last]
  · rw [ha,ComparisonData.trial,hl,← inner_gradient_left,EuclideanSpace.inner_single_right]
    simp [Lift.last]

#print axioms raise_id
#print axioms last_action
#print axioms radial

end DefinableGradient.Bands.Detection
