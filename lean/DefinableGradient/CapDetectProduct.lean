module

public import DefinableGradient.CapDetectTrial

/-! # The two base product rules for the comparison row -/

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

/-- Lemma 5.18 (nri:detect, eq:cap-row-differentiation).
The two terms in the ordinary product rule combine to give
the covariant product rule for H_j W. -/
theorem row_derivative (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius) :
    DifferentiableAt ℝ R₁ y ∧ ∀ z, fderiv ℝ R₁ y z =
      ∇H w₀ z + ⟪u₀,toEuclideanLin h₀ z⟫ := by
  have hR := (D.regularity.2.2.2.2.2.contDiffAt
    (D.regularity.2.1.mem_nhds (D.regularity.2.2.2.1 hy))).differentiableAt one_ne_zero
  let π := (EuclideanSpace.proj j : Point m₀ →L[ℝ] ℝ)
  have h := chartAction.hasFDerivAt.comp y hR.hasFDerivAt
  have hc := π.hasFDerivAt.comp y (Freezing.evaluation h w₀)
  have hp := π.hasFDerivAt.comp y (h.clm_apply (trial_diff D
    (Square.domain D.toComparisonData hy).1 hs).hasFDerivAt)
  refine ⟨hp.differentiableAt,fun z ↦ ?_⟩
  have he : fderiv ℝ R₁ y z = Hj (fderiv ℝ W₁ y z) +
      fderiv ℝ (fun x ↦ Lift.row D.R j x w₀) y z := by
    unfold Lift.row
    change fderiv ℝ (fun x ↦ π (chartAction (D.R x) (D.trial x s))) y z =
      _ + fderiv ℝ (fun x ↦ π (chartAction (D.R x) w₀)) y z
    simp only [Function.comp_def] at hp hc
    rw [hp.fderiv,hc.fderiv]
    rfl
  rw [he,dualRow,← covariant_trial D hy hs]
  ring

/-- Lemma 5.18 (nri:detect, eq:cap-row-shift).
The label slope is differentiable in the base. -/
theorem slope_diff (hy : y ∈ D.O) (hs : s ∈ Ioo 0 D.radius) :
    DifferentiableAt ℝ γ₁ y := by
  have hd := ((label_smooth D hy hs).fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero
  have hh : DifferentiableAt ℝ (fun x ↦ fderiv ℝ D.F (x,s) (0,1)) y :=
    (hd.comp y (differentiableAt_id.prodMk (differentiableAt_const s))).clm_apply
      (differentiableAt_const (0,1))
  exact hh.congr_of_eventuallyEq ((D.base.2.1.eventually_mem hy).mono fun x hx ↦
    (Levels.EnergyBands.vertical ((label_smooth D hx hs).differentiableAt (by norm_num))).symm)

/-- Lemma 5.18 (nri:detect, eq:cap-row-shift).
Differentiate the identity a H_j W = γ φ_j in base direction z. -/
theorem base_product (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius) (z : Point m₀) :
    t₀ * fderiv ℝ R₁ y z + Hj w₀ * fderiv ℝ D.L.a y z =
      γ₀ * fderiv ℝ φ₁ y z + ζ₀ * fderiv ℝ γ₁ y z := by
  have ho := (Square.domain D.toComparisonData hy).1
  have ha := (((Comparison.radius_data D.C D.L).1.mono
    (show D.O ⊆ D.C.polarDomain from fun _ h ↦ (D.base.2.2 h).1)).contDiffAt
      (D.base.2.1.mem_nhds ho)).differentiableAt (by norm_num)
  have hγ := slope_diff D ho hs
  have hp := ha.hasFDerivAt.mul (row_derivative D (j := j) hy hs).1.hasFDerivAt
  have hn : γ₁ y ≠ 0 := (D.derivatives y ho s hs).2.1.ne'
  have hφ : DifferentiableAt ℝ φ₁ y :=
    by
      change DifferentiableAt ℝ ((D.L.a * R₁) / γ₁) y
      rw [div_eq_mul_inv]
      exact hp.differentiableAt.mul (DifferentiableAt.inv (h := γ₁) hγ hn)
  have he : D.L.a * R₁ =ᶠ[𝓝 y] γ₁ * φ₁ := by
    filter_upwards [D.base.2.1.eventually_mem ho] with x hx
    exact (mul_div_cancel₀ _ (D.derivatives x hx s hs).2.1.ne').symm
  exact DFunLike.congr_fun (hp.unique
    ((hγ.hasFDerivAt.mul hφ.hasFDerivAt).congr_of_eventuallyEq he)) z

#print axioms row_derivative
#print axioms slope_diff
#print axioms base_product

end DefinableGradient.Bands.Detection
