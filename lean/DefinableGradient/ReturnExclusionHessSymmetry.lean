module

public import DefinableGradient.ReturnExclusionHessConnection

/-! # Symmetry of the metric derivative and the covariant Hessian coordinates -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion.Hess
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Bands WithLp InnerProductSpace
variable (D : Band) {y : Point (D.C.m + 1)} {s : ℝ}
local notation "m₀" => D.C.m + 1
local notation "Γ₀" => Lift.correction D.L.gbar y
local notation "F₀" => (fun x ↦ D.F (x, s))
local notation "h₀" => hessian D.L.gbar (fun x ↦ D.F (x, s)) y
local notation "dg" => fderiv ℝ D.L.gbar y

/-- Proposition 6.8 (prop:return, eq:return-hessian).
Differentiating metric symmetry in a constant direction. -/
theorem derivative_symm (hy : y ∈ D.O) (w c ξ : Point m₀) :
    ⟪w, toEuclideanLin (dg ξ) c⟫ = ⟪c, toEuclideanLin (dg ξ) w⟫ := by
  have ho := D.base.2.1.mem_nhds hy
  have hd := (((Comparison.metric_smooth D.C D.L).mono
    (show D.O ⊆ D.C.polarDomain from fun _ h ↦ (D.base.2.2 h).1)).contDiffAt ho).differentiableAt
    (by norm_num)
  have hc (u z : Point m₀) := (innerSL ℝ u).hasFDerivAt.comp y
    (Freezing.evaluation (chartAction.hasFDerivAt.comp y hd.hasFDerivAt) z)
  have hh := (hc w c).unique ((hc c w).congr_of_eventuallyEq (by
    filter_upwards [ho] with x hx
    have ht := ((Comparison.metric_bounds D.C D.L).1 x (D.base.2.2 hx).1).1
    have h := DiskMetric.pair_transpose (D.L.gbar x) w c
    rw [← ht, real_inner_comm c _] at h
    exact h))
  exact DFunLike.congr_fun hh ξ

/-- Proposition 6.8 (prop:return, eq:return-hessian).
The base slice is C² at every point of the cylinder. -/
theorem slice_smooth (hy : y ∈ D.O) (hs : s ∈ Ioo 0 D.radius) :
    ContDiffAt ℝ 2 F₀ y :=
  (D.regular.1.contDiffAt ((D.base.2.1.prod isOpen_Ioo).mem_nhds
    (show (y, s) ∈ D.O ×ˢ Ioo 0 D.radius from ⟨hy, hs⟩))).comp y
      (contDiffAt_id.prodMk contDiffAt_const)

/-- Proposition 6.8 (prop:return, eq:return-hessian).
Read off a coordinate of the covariant Hessian in Setting 5.17. -/
theorem entry (hy : y ∈ D.O) (hs : s ∈ Ioo 0 D.radius) (i k : Fin m₀) :
    let a : Point m₀ := EuclideanSpace.single i 1
    let b : Point m₀ := EuclideanSpace.single k 1
    ⟪a, toEuclideanLin h₀ b⟫ = fderiv ℝ (fderiv ℝ F₀) y a b - fderiv ℝ F₀ y (Γ₀ a b) := by
  intro a b
  have h : ⟪a, toEuclideanLin h₀ b⟫ = h₀ i k := by
    rw [show a = EuclideanSpace.single i (1 : ℝ) from rfl, EuclideanSpace.inner_single_left]
    simp [b, EuclideanSpace.single, Matrix.mulVec, dotProduct]
  have hd := ((slice_smooth D hy hs).fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero
  have he := hd.hasFDerivAt.clm_apply (hasFDerivAt_const b y)
  simp only [ContinuousLinearMap.comp_zero, zero_add] at he
  rw [h]
  change fderiv ℝ (fun z ↦ fderiv ℝ F₀ z b) y a - _ = _
  rw [he.fderiv]
  rfl

#print axioms derivative_symm
#print axioms slice_smooth
#print axioms entry

end DefinableGradient.Polar.Exclusion.Hess
