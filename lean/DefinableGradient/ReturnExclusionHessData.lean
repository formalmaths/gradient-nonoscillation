module

public import DefinableGradient.ReturnExclusionHessMixedNu

/-! # The Hessian and mixed derivatives before choosing the sections -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

namespace Hess
variable (D : Band)

/-- Proposition 6.8 (prop:return), the tangent norm. -/
def tangentNorm (y v : Point (D.C.m + 1)) := Real.sqrt ⟪v, Matrix.toEuclideanLin (D.L.gbar y) v⟫

/-- Proposition 6.8 (prop:return), the norm on covectors. -/
def dualNorm (y w : Point (D.C.m + 1)) := Real.sqrt ⟪w, Matrix.toEuclideanLin (D.L.gbar y)⁻¹ w⟫

/-- Proposition 6.8 (prop:return), tensor in eq:return-hessian. -/
def tensor (y : Point (D.C.m + 1)) (s : ℝ) : Mat (D.C.m + 1) :=
  let t := Lift.last y
  let f := fun z ↦ D.F (z, s)
  let d := fderiv ℝ f y (EuclideanSpace.single (Fin.last D.C.m) 1)
  t ^ 2 • hessian D.L.gbar f y - (t * d) • D.L.gbar y

/-- Proposition 6.8 (prop:return), the scaled mixed covector. -/
def mixed (y : Point (D.C.m + 1)) (s : ℝ) :=
  Lift.last y • gradient (fun z ↦ deriv (fun r ↦ D.F (z, r)) s) y

/-- Proposition 6.8 (prop:return), subtract the second label derivative. -/
def theta (y : Point (D.C.m + 1)) (s : ℝ) (v : Point (D.C.m + 1)) :=
  ⟪mixed D y s, v⟫ - deriv (deriv (fun r ↦ D.F (y, r))) s

/-- Proposition 6.8 (prop:return), radius of the tangent tests. -/
def bound (A b : ℝ) := 1 + A / b

/-- Proposition 6.8 (prop:return), the two signs for the test in eq:return-positive. -/
def signSet (Y ε : ℝ) (y : Point (D.C.m + 1)) :=
  {s ∈ Ioo 0 D.radius | ∃ v, tangentNorm D y v < Y ∧ 0 < ε * theta D y s v ∧
    dualNorm D y (Cap.residual (tensor D y s) (mixed D y s) v) <
      (8 * Y)⁻¹ * |theta D y s v|}

#print axioms tangentNorm
#print axioms dualNorm
#print axioms tensor
#print axioms mixed
#print axioms theta
#print axioms bound
#print axioms signSet

end Hess

end DefinableGradient.Polar.Exclusion
