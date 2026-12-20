module

public import DefinableGradient.ReturnExclusionAtlas
public import DefinableGradient.ReturnExclusionInverseOriginal
public import DefinableGradient.LiftFinishCylinder
public import DefinableGradient.CapSeparateGeometry

/-! # The polar matrix and inverse-label rows -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

variable (D : CapData) (S : AtlasInput D → ℝ)
local notation "ℓ" => (D.C.m + 1)
local notation "κ" => D.C.k.val
variable {ν : Point κ × ℝ} {ξ : Point D.C.m} {h : ℝ} {z : Point ℓ}
local notation "Z₀" => (Set.ofPred (fun p ↦ (ν, p) ∈ D.attained))
local notation "S₀" => (fun p ↦ S (ν, p))


/-- Proposition 6.8 (prop:return, eq:return-row-family).
The matrix P at a polar point, determined by its action on pairs. -/
def rowProject {m : ℕ} (y : Point (m + 1)) : Mat (m + 1) :=
  let t := Lift.Sample.height (m := m)
  let b := Lift.Sample.foot (m := m)
  let A := Lift.last y • b - t.smulRight (Lift.base y)
  toEuclideanLin.symm ((Cover.patchSplit m).symm.toContinuousLinearMap.comp (A.prod t)).toLinearMap

#print axioms rowProject

/-- Proposition 6.8 (prop:return, eq:return-row-family). Coordinate
action of P on the ordered pair of blocks. -/
theorem rowProject_apply {m : ℕ} (y v : Point (m + 1)) :
    toEuclideanLin (rowProject y) v =
      Lift.pair (Lift.last y • Lift.base v - Lift.last v • Lift.base y) (Lift.last v) := by
  unfold rowProject
  rw [LinearEquiv.apply_symm_apply]
  rfl

#print axioms rowProject_apply

/-- Proposition 6.8 (prop:return, eq:return-row-domain). Pull back
the smooth inverse domain along the positive radial coordinate. -/
def rowDomain (ν : Point κ × ℝ) (h : ℝ) (ξ : Point D.C.m) :=
  {p : ℝ × ℝ | 0 < p.1 ∧ (Lift.pair ξ (p.1*h), p.2) ∈
    smoothDomain {q | (ν, q) ∈ D.attained} (fun q ↦ S (ν, q))}

/-- Proposition 6.8 (prop:return, eq:return-row-family). Evaluate a row
covector, represented by its Euclidean coordinates, on the transformed
inverse-label gradient. -/
def rowValue (ν : Point κ × ℝ) (h : ℝ) (ξ : Point D.C.m) (z : Point ℓ) (p : ℝ × ℝ) :=
  let y := Lift.pair ξ (p.1 * h)
  (-(p.1 * h)) * ⟪z, toEuclideanLin (rowProject y) (toEuclideanLin (D.L.gbar y)⁻¹
    (gradient (fun w ↦ S (ν, w, p.2)) y))⟫

#print axioms rowDomain
#print axioms rowValue

end DefinableGradient.Polar.Exclusion
