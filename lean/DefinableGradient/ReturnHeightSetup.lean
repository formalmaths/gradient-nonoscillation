module

public import DefinableGradient.ReturnCentralGroup

/-! # One height for all comparison rows -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.Height
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

open WithLp
variable (C : Width) {q : ℕ} (W : Set (Point C.m)) (b τ l ρ : ℝ)
  (φ : (Point C.m × ℝ) × ℝ → Point q)

/-- Lemma 6.6 (nri:height), the closed interval of radial parameters. -/
def radialRange := Icc (3 / 5 : ℝ) (9 / 10)

/-- Lemma 6.6 (nri:height), the scaled physical coordinates. -/
def physical (x : Point C.m × ℝ) := (x.1, x.2 * C.a x.1)

/-- Lemma 6.6 (nri:height), the inverse product metric on covectors. -/
def dual (ξ : Point C.m) (w : Point (C.m + 1)) :=
  Real.sqrt ⟪w,toEuclideanLin (diskDiag (C.g ξ)⁻¹ (1 : Mat 1)) w⟫

/-- Lemma 6.6 (nri:height), one component of the pulled-back map. -/
def row (i : Fin q) (ξ : Point C.m) (v s : ℝ) := φ (physical C (ξ,v),s) i

/-- Lemma 6.6 (nri:height, eq:height-regular). Tests in the same
coordinates as DefHeight. -/
def regular (i : Fin q) := {z : (Point C.m × ℝ) × ℝ |
  z.1.1 ∈ W ∧ z.1.2 ∈ radialRange ∧ z.2 ∈ Ioo 0 ρ ∧
  l ≤ |deriv (row C φ i z.1.1 z.1.2) z.2| ∧
  z.1.2 * C.a z.1.1 * dual C z.1.1 (heightGradient (fun x ↦ φ x i) (physical C z.1) z.2) ≤
    τ * |deriv (row C φ i z.1.1 z.1.2) z.2|}

/-- Lemma 6.6 (nri:height, eq:height-retain). The two scalar tests
used to retain a height. -/
def retained (i : Fin q) := {z : (Point C.m × ℝ) × ℝ |
  z.1.1 ∈ W ∧ z.1.2 ∈ radialRange ∧ z.2 ∈ Ioo 0 ρ ∧
  |row C φ i z.1.1 z.1.2 z.2| ∈ Ioo b (2*b) ∧
  l ≤ |deriv (row C φ i z.1.1 z.1.2) z.2| ∧
  4 * |deriv (fun r ↦ row C φ i z.1.1 r z.2) z.1.2| ≤
    τ * |deriv (row C φ i z.1.1 z.1.2) z.2|}

/-- Lemma 6.6 (nri:height, eq:height-projection). The projected failures. -/
def failures (i : Fin q) := {ξ ∈ W | ∃ v ∈ radialRange, ∃ s ∈ Ioo 0 ρ,
  ((ξ,v),s) ∈ retained C W b τ l ρ φ i ∧ ((ξ,v),s) ∉ regular C W τ l ρ φ i}

/-- Lemma 6.6 (nri:height, eq:height-bad). Bad radii at a fixed base. -/
def badRadii (ξ : Point C.m) := {v ∈ radialRange | ∀ a ∈ Ioo b (2*b), ∃ i, ∃ s ∈ Ioo 0 ρ,
  |row C φ i ξ v s| = a ∧ ((ξ,v),s) ∉ regular C W τ l ρ φ i}

/-- Lemma 6.6 (nri:height, eq:height-domain). Domain of the area estimate. -/
def discarded (i : Fin q) (ξ : Point C.m) := {z : ℝ × ℝ |
  z.1 ∈ radialRange ∧ z.2 ∈ Ioo 0 ρ ∧ |row C φ i ξ z.1 z.2| ∈ Ioo b (2*b) ∧
    ((ξ,z.1),z.2) ∉ retained C W b τ l ρ φ i}

/-- Lemma 6.6 (nri:height, eq:height-image). The corresponding height image. -/
def heightImage (i : Fin q) (ξ : Point C.m) :=
  (fun z ↦ (z.1, |row C φ i ξ z.1 z.2|)) '' discarded C W b τ l ρ φ i ξ

#print axioms radialRange
#print axioms physical
#print axioms dual
#print axioms row
#print axioms regular
#print axioms retained
#print axioms failures
#print axioms badRadii
#print axioms discarded
#print axioms heightImage

end DefinableGradient.Return.Height
