module

public import DefinableGradient.ReturnExclusionField
public import DefinableGradient.Bands
import Mathlib.Tactic.Linarith

/-! # Proposition 6.8 (prop:return), the constants in the stability estimate -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C)

/-- Proposition 6.8 (prop:return), the dimension ℓ of the polar base. -/
def ell : ℕ := C.m + 1

/-- Proposition 6.8 (prop:return), the lifting constant κ. -/
def kappa : ℝ := 16 * Real.sqrt (C.m + 1 : ℝ)

/-- Proposition 6.8 (prop:return), Λ, where k denotes the sphere error
constant and C.k is the transverse dimension. -/
def scale (k : ℝ) := max 8 (max C.H (max k (max (2 * (C.k.val : ℝ)) (3 * kappa C))))

/-- Proposition 6.8 (prop:return), the threshold b. -/
def threshold (k : ℝ) := ((scale C k) ^ 16)⁻¹

/-- Proposition 6.8 (prop:return), the multiplier A. -/
def factor (M : ℝ) := Real.sqrt M * kappa C

/-- Proposition 6.8 (prop:return), the jet bound in eq:return-stability. -/
def jet : ℝ := (ell C : ℝ) * (4 * (ell C : ℝ) * (400 * (ell C : ℝ)) ^ 2) ^ ell C

/-- Proposition 6.8 (prop:return), the constant 𝔎 of eq:return-stability. -/
def stability (M : ℝ) :=
  Real.sqrt ((ell C : ℝ) * M) *
    (1 + Real.sqrt C.m * jet C + M ^ 4 * kappa C ^ 2 *
      (Real.sqrt ((dim C.m C.k).val * (C.m : ℝ)) + 3 * Real.sqrt (ell C) / (C.β : ℝ)))

/-- Proposition 6.8 (prop:return), ϑ after eq:return-stability. -/
def theta (k M : ℝ) := (8 * (1 + factor C M / threshold C k))⁻¹

/-- Proposition 6.8 (prop:return), τ after eq:return-stability. -/
def tolerance (k M : ℝ) := theta C k M / 4

/-- Proposition 6.8 (prop:return), 𝔩 after eq:return-stability. -/
def slope (k M : ℝ) := 8 * threshold C k * (stability C M + 1) / theta C k M

/-- Proposition 6.8 (prop:return), γ after eq:return-stability. -/
def gamma (k : ℝ) := (4 * kappa C)⁻¹ * threshold C k

#print axioms ell
#print axioms kappa
#print axioms scale
#print axioms threshold
#print axioms factor
#print axioms jet
#print axioms stability
#print axioms theta
#print axioms tolerance
#print axioms slope
#print axioms gamma

end DefinableGradient.Polar.Exclusion

