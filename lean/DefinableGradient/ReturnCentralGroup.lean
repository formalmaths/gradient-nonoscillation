module

public import DefinableGradient.ReturnCentralRoot
public import DefinableGradient.ReturnMeasureOriginal
public import DefinableGradient.CapSeparateOriginal

/-! # The transverse plane and the smallness tests -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.Central
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

open WithLp
variable {m k : ℕ} {P D : Set (Point m × ℝ)} {ρ γ : ℝ}
  {H χ : (Point m × ℝ) × ℝ → ℝ} {e μ : Point m × ℝ → ℝ}
  {E : Set (Point m)} {a : Point m → ℝ} {σ : Point m × ℝ → Point k}
local notation "A₀" => rootDomain P D ρ H e
local notation "T₀" => (Ioo (0 : ℝ) ρ)

/-- Lemma 6.4 (nri:central, eq:central-domain). Regroup R and v in
a single transverse Euclidean two-plane. -/
def regroup (m : ℕ) : (Point m × Point 2) ≃L[ℝ] (Point m × ℝ) × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z ↦ ((z.1,z.2 0),z.2 1)
      invFun := fun z ↦ (z.1.1,toLp 2 ![z.1.2,z.2])
      left_inv := by
        intro z
        refine Prod.ext rfl ?_
        ext i
        fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Lemma 6.4 (nri:central, eq:central-partials). The joint map
consisting of σ and the implicit label. -/
def upsilon (σ : Point m × ℝ → Point k) (χ : (Point m × ℝ) × ℝ → ℝ)
    (z : (Point m × ℝ) × ℝ) : Point (k + 1) :=
  concatenate (σ (z.1.1,z.2)) (singletonCoord (χ z))

/-- Lemma 6.4 (nri:central, eq:central-tests). Both smallness
tests on the domain of the implicit label. -/
def testDomain (a : Point m → ℝ) (μ : Point m × ℝ → ℝ) (γ : ℝ)
    (A : Set ((Point m × ℝ) × ℝ)) (H χ : (Point m × ℝ) × ℝ → ℝ) :=
  {z ∈ A | max (a z.1.1 * μ (z.1.1,z.2)) |deriv (fun r ↦ H ((z.1.1,r),χ z)) z.1.2| ≤
    γ * deriv (fun t ↦ H (z.1,t)) (χ z)}

#print axioms regroup
#print axioms upsilon
#print axioms testDomain

end DefinableGradient.Return.Central
