module

public import DefinableGradient.ReturnExclusionWitnessContacts
public import DefinableGradient.ReturnExclusionRootCenter
public import DefinableGradient.ReturnExclusionTests
public import DefinableGradient.ScalarVelocity

/-! # Witness tests for the two directed contacts -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Return

open Bands Levels.Choice Levels.EnergyBands ScalarCounts
local notation "𝔸" => Icc (1 / 2 : ℝ) 1
local notation "𝕍" => Icc (3 / 5 : ℝ) (9 / 10)
variable (D : CapData)
local notation "μ" => (D.C.m + 1)
local notation "κ" => D.C.k.val

/-- Proposition 6.8 (prop:return, nri:witness). The signs of
the outgoing and incoming tests, indexed from zero. -/
def orientation (i : Fin 2) : ℝ := if i = 0 then 1 else -1

/-- Proposition 6.8 (prop:return, nri:witness). Derivative of the
normalized radius in the direction of the projected velocity. -/
def witnessRate (a : Point D.C.m → ℝ) (y : Point μ) (z : Point κ) :=
  fderiv ℝ (Lift.Annulus.quotient a) y (D.L.Y (y,z))

/-- Proposition 6.8 (prop:return, nri:witness). Preserve all
conditions on the actual direction, including all graph signs. -/
def witness (ν : Point D.C.k × ℝ) (W₈ : Set (Point D.C.m)) (O : Set (Point μ))
    (a : Point D.C.m → ℝ) (g : Point D.C.m × ℝ → Point D.C.m × ℝ)
    (E : Fin 2 → Point D.C.m → ℝ) (𝒢 : Set (Point μ → ℝ))
    (i : Fin 2) (σ : 𝒢 → SignValue) :=
  {p ∈ W₈ ×ˢ 𝕍 | ∃ y ∈ O, ∃ z ∈ D.capAt ν ∩ D.dirs y,
    y = Lift.pair p.1 (p.2 * a p.1) ∧ 0 < orientation i * witnessRate D a y z ∧
      ‖D.L.Z (y,z)‖ ≤ |witnessRate D a y z| ∧
      orientation i * (D.L.f (y,z) - E i (g p).1) < 0 ∧
      ∀ G : 𝒢, Real.sign (D.L.f (y,z) - G.val y) = (σ G).val}

/-- Proposition 6.8 (prop:return, eq:return-signs). The vector
of all physical energy signs at a given time. -/
def actualSigns (𝒢 : Set (Point μ → ℝ)) (t : ℝ) : 𝒢 → SignValue :=
  fun G ↦ ⟨Real.sign (D.C.energy t - G.val (D.C.Q t)),Real.sign_apply_eq _⟩

#print axioms orientation
#print axioms witnessRate
#print axioms witness
#print axioms actualSigns

variable {ν : Point D.C.k × ℝ} {W₆ W₈ W₉ : Set (Point D.C.m)}
    {O : Set (Point (D.C.m + 1))} {a : Point D.C.m → ℝ}
    {g : Point D.C.m × ℝ → Point D.C.m × ℝ}
    {E : Fin 2 → Point D.C.m → ℝ} {𝒢 : Set (Point (D.C.m + 1) → ℝ)}

/-- Proposition 6.8 (prop:return, nri:witness). Finite family of
tests indexed by a leg and a complete sign vector. -/
theorem witness_finite (hG : 𝒢.Finite) :
    (range (fun p : Fin 2 × (𝒢 → SignValue) ↦ witness D ν W₈ O a g E 𝒢 p.1 p.2)).Finite := by
  let : Finite 𝒢 := hG.to_subtype
  let : Finite SignValue := finite_sign
  exact finite_range _

#print axioms witness_finite


end DefinableGradient.Polar.Exclusion
