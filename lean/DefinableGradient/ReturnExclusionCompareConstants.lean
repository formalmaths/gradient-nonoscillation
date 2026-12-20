module

public import DefinableGradient.ReturnExclusionHessBoundaries
public import DefinableGradient.ReturnExclusionRegionDomain
public import DefinableGradient.ReturnExclusionControl
public import DefinableGradient.ReturnExclusionConnection

/-! # Constants of the cap comparison on a retained band -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

variable (B : Sections)
    {k M : ℝ} {W O A : Set (Point (B.C.m + 1))}
    {R : Point (B.C.m + 1) → Mat (B.C.m + 1)} {u : Point (B.C.m + 1) → ℝ}
local notation "ℓ" => (B.C.m + 1)
local notation "V₀" => Icc (3 / 5 : ℝ) (9 / 10)
local notation "κ₀" => kappa B.C
local notation "b₀" => threshold B.C k
local notation "Λ₀" => scale B.C k
local notation "A₀" => factor B.C M
local notation "K₀" => stability B.C M

/-- Proposition 6.8 (prop:return, eq:return-stability).
The stability constant is at least one as required in Setting 5.11. -/
theorem stability_lower (C : Excursions.Data) (hM : C.H ≤ M) : 1 ≤ stability C M := by
  have h₁ := C.bounds.1.trans hM
  have he : 1 ≤ (ell C : ℝ) := by exact_mod_cast (Nat.succ_pos C.m : 1 ≤ ell C)
  have hβ : 0 < (C.β : ℝ) := by exact_mod_cast C.flow.hβ.1
  have h₂ : 0 < M := zero_lt_one.trans_le h₁
  unfold stability
  refine one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr
    (one_le_mul_of_one_le_of_one_le he h₁)) ?_
  exact (le_add_of_nonneg_right (by unfold jet; positivity)).trans
    (le_add_of_nonneg_right (by positivity))

#print axioms stability_lower

/-- Proposition 6.8 (prop:return, eq:return-controls and eq:return-projection).
The coefficient in 5.8 is exactly 3κ and the threshold is the negative
integer power of the single scale in Setting 5.11. -/
theorem comparison_constants :
    B.K₁ = 3 * κ₀ ∧ Λ₀ = max 8 (max B.C.H (max k (max (2 * (B.C.k.val : ℝ)) B.K₁))) ∧
      b₀ = Λ₀ ^ (-16 : ℤ) := by
  have hc : B.K₁ = 3 * κ₀ := by unfold Sections.K₁ kappa; ring
  refine ⟨hc, ?_, ?_⟩
  · rw [hc]; rfl
  · rw [_root_.zpow_neg]
    rfl

#print axioms comparison_constants

end DefinableGradient.Polar.Exclusion
