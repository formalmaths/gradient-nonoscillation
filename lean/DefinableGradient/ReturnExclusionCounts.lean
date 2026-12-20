module

public import DefinableGradient.ReturnExclusionLevelBound
public import DefinableGradient.ReturnExclusionRadialBound
public import DefinableGradient.ReturnExclusionFieldConstantsRadius

/-! # The common multiplicity before cap selection -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

variable (D : CapData) {S : AtlasInput D → ℝ}
local notation "m₀" => D.C.m
local notation "ℓ" => (D.C.m + 1)
local notation "κ" => D.C.k.val
local notation "d₀" => ((κ + 1 + 1) + (m₀ + ℓ))
open Return

/-- Proposition 6.8 (prop:return, eq:return-radial-count,
eq:return-level-count). Fix one integer for both counts before choosing
the common radius. The level restriction b < λ < 2b is retained. -/
theorem simultaneous_counts (hS : AtlasGraph D (singletonCoord ∘ S)) {b : ℝ} (hb : 0 < b) :
    ∃ N : ℕ+, ∀ ν ∈ D.parameters, (∀ π ∈ rootParameters D.C, ∀ E s : ℝ,
      (iso {R ∈ radialDomain D S ν π E | S (ν, rootPoint D.C π R, E) = s}).encard ≤ N.val) ∧
      (∀ h : ℝ, 0 < h → ∀ ξ ∈ D.C.U, ∀ z : Point ℓ, ∀ s a : ℝ, a ∈ Ioo b (2 * b) →
      ∀ X : Set (ℝ × ℝ), X ⊆ Ioi 0 ×ˢ univ → IsOpen X → ∀ t f : ℝ × ℝ → ℝ,
      ContDiffOn ℝ 1 t X → ContDiffOn ℝ 1 f X → X = rowDomain D S ν h ξ →
      EqOn f (rowValue D S ν h ξ z) X →
      (∀ p ∈ X, t p = S (ν, Lift.pair ξ (p.1 * h), p.2)) →
      {p ∈ X | t p = s ∧ |f p| = a ∧
        LinearMap.det (fderiv ℝ (fun u ↦ (t u, f u)) p).toLinearMap ≠ 0}.encard ≤ N.val) := by
  obtain ⟨n, hn⟩ := radial_count D hS
  obtain ⟨m, hm⟩ := level_count D hS
  let N : ℕ+ := max n m
  have h₁ : (n.val : ℕ∞) ≤ N.val := Nat.cast_le.mpr (show n ≤ N from le_max_left _ _)
  have h₂ : (m.val : ℕ∞) ≤ N.val := Nat.cast_le.mpr (show m ≤ N from le_max_right _ _)
  refine ⟨N, fun ν hν ↦ ⟨fun π hπ E s ↦ (hn ν hν π hπ E s).trans h₁, ?_⟩⟩
  intro h hh ξ hξ z s a ha X hx ho t f ht hf hd he hu
  exact (hm ν hν h hh ξ hξ z s a (hb.trans ha.1) X hx ho t f ht hf hd he hu).trans h₂

#print axioms simultaneous_counts

end DefinableGradient.Polar.Exclusion
