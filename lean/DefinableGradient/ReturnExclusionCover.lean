module

public import DefinableGradient.ReturnExclusionCounts

/-! # Choice of a common cap radius with both counts -/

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

/-- Proposition 6.8 (prop:return, eq:return-radius). Use the two counts
on the same atlas and choose the radius only afterwards. Both measure
estimates and the angular cover use this one radius. -/
theorem counts_and_cover (hS : AtlasGraph D (singletonCoord ∘ S))
    (n : ℕ+) {k M : ℝ} (hM : D.C.H ≤ M) :
    let γ := gamma D.C k
    let b := threshold D.C k
    let τ := tolerance D.C k M
    let l := slope D.C k M
    ∃ N : ℕ+, (∀ ν ∈ D.parameters, (∀ π ∈ rootParameters D.C, ∀ E s : ℝ,
      (iso {R ∈ radialDomain D S ν π E | S (ν, rootPoint D.C π R, E) = s}).encard ≤ N.val) ∧
      (∀ h : ℝ, 0 < h → ∀ ξ ∈ D.C.U, ∀ z : Point ℓ, ∀ s a : ℝ, a ∈ Ioo b (2 * b) →
      ∀ X : Set (ℝ × ℝ), X ⊆ Ioi 0 ×ˢ univ → IsOpen X → ∀ t f : ℝ × ℝ → ℝ,
      ContDiffOn ℝ 1 t X → ContDiffOn ℝ 1 f X → X = rowDomain D S ν h ξ →
      EqOn f (rowValue D S ν h ξ z) X →
      (∀ p ∈ X, t p = S (ν, Lift.pair ξ (p.1 * h), p.2)) →
      {p ∈ X | t p = s ∧ |f p| = a ∧
        LinearMap.det (fderiv ℝ (fun u ↦ (t u, f u)) p).toLinearMap ≠ 0}.encard ≤ N.val)) ∧
    ∃ ρ ∈ Ioo (0 : ℝ) (1 / 25), ∃ S : Set (Point D.C.k × ℝ),
      S.Finite ∧ S.Nonempty ∧ S ⊆ D.parameters ∧ (∀ ν ∈ S, ν.2 = ρ) ∧
      (128 * (n.val : ℝ) + N.val) * ρ / γ < 1 / 25 ∧
      2 * (D.C.m + 1 : ℝ) * n.val * (l + 4 * N.val / τ) * ρ / b < 1 / 25 ∧
      {z : Point D.C.k | ‖z‖ = 1} = ⋃ ν ∈ S, D.capAt (ν.1, ν.2 / 4) := by
  have hb := (threshold_mem D.C k).1
  obtain ⟨N, hN⟩ := simultaneous_counts D hS hb
  obtain ⟨_, _, ht, hl⟩ := stability_positive D.C k hM
  exact ⟨N, hN, radius_selection D n N (gamma_bounds D.C k).1.1 hb ht hl⟩

#print axioms counts_and_cover

end DefinableGradient.Polar.Exclusion
