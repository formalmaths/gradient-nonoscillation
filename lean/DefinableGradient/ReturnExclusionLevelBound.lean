module

public import DefinableGradient.ReturnExclusionLevelTest
public import DefinableGradient.ReturnExclusionLevelUniform

/-! # Uniform bound on the nonsingular two-variable levels -/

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

/-- Proposition 6.8 (prop:return, eq:return-level-count).
Apply the isolated-point bound on the joint definable level sets.
Use equality with the rows only on the given open set. -/
theorem level_count (hS : AtlasGraph D (singletonCoord ∘ S)) :
    ∃ N : ℕ+, ∀ ν ∈ D.parameters, ∀ h : ℝ, 0 < h → ∀ ξ ∈ D.C.U, ∀ z : Point ℓ, ∀ s a : ℝ, 0 < a →
      ∀ X : Set (ℝ × ℝ), X ⊆ Ioi 0 ×ˢ univ → IsOpen X → ∀ t f : ℝ × ℝ → ℝ,
      ContDiffOn ℝ 1 t X → ContDiffOn ℝ 1 f X → X = rowDomain D S ν h ξ →
      EqOn f (rowValue D S ν h ξ z) X →
      (∀ p ∈ X, t p = S (ν, Lift.pair ξ (p.1 * h), p.2)) →
      {p ∈ X | t p = s ∧ |f p| = a ∧
        LinearMap.det (fderiv ℝ (fun u ↦ (t u, f u)) p).toLinearMap ≠ 0}.encard ≤ N.val := by
  let m := d₀ + 2
  let p := fun x : Point m ↦ rowParameters D (fstCoord d₀ 2 x)
  let u := fun x : Point m ↦ Formula.last d₀ 2 x
  let B := fun x : Point m ↦ {y : Point 2 | (p x).1 ∈ D.parameters ∧
    0 < (p x).2.1 ∧ (p x).2.2.1 ∈ D.C.U ∧
    (y 0, y 1) ∈ rowDomain D S (p x).1 (p x).2.1 (p x).2.2.1 ∧
    S ((p x).1, Lift.pair (p x).2.2.1 (y 0 * (p x).2.1), y 1) = u x 0 ∧
    |rowValue D S (p x).1 (p x).2.1 (p x).2.2.1 (p x).2.2.2 (y 0, y 1)| = u x 1}
  have hd : Test D.C.S (fun w : Point (m + 2) ↦ Formula.last m 2 w ∈ B (fstCoord m 2 w)) := by
    obtain ⟨hw, hb, hh, hx, hz⟩ := row_terms D ((first d₀ 2).lift 2)
    exact level_test D hS (Nat.succ_pos _) hw hb hh hx hz (second m 2 0) (second m 2 1)
      ((second d₀ 2 0).lift 2) ((second d₀ 2 1).lift 2)
  obtain ⟨N, hN⟩ := regular_levels (B := B) hd
  refine ⟨N, ?_⟩
  intro ν hν h hh ξ hξ z s a ha X _ ho t f ht hf hX hrow hlabel
  obtain ⟨x, hx⟩ := rowParameters_surjective D (ν, h, ξ, z)
  apply hN (concatenate x (coords (s, a))) X t f s a ho ht hf ha
  intro y
  simp only [B, p, u, mem_ofPred_eq, fstCoord_concat, last_concat, hx, hν, hh, hξ, true_and, ← hX]
  apply and_congr_right
  intro hy
  rw [hrow hy, hlabel _ hy]
  rfl

#print axioms level_count

end DefinableGradient.Polar.Exclusion
