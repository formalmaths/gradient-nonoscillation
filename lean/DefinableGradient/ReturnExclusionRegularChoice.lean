module

public import DefinableGradient.ReturnExclusionRegularSet

/-! # A single regular height for the middle band -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

open Return WidthVisits
variable (D : CapData) {S : AtlasInput D → ℝ}
local notation "ℓ" => (D.C.m + 1)
local notation "𝕍" => (Icc (3 / 5 : ℝ) (9 / 10))
variable {ν : Point D.C.k × ℝ} {a : Point D.C.m → ℝ}
    {U W : Set (Point D.C.m)} {O : Set (Point (D.C.m + 1))}
    {R : Point (D.C.m + 1) → Mat (D.C.m + 1)} {E : Point D.C.m → Mat (D.C.m + 1)}
    {n : ℕ+} {r : ℕ} {F : Fin r → Point (D.C.m + 1) × ℝ → ℝ} {τ l : ℝ}

/-- Proposition 6.8 (prop:return, eq:return-height). Choose the middle
band and label from eq:return-middle, and use the retained radius to
choose a height with no bad occurrence. The two energy comparisons
are strict and the derivative tests hold at every occurrence. -/
theorem regular_height {ξ : Point D.C.m} {v b ρ f₁ f₂ E₁ E₂ : ℝ} {y : Point ℓ}
    (hy : y ∈ D.C.polarDomain) (he : y = Lift.pair ξ (v * a ξ))
    (hv : v ∈ 𝕍)
    (hb : v ∉ Regular.bad a D.L.gbar
      (fun j ↦ workRow D.L.a D.L.gbar R (F j)) b τ l ρ ξ)
    (hf₁ : f₁ < E₁) (hf₂ : E₂ < f₂)
    (hm : ∃ j, ∃ s ∈ Ioo 0 ρ, E₁ < F j (y, s) ∧ F j (y, s) < E₂ ∧
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ |workRow D.L.a D.L.gbar R (F j) i y s|) < b) :
    let φ := fun j ↦ workRow D.L.a D.L.gbar R (F j)
    ∃ j, ∃ σ ∈ Ioo 0 ρ, ∃ c ∈ Ioo b (2 * b),
      f₁ < F j (y, σ) ∧ F j (y, σ) < f₂ ∧
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |φ j i y σ|) < b ∧
      ∀ s ∈ Ioo 0 ρ, ∀ i, |φ j i y s| = c →
        let w := gradient (fun u ↦ φ j i u s) y
        l ≤ |deriv (φ j i y) s| ∧
        D.L.a y * Real.sqrt ⟪w, toEuclideanLin (D.L.gbar y)⁻¹ w⟫ ≤
          τ * |deriv (φ j i y) s| := by
  intro φ
  obtain ⟨j, σ, hσ, h₁, h₂, hmax⟩ := hm
  unfold Regular.bad at hb
  rw [mem_ofPred_eq, and_iff_right hv] at hb
  obtain ⟨c, hc⟩ := not_forall.mp hb
  obtain ⟨hc, hn⟩ := not_imp.mp hc
  refine ⟨j, σ, hσ, c, hc, hf₁.trans h₁, h₂.trans hf₂, hmax, ?_⟩
  intro s hs i hi w
  have ha : D.L.a y = v * a ξ := by
    rw [D.L.radius _ hy, he]
    exact (Lift.Annulus.projections ξ (v * a ξ)).2
  rw [ha]
  constructor
  · apply le_of_not_gt
    intro ht
    apply hn
    rw [← he]
    exact ⟨j, i, s, hs, hi, Or.inl ht⟩
  · apply le_of_not_gt
    intro ht
    apply hn
    rw [← he]
    exact ⟨j, i, s, hs, hi, Or.inr ht⟩

#print axioms regular_height

end DefinableGradient.Polar.Exclusion
