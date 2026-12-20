module

public import DefinableGradient.ReturnExclusionLevelLocal

/-! # Counting simultaneous regular crossings -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

/-- Proposition 6.8 (prop:return, eq:return-level-count).
Uniform finiteness for the isolated points in the two real variables.
The derivative is taken on the original open domain. The set being
counted is a subset of the isolated fiber furnished by the inverse
function theorem. -/
theorem regular_levels {m : ℕ} {𝓢 : OMinimal} {B : Point m → Set (Point 2)}
    (hd : Test 𝓢 (fun z : Point (m + 2) ↦ Formula.last m 2 z ∈ B (fstCoord m 2 z))) :
    ∃ N : ℕ+, ∀ x : Point m, ∀ (D : Set (ℝ × ℝ)) (t f : ℝ × ℝ → ℝ) (s a : ℝ),
      IsOpen D → ContDiffOn ℝ 1 t D → ContDiffOn ℝ 1 f D → 0 < a →
      (∀ z : Point 2, z ∈ B x ↔ (z 0, z 1) ∈ D ∧ t (z 0, z 1) = s ∧ |f (z 0, z 1)| = a) →
      {p ∈ D | t p = s ∧ |f p| = a ∧
        LinearMap.det (fderiv ℝ (fun u ↦ (t u, f u)) p).toLinearMap ≠ 0}.encard ≤ N.val := by
  obtain ⟨N, hN⟩ := point_uniform (B := B) (by decide) hd
  refine ⟨N, ?_⟩
  intro x D t f s a ho ht hf ha he
  let read := fun z : Point 2 ↦ (z 0, z 1)
  have hi : Function.Injective read := by
    intro u v h
    ext i
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  have hc : Continuous read :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hl : Function.LeftInverse read Return.coords := fun _ ↦ rfl
  refine le_trans (Set.encard_le_encard_of_injOn ?_ hl.injective.injOn) (hN x)
  rintro p ⟨hp, hs, hf', hdet⟩
  refine ⟨(he _).mpr ⟨hp, hs, hf'⟩, ?_⟩
  have hiso := isolated_level ho ht hf ha hp hs hf' hdet
  have hlim : Tendsto read (𝓝 (Return.coords p)) (𝓝 p) := hc.continuousAt
  filter_upwards [hlim.eventually hiso] with u hu
  intro h
  exact hi (hu ((he _).mp h).2.1 ((he _).mp h).2.2)

#print axioms regular_levels

end DefinableGradient.Polar.Exclusion
