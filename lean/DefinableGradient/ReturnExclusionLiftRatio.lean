module

public import DefinableGradient.ReturnExclusionLiftData

/-! # The two radial functions on the positive cylinder -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

open Lift.Annulus

/-- Proposition 6.8 (prop:return, eq:return-control-cover and
eq:return-input). Smoothness of the two radial functions on the full
positive cylinder, with the normalization used for the last entry. -/
theorem radial_functions {m : ℕ} {V : Set (Point m)} {g : Point m → ℝ}
    (hg : ContDiffOn ℝ 1 g V) (hp : ∀ b ∈ V, 0 < g b) :
    let X := Lift.cylinder V (Ioi 0)
    ContDiffOn ℝ 1 (quotient g) X ∧ ContDiffOn ℝ 1 (height g) X ∧
    ∀ y ∈ X, height g y = (Real.sqrt (1 + quotient g y ^ 2))⁻¹ * quotient g y := by
  intro X
  have hc : ContDiffOn ℝ 1 (g ∘ Lift.base) X :=
    hg.comp (unpack m 1).contDiff.fst.contDiffOn (fun _ hy ↦ hy.1)
  have ht : ContDiffOn ℝ 1 (@Lift.last m) X :=
    (EuclideanSpace.proj (Fin.last m) : Point (m + 1) →L[ℝ] ℝ).contDiff.contDiffOn
  have hl (y) (hy : y ∈ X) : 0 < Lift.last y ^ 2 + (g (Lift.base y))^2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hp _ hy.1))
  refine ⟨(hc.inv (fun _ h ↦ (hp _ h.1).ne')).mul ht,
    ht.div (((ht.pow 2).add (hc.pow 2)).sqrt (fun y hy ↦ (hl y hy).ne'))
      (fun y hy ↦ (Real.sqrt_pos_of_pos (hl y hy)).ne'), ?_⟩
  intro y hy
  unfold Lift.Annulus.height quotient
  rw [Lift.last_eq_ratio _ _ (hp _ hy.1), Real.rpow_neg (by positivity),
    ← Real.sqrt_eq_rpow, mul_comm]

#print axioms radial_functions

end DefinableGradient.Polar.Exclusion
