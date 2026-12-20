module

public import DefinableGradient.ReturnExclusionCompareConstants

/-! # The comparison setting for the final sign test -/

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

/-- Proposition 6.8 (prop:return, eq:return-projection and eq:return-forbidden).
Instantiate Setting 5.11 on the selected band. Use the *same* rows,
test decisions and region. The bounds from the controls are enlarged
from 3κ to Λ only as in the paper. -/
def comparisonBand (hk : B.C.H ≤ k) (hM : B.C.H ≤ M)
    (hW : W ∈ B.C.polarFamily) (hw : IsOpen W) (hs : W ⊆ B.O)
    (hdec : ∀ T ∈ B.tests, W ⊆ T ∨ W ∩ T = ∅)
    (hO : O ⊆ W) (ho : IsOpen O) (hu : ContDiffOn ℝ 1 u O)
    (hA : A ⊆ O) (ha : MapsTo u A V₀) (hr : ContDiffOn ℝ 1 R O)
    (hdet : ∀ y ∈ A, (R y).det ≠ 0) (hbound : ∀ y ∈ A, ‖R y‖ ≤ κ₀)
    (herror : ∀ t ∈ sphere B.C, t.1 ∈ W →
      let s := Lift.last t.1
      let b := Lift.base t.1
      let χ := ‖t.1‖ ^ ((B.C.β : ℝ) - 1)
      ‖B.L.ePar t‖ + ‖B.L.ePerp t‖ ≤
        k * s * (‖fderiv ℝ B.C.N b (B.L.b t)‖ + χ * ‖B.L.Y t‖) +
          k * (χ + ‖fderiv ℝ B.C.N b‖) * ‖B.L.p t‖)
    (hcontrol : ∀ y ∈ A, ∀ s ∈ Ioo 0 B.radius, ∀ v : Point ℓ,
      let t := B.L.a y
      let l := ‖toEuclideanLin (R y) v‖
      let K := 3 * κ₀
      t * B.Γ y s v ≤ min (b₀ * ‖v‖) (K * l) ∧ t * |fderiv ℝ u y v| ≤ K * l ∧
      ∀ z ∈ B.cap ∩ B.dirs y, B.L.f (y, z) = B.F (y, s) →
        let c := ‖B.L.p (y, z)‖ + ‖B.P (y, s)‖
        t * ‖B.vec y z - B.V (y, s)‖ ≤ K * b₀ * c ∧
        t * |⟪B.vec y z - B.V (y, s), toEuclideanLin (B.L.gbar y) v⟫| ≤ K * c * l)
    (hrow : ∀ y ∈ A, ∀ i, ∀ v w : Point ℓ, ⟪w, toEuclideanLin (B.L.gbar y) w⟫ ≤ 1 →
      |Lift.row R i y w| ≤ A₀ ∧
      |B.L.a y * dualRow B.L.gbar R i y v w + Lift.last v * Lift.row R i y w| ≤
        K₀ * sSup (range (fun j ↦ |Lift.row R j y v|))) :
    ComparisonData := by
  have hscale := (scale_bounds B.C k).2.2.2.2
  have hκ := (factor_bounds B.C hM).1
  have hb := (threshold_mem B.C k).1
  obtain ⟨_, hΛ, hb'⟩ := comparison_constants B (k := k)
  refine { toSections := B
           κ := k
           Λ := Λ₀
           b := b₀
           constants := ⟨B.C.bounds.1.trans hk, hΛ, hb'⟩
           W := W
           restriction := ⟨hW, hw, hs, hdec⟩
           U := O
           u := u
           B := A
           R := R
           regularity := ⟨hO, ho, hu, hA, ha, hr⟩
           bounds := ?_
           field_bound := fun y hy z hz ↦ herror (y, z) hz.2 (hO (hA hy))
           pair_bound := ?_
           A := A₀
           K := K₀
           lower := ⟨(factor_bounds B.C hM).2, stability_lower B.C hM⟩
           stable := hrow }
  · intro y hy s ht v
    obtain ⟨hg, hu', _⟩ := hcontrol y hy s ht v
    have hh := mul_le_mul_of_nonneg_right hscale (norm_nonneg (toEuclideanLin (R y) v))
    exact ⟨hdet y hy, (hbound y hy).trans (by linarith), hu'.trans hh,
      hg.trans (min_le_min le_rfl hh)⟩
  · intro y hy s ht z hz v he
    obtain ⟨h₁, h₂⟩ := (hcontrol y hy s ht v).2.2 z hz he
    have hp := add_nonneg (norm_nonneg (B.L.p (y, z))) (norm_nonneg (B.P (y, s)))
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hscale hb.le) hp),
      h₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hscale hp)
        (norm_nonneg _))⟩

#print axioms comparisonBand

end DefinableGradient.Polar.Exclusion
