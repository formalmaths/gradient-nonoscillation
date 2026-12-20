module

public import DefinableGradient.ReturnExclusionCompareBand

/-! # The positive frontier and the strict tolerance condition -/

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

/-- Proposition 6.8 (prop:return, eq:return-boundaries and eq:return-forbidden).
Supply the two remaining requirements of Setting 5.17. The sign
sets used before choosing the sections are definitionally equal to
the sign sets of the comparison data. -/
def hessianBand (hk : B.C.H ≤ k) (hM : B.C.H ≤ M)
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
        K₀ * sSup (range (fun j ↦ |Lift.row R j y v|)))
    (hboundary : ∀ y ∈ O,
      frontier (Hess.signSet B.toBand (1 + A₀ / b₀) 1 y) ∩ Ioo 0 B.radius ⊆
        (fun i ↦ B.α i y) '' B.I) :
    HessianData := by
  let D := comparisonBand B hk hM hW hw hs hdec hO ho hu hA ha hr hdet hbound herror hcontrol hrow
  obtain ⟨_, _, ht, hl⟩ := stability_positive B.C k hM
  obtain ⟨he, hs'⟩ := stability_split B.C k hM
  exact { toComparisonData := D
          τ := tolerance B.C k M
          l := slope B.C k M
          positive := ⟨ht, hl, he.trans_lt hs'⟩
          boundary := hboundary }

#print axioms hessianBand

end DefinableGradient.Polar.Exclusion
