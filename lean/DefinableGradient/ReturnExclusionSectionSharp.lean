module

public import DefinableGradient.ReturnExclusionSectionWork
public import DefinableGradient.ReturnExclusionRegionOriginal

/-! # The control inequality on the actual annulus -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

open Lift.Annulus
variable (D : CapData) {ι : Type} {A W : Set (Point (D.C.m + 1))}
    {f : AtlasInput D → AtlasTriple D} {p : ι → Point D.C.k × ℝ}
    {G : ι → Point (D.C.m + 1) × ℝ → ℝ} {hν : ∀ i, p i ∈ D.parameters}
    {I : Set ℕ+} {α : ℕ+ → Point (D.C.m + 1) → ℝ}
    (B : ∀ i, BandData D f (hν i) A (G i))
    (hW : W ∈ D.C.polarFamily) (hw : IsOpen W) (hs : W ⊆ A)
    (hI : I.Finite)
    (hα : ∀ j, ∀ i ∈ I, ContDiffOn ℝ 2 (α i) W ∧ MapsTo (α i) W (Ioo 0 (p j).2) ∧
      D.C.S.DefScalar W (α i))

local notation "ℓ" => (D.C.m + 1)
local notation "V₀" => Icc (3 / 5 : ℝ) (9 / 10)

/-- Proposition 6.8 (prop:return, eq:return-sharp through eq:return-projection).
Apply the uniform controls at the actual matrix R(y). The last
normalized observation and every component of j are paid for on the
very same closed annulus. -/
theorem sharp {k : ℝ} {P O : Set (Point ℓ)} {U : Set (Point D.C.m)}
    {q : ℕ+} {j : Point ℓ → Point q} {R : Point ℓ → Mat ℓ}
    {a : Point D.C.m → ℝ}
    (ha : a ∈ D.C.accessed) (hU : U ∈ D.C.baseFamily) (ho : IsOpen U)
    (hc : ContDiffOn ℝ 3 a U) (hO : O ⊆ P) (hs' : O ⊆ Lift.cylinder U (Ioi 0))
    (hpay : ∀ y ∈ O ∩ quotient a ⁻¹' V₀, ∀ v : Point ℓ,
      let K := kappa D.C * ‖toEuclideanLin (R y) v‖
      D.L.a y * |fderiv ℝ (Lift.Annulus.height a) y v| ≤ K ∧
        ∀ r, D.L.a y * |fderiv ℝ (fun z ↦ j z r) y v| ≤ K)
    (hctrl :
      let T := groupSections D B hW hw hs hI hα
      ∀ W' ⊆ D.C.U, IsOpen W' →
      ∀ a : Point D.C.m → ℝ, ContDiffOn ℝ 1 a W' → (∀ x ∈ W', 0 < a x) →
      let O := Lift.cylinder W' (Ioi 0)
      ∀ (u θ : Point ℓ → ℝ) (M : Mat ℓ),
      ContDiffOn ℝ 1 u O → ContDiffOn ℝ 1 θ O →
      ∀ i, ∀ y ∈ P ∩ O, ∀ s ∈ Ioo 0 (p i).2, ∀ v : Point ℓ,
        u y ∈ Icc (3 / 5 : ℝ) (9 / 10) →
        (∀ w ∈ O, u w = (a (Lift.base w))⁻¹ * Lift.last w) →
        (∀ w ∈ O, θ w = (Real.sqrt (1 + u w ^ 2))⁻¹ * u w) →
        (∀ w, let K := kappa D.C * ‖toEuclideanLin M w‖
              D.L.a y * |fderiv ℝ θ y w| ≤ K ∧
              ∀ r, D.L.a y * |fderiv ℝ (fun z ↦ j z r) y w| ≤ K) →
        let t := D.L.a y
        let l := ‖toEuclideanLin M v‖
        let R := 3 * kappa D.C
        t * (T i).Γ y s v ≤ min (threshold D.C k * ‖v‖) (R * l) ∧ t * |fderiv ℝ u y v| ≤ R * l ∧
        ∀ z ∈ D.capAt (p i) ∩ D.dirs y, D.L.f (y, z) = G i (y, s) →
          let c := ‖D.L.p (y, z)‖ + ‖(T i).P (y, s)‖
          t * ‖(T i).vec y z - (T i).V (y, s)‖ ≤ R * threshold D.C k * c ∧
          t * |⟪(T i).vec y z - (T i).V (y, s), toEuclideanLin (D.L.gbar y) v⟫| ≤ R * c * l) :
    let T := groupSections D B hW hw hs hI hα
    let u := quotient a
    ContDiffOn ℝ 1 u O ∧
    ∀ i, ∀ y ∈ O ∩ u ⁻¹' V₀, ∀ s ∈ Ioo 0 (p i).2, ∀ v : Point ℓ,
      let t := D.L.a y
      let l := ‖toEuclideanLin (R y) v‖
      let R := 3 * kappa D.C
      t * (T i).Γ y s v ≤ min (threshold D.C k * ‖v‖) (R * l) ∧ t * |fderiv ℝ u y v| ≤ R * l ∧
      ∀ z ∈ D.capAt (p i) ∩ D.dirs y, D.L.f (y, z) = G i (y, s) →
        let c := ‖D.L.p (y, z)‖ + ‖(T i).P (y, s)‖
        t * ‖(T i).vec y z - (T i).V (y, s)‖ ≤ R * threshold D.C k * c ∧
        t * |⟪(T i).vec y z - (T i).V (y, s), toEuclideanLin (D.L.gbar y) v⟫| ≤ R * c * l := by
  have hp : ∀ x ∈ U, 0 < a x := fun _ hx ↦ ha.1.1 _ (hU.1 hx)
  have hc' : ContDiffOn ℝ 1 a U := hc.of_le (by norm_num)
  obtain ⟨hu, ht, he⟩ := radial_functions hc' hp
  refine ⟨hu.mono hs', ?_⟩
  intro i y hy s ht' v
  exact hctrl U hU.1 ho a hc' hp _ _ (R y) hu ht i y
    ⟨hO hy.1, hs' hy.1⟩ s ht' v hy.2 (fun _ _ ↦ rfl) he (hpay y hy)

#print axioms sharp

end DefinableGradient.Polar.Exclusion
