module

public import DefinableGradient.ReturnExclusionCompareConstants

/-! # Boundary sections, decisions and controls on the same bands -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

variable (D : CapData) {ι : Type} [Finite ι] {A : Set (Point (D.C.m + 1))}
    {f : AtlasInput D → AtlasTriple D} {p : ι → Point D.C.k × ℝ}
    {G : ι → Point (D.C.m + 1) × ℝ → ℝ} {hν : ∀ i, p i ∈ D.parameters}
    (B : ∀ i, BandData D f (hν i) A (G i))
local notation "ℓ" => (D.C.m + 1)

/-- Proposition 6.8 (prop:return, eq:return-boundaries to
eq:return-decisions). Use the threshold fixed before the common
radius. Retain the boundary sections, their graphs, all decisions
and the actual observation packet on nested open members. -/
theorem observations {k M ρ : ℝ} (hM : D.C.H ≤ M)
    (hr : ∀ j, (p j).2 = ρ) (hA : A ∈ D.C.polarFamily) (ha : IsOpen A) :
    let Y := 1 + factor D.C M / threshold D.C k
    ∃ (W : Set (Point ℓ)) (hW : W ∈ D.C.polarFamily) (hw : IsOpen W) (hs : W ⊆ A)
      (I : Set ℕ+) (α : ℕ+ → Point ℓ → ℝ) (hI : I.Finite)
      (hα : ∀ j, ∀ i ∈ I, ContDiffOn ℝ 2 (α i) W ∧ MapsTo (α i) W (Ioo 0 (p j).2) ∧
        D.C.S.DefScalar W (α i)),
    let T := groupSections D B hW hw hs hI hα
    let 𝒢 := ⋃ j, (T j).graphs
    𝒢.Finite ∧ (∀ g ∈ 𝒢, ContDiffOn ℝ 2 g W ∧ D.C.S.DefScalar W g) ∧
    (∀ j, ∀ y ∈ W, frontier (Hess.signSet (T j).toBand Y 1 y) ∩ Ioo 0 (p j).2 ⊆
      (fun i ↦ α i y) '' I) ∧
    ∃ P ∈ D.C.polarFamily, IsOpen P ∧ P ⊆ W ∧
    (∀ i, ∀ V ∈ (T i).tests, P ⊆ V ∨ P ∩ V = ∅) ∧
    ∃ (q : ℕ+) (j : Point ℓ → Point q),
    Packet (m := ⟨ℓ, Nat.succ_pos _⟩) (p := q) D.C.S P j ∧
      (∀ y ∈ P, j y ⟨0, q.pos⟩ = 0) ∧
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
        t * |⟪(T i).vec y z - (T i).V (y, s), toEuclideanLin (D.L.gbar y) v⟫| ≤ R * c * l := by
  intro Y
  have hb := (threshold_mem D.C k).1
  have hp := zero_lt_one.trans_le (factor_bounds D.C hM).2
  have hY : 0 < Y := by unfold Y; positivity
  obtain ⟨W, hW, hw, hs, I, α, hI, hα, hbnd⟩ := Hess.boundaries D B hY hr hA ha
  obtain ⟨hg, hg', _, V, hV, hv, hvW, hdec⟩ := tests D B hW hw hs hI hα
  obtain ⟨P, hP, hpo, hPV, q, j, hj, hz, hcontrol⟩ :=
    common_controls D B hW hw hs hI hα hV hv hvW hb
  obtain ⟨hs', hh⟩ := retain_decisions D B hW hw hs hI hα hvW hPV hdec
  exact ⟨W, hW, hw, hs, I, α, hI, hα, hg, hg', hbnd, P, hP, hpo, hs', hh, q, j, hj, hz, hcontrol⟩

#print axioms observations

end DefinableGradient.Polar.Exclusion
