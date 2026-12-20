module

public import DefinableGradient.CapObserveOriginal
public import DefinableGradient.ReturnExclusionFieldConstantsData

/-! # Constant testing matrices in the band controls -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

/-- Proposition 6.8 (prop:return, eq:return-controls,
eq:return-pair and eq:return-pair-projected). Apply Lemma 5.8 to
one band, using the constant continuous lift M on the test cylinder.
Its comparison constant 48√ℓ is exactly 3κ. -/
theorem fixed_controls (B : Sections) {b : ℝ} (hb : 0 < b) :
    ∃ U ∈ B.C.polarFamily, IsOpen U ∧ U ⊆ B.O ∧
    ∃ (n : ℕ+) (j : Point (B.C.m + 1) → Point n),
      Packet (m := ⟨B.C.m + 1, Nat.succ_pos _⟩) (p := n) B.C.S U j ∧
    ∀ W ⊆ B.C.U, IsOpen W →
    ∀ a : Point B.C.m → ℝ, ContDiffOn ℝ 1 a W → (∀ x ∈ W, 0 < a x) →
    let O := Lift.cylinder W (Ioi 0)
    ∀ (u θ : Point (B.C.m + 1) → ℝ) (M : Mat (B.C.m + 1)),
    ContDiffOn ℝ 1 u O → ContDiffOn ℝ 1 θ O →
    ∀ y ∈ U ∩ O, ∀ s ∈ Ioo 0 B.radius, ∀ v : Point (B.C.m + 1),
      u y ∈ Icc (3 / 5 : ℝ) (9 / 10) →
      (∀ w ∈ O, u w = (a (Lift.base w))⁻¹ * Lift.last w) →
      (∀ w ∈ O, θ w = (Real.sqrt (1 + u w ^ 2))⁻¹ * u w) →
      (∀ w, let K := kappa B.C * ‖toEuclideanLin M w‖
            B.L.a y * |fderiv ℝ θ y w| ≤ K ∧
            ∀ i, B.L.a y * |fderiv ℝ (fun z ↦ j z i) y w| ≤ K) →
      let t := B.L.a y
      let l := ‖toEuclideanLin M v‖
      let R := 3 * kappa B.C
      t * B.Γ y s v ≤ min (b * ‖v‖) (R * l) ∧ t * |fderiv ℝ u y v| ≤ R * l ∧
      ∀ z ∈ B.cap ∩ B.dirs y, B.L.f (y, z) = B.F (y, s) →
        let p := ‖B.L.p (y, z)‖ + ‖B.P (y, s)‖
        t * ‖B.vec y z - B.V (y, s)‖ ≤ R * b * p ∧
        t * |⟪B.vec y z - B.V (y, s), toEuclideanLin (B.L.gbar y) v⟫| ≤ R * p * l := by
  obtain ⟨U, hU, ho, hs, n, j, hj, h⟩ := controls_original B b hb
  refine ⟨U, hU, ho, hs, n, j, hj, ?_⟩
  intro W hW hw a ha hp O u θ M hu hθ y hy s hS v hI h₁ h₂ hcov t l R
  have hK : R = B.K₁ := by unfold R kappa Sections.K₁; ring
  obtain ⟨hg, hd, _, hm⟩ := h W hW hw a ha hp u θ (fun _ ↦ M)
    hu hθ continuousOn_const y hy s hS v hI h₁ h₂ hcov
  rw [hK]
  exact ⟨hg, hd, hm⟩

#print axioms fixed_controls

end DefinableGradient.Polar.Exclusion
