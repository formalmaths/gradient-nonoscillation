module

public import DefinableGradient.ClockEnergyPath
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.Linarith

/-! # The oriented clock and the flow equation -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Observations.Clock
open Matrix AbsolutelyContinuousOnInterval

variable (C : Clock) {z : ℝ}

/-- Corollary 8.2 (nri:clocks, before eq:obs-energy).
The oriented trajectory remains in the physical domain. -/
theorem turn_maps (hz : z ∈ C.Z) : MapsTo (turn C.θ z) (oriented C.I z) C.U := by
  rw [C.oriented_eq hz]
  exact fun _ ht ↦ C.hθ.1 (interior_subset ht)

/-- Corollary 8.2 (nri:clocks, before eq:obs-energy).
A sign preserves real Lebesgue measure, including the reversing orientation. -/
theorem sign_preserves (hz : IsSign z) :
    MeasurePreserving (fun r ↦ z * r) volume volume := by
  rcases hz with rfl | rfl
  · simpa only [neg_one_mul] using! Measure.measurePreserving_neg (volume : Measure ℝ)
  · simpa only [one_mul] using! MeasurePreserving.id (volume : Measure ℝ)

/-- Corollary 8.2 (nri:clocks, eq:obs-energy).
Pull back the measurable clock and almost-everywhere flow equation along
the sign isometry. Its derivative contributes the factor z. -/
theorem turn_flow (hz : z ∈ C.Z) :
    let O := oriented C.I z
    let x := turn C.θ z
    let μ := fun r ↦ C.rate (z * r)
    AEMeasurable μ (volume.restrict O) ∧
    (∀ᵐ r : ℝ, r ∈ O → HasDerivAt x ((μ r * z) • C.X (x r)) r) := by
  intro O x μ
  have hs := sign_preserves (C.hZ.2 z hz)
  constructor
  · unfold O
    rw [C.oriented_eq hz]
    exact C.hrate.2.comp_quasiMeasurePreserving
      (hs.restrict_preimage isOpen_interior.measurableSet).quasiMeasurePreserving
  · filter_upwards [hs.quasiMeasurePreserving.ae C.flow] with r hr
    intro h
    have h₁ : HasDerivAt (fun r ↦ z * r) z r := by
      simpa using (hasDerivAt_id' r).const_mul z
    have hi : r ∈ (fun r ↦ z * r) ⁻¹' interior C.I := by rw [← C.oriented_eq hz]; exact h
    have h₂ := (hr hi).scomp r h₁
    rw [smul_smul, mul_comm z] at h₂
    exact h₂

/-- Corollary 8.2 (nri:clocks, before eq:obs-energy).
On each compact time interval, the C¹ potential is Lipschitz on the
compact path image. Composition and multiplication by z preserve AC. -/
theorem energy_ac (hz : z ∈ C.Z) :
    let O := oriented C.I z
    let x := turn C.θ z
    let h := fun r ↦ z * C.F (x r)
    (∀ a ∈ O, ∀ b ∈ O, a ≤ b → AbsolutelyContinuousOnInterval h a b) := by
  intro O x h a ha b hb hab
  have hu : uIcc a b ⊆ O := by
    rw [uIcc_of_le hab]
    exact (convex_iff_ordConnected.mp (C.oriented_convex hz)).out ha hb
  have hx := C.turn_ac hz a ha b hb hab
  have hl : LocallyLipschitzOn (x '' uIcc a b) C.F := by
    rintro _ ⟨r, hr, rfl⟩
    have hU := C.turn_maps hz (hu hr)
    obtain ⟨K, T, hT, hL⟩ := (C.hF.1.contDiffAt (C.hU.1.mem_nhds hU)).exists_lipschitzOnWith
    exact ⟨K, T, mem_nhdsWithin_of_mem_nhds hT, hL⟩
  obtain ⟨K, hK⟩ := hl.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn hx.continuousOn)
  exact (hK.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hx).const_mul z

#print axioms turn_maps
#print axioms sign_preserves
#print axioms turn_flow
#print axioms energy_ac

end DefinableGradient.Observations.Clock
