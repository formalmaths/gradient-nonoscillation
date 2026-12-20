module

public import DefinableGradient.ClockEnergyDerivative
import Mathlib.Tactic.Linarith

/-! # Equal energies force stationarity on the intervening interval -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Observations.Clock
open Matrix AbsolutelyContinuousOnInterval

variable (C : Clock) {z : ℝ}

/-- Corollary 8.2 (nri:clocks, after eq:obs-energy).
Equal endpoint energies make h constant between the endpoints. Positive
definiteness in the derivative identity forces the velocity to vanish
almost everywhere. The absolute continuity of the trajectory then gives
constancy on the whole closed interval. -/
theorem energy_constant (hz : z ∈ C.Z) :
    let O := oriented C.I z
    let x := turn C.θ z
    let h := fun r ↦ z * C.F (x r)
    ∀ s ∈ O, ∀ t ∈ O, s < t → h s = h t → ∀ r ∈ Icc s t, x r = x s := by
  intro O x h s hs t ht hst he
  have hanti := C.energy_antitone hz
  have hsub := (convex_iff_ordConnected.mp (C.oriented_convex hz)).out hs ht
  have hc (r : ℝ) (hr : r ∈ Icc s t) : h r = h s := by
    have h₁ : h r ≤ h s := hanti hs (hsub hr) hr.1
    have h₂ : h t ≤ h r := hanti (hsub hr) ht hr.2
    exact le_antisymm h₁ (he.le.trans h₂)
  have hd (r : ℝ) (hr : r ∈ Ioo s t) : deriv h r = 0 := by
    have hloc : h =ᶠ[𝓝 r] fun _ ↦ h s :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hr) (fun _ hu ↦ hc _ (Ioo_subset_Icc_self hu))
    exact hloc.deriv_eq.trans (hasDerivAt_const r (h s)).deriv
  have hzero : ∀ᵐ r : ℝ, r ∈ uIcc s t → HasDerivAt x 0 r := by
    rw [uIcc_of_le hst.le]
    filter_upwards [C.energy_derivative hz, (C.turn_flow hz).2,
      (Ioo_ae_eq_Icc (μ := volume) (a := s) (b := t))] with r h₁ h₂ hr
    intro hrc
    have hro := hsub hrc
    have hv := h₂ hro
    have hm := (h₁ hro).1.symm.trans (hd r (hr.mpr hrc))
    by_cases hx : C.X (x r) = 0
    · change C.X (turn C.θ z r) = 0 at hx
      rw [hx, smul_zero] at hv
      exact hv
    have hp := C.metric_pos (C.turn_maps hz hro) hx
    have hμ := neg_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hp.ne')
    rw [hμ, zero_mul, zero_smul] at hv
    exact hv
  obtain ⟨c, h⟩ := (C.turn_ac hz s hs t ht hst.le).const_of_ae_hasDerivAt_zero hzero
  rw [uIcc_of_le hst.le] at h
  exact fun r hr ↦ (h r hr).trans (h s (left_mem_Icc.mpr hst.le)).symm

/-- Corollary 8.2 (nri:clocks).
The two oriented energy assertions, from the nonnegative measurable clock
and the almost-everywhere trajectory equation in Setting 8.1. -/
theorem energy (hz : z ∈ C.Z) :
    let O := oriented C.I z
    let x := turn C.θ z
    let μ := fun r ↦ C.rate (z * r)
    let h := fun r ↦ z * C.F (x r)
    LocAC x O ∧ AEMeasurable μ (volume.restrict O) ∧
    (∀ᵐ r : ℝ, r ∈ O → HasDerivAt x ((μ r * z) • C.X (x r)) r) ∧
    (∀ a ∈ O, ∀ b ∈ O, a ≤ b → AbsolutelyContinuousOnInterval h a b) ∧
    (∀ᵐ r : ℝ, r ∈ O → deriv h r =
      -(μ r) * ⟪C.X (x r), toEuclideanLin (C.M (x r)) (C.X (x r))⟫ ∧ deriv h r ≤ 0) ∧
    AntitoneOn h O ∧
    ∀ s ∈ O, ∀ t ∈ O, s < t → h s = h t → ∀ r ∈ Icc s t, x r = x s := by
  exact ⟨C.turn_ac hz, (C.turn_flow hz).1, (C.turn_flow hz).2, C.energy_ac hz,
    C.energy_derivative hz, C.energy_antitone hz, C.energy_constant hz⟩

#check @energy

#print axioms energy_constant
#print axioms energy

end DefinableGradient.Observations.Clock
