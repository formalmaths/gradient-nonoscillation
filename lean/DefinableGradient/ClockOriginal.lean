module

public import DefinableGradient.ClockTerminal
public import DefinableGradient.ClockRegular
public import DefinableGradient.ClockField

/-! # Incidence with a nonnegative clock -/

@[expose] public section
noncomputable section
namespace DefinableGradient

open Set
namespace Observations
open Blocks

/-- Corollary 8.2 (nri:clocks, eq:obs-terminal).
The infimum of the oriented energy is attained exactly when some
energy on the interval is a minimum. This test also works when
the energy is unbounded below. -/
theorem Clock.terminal (C : Clock) {z : ℝ} (hz : z ∈ C.Z)
    (A : Set (Point C.n)) (ha : A ⊆ C.U) (hA : C.S.DefSet A) :
    let O := oriented C.I z
    let x := turn C.θ z
    EndZero O (fun t ↦ ‖x t - C.p z‖ ^ C.v z) ∧
      ∃ a ∈ O, ∃ e : ℕ, (e = 0 ∨ e = 1) ∧ ∀ t ∈ O ∩ Ioi a, hit x A t = e := by
  intro O x
  let h := fun r ↦ z * C.F (x r)
  by_cases hl : ∃ s ∈ O, ∀ t ∈ O, h s ≤ h t
  · have ho : IsOpen O := by
      rw [show O = _ from C.oriented_eq hz]
      exact isOpen_interior.preimage (continuous_const.mul continuous_id)
    obtain ⟨_, _, _, _, _, hanti, heq⟩ := C.energy hz
    exact Clock.attained ho hanti hl heq (C.parameters z hz).2.1
      (fun w ↦ ‖w - C.p z‖ ^ C.v z) (C.lower z hz) A
  · obtain ⟨d, hd, b, hb, τ, y, hτ, hm, hsup, hK, hτb, hx, hy, hc, hder⟩ :=
      C.reparametrize hz hl
    exact C.lifted_terminal hz hd hb hτ hm hsup hK hτb hx hy hc hder A ha hA

/-- Corollary 8.2 (nri:clocks), all four assertions. Apply the
terminal result also to the empty set. Use the chart involution
and the normalized direction formula for the last two conclusions. -/
theorem clocks_original : ClocksStatement := by
  intro C z hz
  have hempty : C.S.DefSet (∅ : Set (Point C.n)) := by
    simpa [Minimum.Test] using (Minimum.Test.true_test C.S C.n.val).neg
  have h := (C.terminal hz ∅ (empty_subset _) hempty).1
  exact ⟨h, fun A ha hA ↦ (C.terminal hz A ha hA).2, C.field_entry hz h⟩

#print axioms Clock.terminal
#print axioms clocks_original

end Observations

end DefinableGradient
