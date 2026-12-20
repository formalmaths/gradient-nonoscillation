module

public import DefinableGradient.ClockOriginal
public import DefinableGradient.TangentOriginalSecant

/-! # Unit tangents and secants -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
namespace DefinableGradient.Observations
open Time Formula Minimum OMinimal

namespace Tangent

variable (C : Clock) {z : ℝ}
local notation "O" => oriented C.I z
local notation "x" => turn C.θ z
local notation "D" => chartD C.U (C.p z) (C.v z) (C.ε z)
local notation "w" => (fun r ↦ unitMap (z • C.X (x r)))

/-- Corollary 8.7 (nri:unit-tangent), eq:obs-tangent-alternative.
Split according to incidence with the critical set and keep the common
cutoff and unit vector before choosing any of the secant base points. -/
theorem alternative (hz : z ∈ C.Z)
    (hx : ContDiffOn ℝ 1 x O) (hd : ∀ r ∈ O, HasDerivAt x (z • C.X (x r)) r)
    {c : ℝ} (hc : c ∈ O) (hcase : deriv x '' (O ∩ Ioi c) = {0} ∨
      0 ∉ deriv x '' (O ∩ Ioi c)) :
    let A := {p : Point C.n | C.v z = -1 ∨ p = C.p z}
    let g := fun (p : Point C.n) (r : ℝ) ↦ unitMap (C.v z • (p - x r))
    ∃ a ∈ O ∩ Ioi c, ∃ e : Point C.n, ‖e‖ = 1 ∧
      ((x '' (O ∩ Ioi a)).ncard = 1 ∨
      (0 ∉ deriv x '' (O ∩ Ioi a) ∧ totalVariation (O ∩ Ioi a) w < ⊤ ∧
        EndZero O (fun r ↦ ‖w r - e‖) ∧
        ∀ p ∈ A, ∃ b ∈ O ∩ Ioi a, p ∉ x '' (O ∩ Ioi b) ∧
          totalVariation (O ∩ Ioi b) (g p) < ⊤ ∧ EndZero O (fun r ↦ ‖g p r - e‖))) := by
  intro A g
  rcases hcase with hs | hm
  · obtain ⟨a,ha,e,he,ha'⟩ := stationary C hz hc hx hs
    exact ⟨a,ha,e,he,.inl ha'⟩
  obtain ⟨a,ha,e,he,hw,hv,ht⟩ := velocity C clocks_original hz hd hc hm
  refine ⟨a,ha,e,he,.inr ⟨?_,hv,ht,secant C clocks_original hz hx ha.1 he hw ht⟩⟩
  rintro ⟨r,hr,he⟩
  exact (hw r hr).1 he

#print axioms alternative

end Tangent

/-- Corollary 8.7 (nri:unit-tangent), it:stationary and it:moving.
Apply the original alternative to the unit-clock equation and the
critical set decision, then rule out simultaneous stationarity and
nonzero velocity on the intersection of the two tails. -/
theorem tangents_original : TangentsStatement := by
  intro C hrate z hz O x w A g
  obtain ⟨hx,hd⟩ := Tangent.unit_flow C hrate hz
  obtain ⟨c,hc,hcase⟩ := Tangent.decide_velocity C clocks_original hz hd
  obtain ⟨a,ha,e,he,h⟩ := Tangent.alternative C hz hx hd hc hcase
  rcases h with hs | ⟨hm,hv,ht,hg⟩
  · left
    refine ⟨⟨a,ha.1,hs⟩,?_⟩
    rintro ⟨b,hb,_,_,hw,_⟩
    obtain ⟨r,hr,hr'⟩ := Tangent.exclusive C hz ha.1 hb hs
    exact (hw r hr).1 hr'
  right
  refine ⟨⟨a,ha.1,e,he,?_,⟨hv,ht⟩,hg⟩,?_⟩
  · intro r hr
    have hn : deriv x r ≠ 0 := fun h ↦ hm ⟨r,hr,h⟩
    refine ⟨hn,?_⟩
    have heq : deriv x r = z • C.X (x r) := (hd r hr.1).deriv
    exact (congrArg unitMap heq.symm).trans (unitMap_of_ne hn)
  rintro ⟨b,hb,hs⟩
  exact hm (Tangent.exclusive C hz hb ha.1 hs)

#print axioms tangents_original

end DefinableGradient.Observations
