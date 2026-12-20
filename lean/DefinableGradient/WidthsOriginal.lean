module

public import DefinableGradient.WidthsOriginalDef
public import DefinableGradient.WidthsOriginalBound
public import DefinableGradient.WidthsOriginalIntegral
public import DefinableGradient.VariationOriginal

/-! # Normal profiles at every positive definable width -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Observations
open Blocks


/-- Corollary 8.8 (nri:allwidths).
Apply the two tail clauses of Corollary 8.5 to the profile and the
translated unit directions. Use the profile bound for the cluster
implication and the arc length argument for the truncated integral. -/
theorem all_widths_original : AllWidthsStatement := by
  intro C z hz a ha m k Ω hΩ hdef O x hx P N d hP hN hd hp u h l g
  have ho : IsOpen (oriented C.I z) := by
    rw [C.oriented_eq hz]
    exact isOpen_interior.preimage (continuous_const.mul continuous_id)
  have hne : O.Nonempty := by
    obtain ⟨s, hs, hlt⟩ := Widths.later ho ha
    exact ⟨s, hs, hlt⟩
  obtain ⟨hf, hh⟩ := Widths.profile_def hdef hP hN hd hp
  have hn : EqOn (Time.unitMap ∘ u) (g 0) O :=
    profile_normalization O x Ω P N d hx hp
  obtain ⟨he, hlim, hb⟩ := Widths.norm_and_bound C variation_original hz ha hΩ hdef hx hf hh
  have hc := Widths.cluster ho hne hlim hb
  have hg (y : Point k) : ∃ b ∈ O, ∃ e : Point k,
      totalVariation (oriented C.I z ∩ Ioi b) (g y) < ⊤ ∧ EndZero O (fun r ↦ ‖g y r - e‖) :=
    directions_of_variation variation_original C z hz a ha k Ω hΩ hdef hx N y
      (Widths.shifted_def hN y)
  have hi := Widths.truncated ho (C.oriented_convex hz) hne hlim hb
  exact ⟨he, hb, hn, hg, hc, hi⟩

#print AllWidthsStatement
#check @all_widths_original

#print axioms all_widths_original

end DefinableGradient.Observations
