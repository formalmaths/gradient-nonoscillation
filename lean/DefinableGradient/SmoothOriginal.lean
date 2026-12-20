module

public import DefinableGradient.SmoothOriginalPath

/-! # A smooth metric and a nondegenerate minimum -/

@[expose] public section
noncomputable section
namespace DefinableGradient

open Set Filter Topology
open scoped ContDiff Matrix.Norms.L2Operator RealInnerProductSpace
namespace Examples

/-- Proposition 9.1 (prop:smooth-crossings).
All six assertions, with the same strip for the smooth metric, the
nondefinability assertion and the gradient equation on the stated tail. -/
theorem smooth_crossings_original : SmoothCrossingsStatement := by
  intro F hf h c b hh hc hb data B hB θ hθ
  obtain ⟨hg, hH, hmin⟩ := Smooth.minimum hf
  have hflat := Smooth.data_flat data hh hc hb
  have h₁ := (hflat b (by simp)).1
  have h₂ := (hflat c (by simp)).1
  have h₃ := (hflat h (by simp)).1
  obtain ⟨δ, hδ, M, hm, hp, hi, hs⟩ := Smooth.strip_metric hb hc h₁ h₂ hB
  have hno := Smooth.not_definable hs (Smooth.infima data hδ.1)
  obtain ⟨ht, hl, hd⟩ := Smooth.path hθ h₃ hh
  refine ⟨⟨hg 0, hH 0, hmin⟩, fun f ha j ↦ ⟨(hflat f ha).1, (hflat f ha).2 j⟩,
    ⟨δ, hδ, M, hm, hp, hi, hno, ?_⟩, ht, hl, Smooth.crossings hθ h₃ hh data⟩
  intro t hT
  have h0 := Real.exp_pos (-t)
  have hx : Real.exp (-t) < δ :=
    (Real.lt_log_iff_exp_lt hδ.1).mp (neg_lt.mp hT)
  rw [metricGradient, hθ, hi _ ⟨(neg_neg_of_pos hδ.1).trans h0, hx⟩, Smooth.field data hg hB h0]
  exact (hd t).1

#print SmoothCrossingsStatement
#check @smooth_crossings_original
#print axioms smooth_crossings_original
end Examples

end DefinableGradient
