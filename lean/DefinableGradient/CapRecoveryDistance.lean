module

public import DefinableGradient.Recovery
public import DefinableGradient.ComparisonOriginal

/-! # The signed distance comparison for both cap endpoints -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar
variable (B : Band) {y : Point (B.C.m + 1)} {r : ℝ}

/-- Lemma 5.6(i) (lem:cap-limits, eq:cap-distance). The same signed
comparison at both endpoints with ε = 1 − 2r/ϱ. -/
theorem cap_distance (hr : r ∈ ({0,B.radius} : Set ℝ)) (hy : y ∈ B.O)
    {s t : ℝ} (hs : s ∈ Ioo 0 B.radius) (ht : t ∈ Ioo 0 B.radius) (hd : t ≤ |s - r|) :
    let ε := 1 - 2*r/B.radius
    r + ε*t ∈ Ioo 0 B.radius ∧ 0 < ε * (B.F (y, r + ε*t) - B.E r y) ∧
      ε * (B.F (y, r + ε*t) - B.E r y) ≤ ε * (B.F (y, s) - B.E r y) := by
  have hm := (B.labels y hy).2.1.monotoneOn
  have hb := (B.labels y hy).2.2.1.1
  rcases (mem_insert_iff.mp hr) with h|h
  · subst r
    simp only [mul_zero,zero_div,sub_zero,one_mul,zero_add,abs_of_pos hs.1] at hd ⊢
    exact ⟨ht,sub_pos.mpr (hb ht).1,by linarith [hm ht hs hd]⟩
  · have he : r = B.radius := mem_singleton_iff.mp h
    subst r
    rw [abs_of_neg (sub_neg.mpr hs.2)] at hd
    have ht' : B.radius - t ∈ Ioo 0 B.radius :=
      ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
    have h' := hm hs ht' (by linarith)
    have hε : 1 - 2 * B.radius / B.radius = -1 := by
      rw [mul_div_cancel_right₀ _ B.size.1.ne']
      norm_num
    simp only [hε,neg_one_mul,← sub_eq_add_neg]
    exact ⟨ht',neg_pos.mpr (sub_neg.mpr (hb ht').2),by linarith⟩

#print axioms cap_distance

end DefinableGradient.Bands
