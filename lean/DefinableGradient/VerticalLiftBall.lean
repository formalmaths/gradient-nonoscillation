module

public import DefinableGradient.VerticalLiftEnvelope

/-! # Persistence on the enlarged ball -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits.Vertical
open Matrix OMinimal Formula Minimum NormalChart Time ScalarCounts

variable (C : Width) {p e : Point C.k} {H : ℝ} {E : Set (Point (C.m + 1))}
  {Y : Point C.m → ℝ → Point (C.m + 1)}
variable {O : Set (Point C.m)} {α β : Point C.m → ℝ}

/-- Lemma 3.33 (lem:s3-lift, eq:s3-cut-envelope). Apply persistence
to the lower cut at tolerance ν/4 and bound twice the supremum by ν/2. -/
theorem envelope_limit (hH : 1 ≤ H) (hb : ∀ y ∈ O, α y ∈ Icc 0 1)
    (h : ∀ ν : ℝ, 0 < ν → ∃ V ∈ C.family, V ⊆ O ∧ ∀ y ∈ V, α y < ν/4) :
    HasLimit C.𝓓 C.𝓙 (envelope C O α H ∘ C.B) 0 := by
  intro ν hν
  obtain ⟨V,hV,_,hv⟩ := h ν hν
  obtain ⟨D,hD,hd⟩ := C.persistence_original (H + 1) (by linarith) V hV
  refine C.time.upward hD.2.2 ?_ (fun _ h ↦ C.time.domain C.visits.1 h.1)
  intro t ht
  let y := C.B t
  let r := (H + 1) * C.a y
  have hle : sSup (values O α y r) ≤ ν/4 := by
    refine csSup_le (insert_nonempty _ _) ?_
    rintro _ (rfl | ⟨b,hb',rfl⟩)
    · positivity
    · exact (hv b (hd y ht.2 hb'.1)).le
  have h0 := (sup_bounds C hb y r).2
  have hp : 0 ≤ envelope C O α H y :=
    le_min zero_le_one (mul_nonneg (by norm_num) h0)
  refine ⟨ht.1,?_⟩
  change ‖envelope C O α H y - 0‖ < ν
  rw [sub_zero,Real.norm_of_nonneg hp]
  exact (min_le_right _ _).trans_lt (show 2 * sSup (values O α y r) < ν by linarith)

/-- Lemma 3.33 (lem:s3-lift, eq:s3-cut-ball), the enlarged ball lies in
the selected cell, above the required upper threshold, with comparable
width and derivative of norm at most one. -/
theorem ball (hH : 1 ≤ H) {θ : ℝ}
    (h : ∃ V ∈ C.family, V ⊆ O ∧ ∀ y ∈ V, 2 * θ < β y) :
    ∃ D ∈ C.𝓓, D ⊆ C.𝓙 ∧ ∀ t ∈ D, ∀ b ∈ Metric.closedBall (C.B t) ((H + 1) * C.a (C.B t)),
      b ∈ O ∧ 2 * θ < β b ∧ C.a (C.B t) ≤ 2 * C.a b ∧ ‖fderiv ℝ C.a b‖ ≤ 1 := by
  have hR : 0 < H + 1 := by linarith
  obtain ⟨V,hV,hs,hv⟩ := h
  obtain ⟨G,hG,hg⟩ := C.persistence_original _ hR V hV
  obtain ⟨F,hF,hf⟩ := C.width_control hR (show (0 : ℝ) < 1/2 by norm_num)
  have hD := (C.complete_family.inter_mem hG hF).2.2
  refine ⟨_,hD,inter_subset_left,?_⟩
  intro t ht b hb
  have hm := hg (C.B t) ht.2.1 hb
  obtain ⟨_,hle,hder⟩ := hf (C.B t) ht.2.2 _ hb
  exact ⟨hs hm,hv _ hm,by linarith [(abs_le.mp hle).1],by linarith⟩

/-- Lemma 3.33 (lem:s3-lift, eq:s3-cut-envelope), below one the
strict envelope test controls the lower cut at every point of the ball. -/
theorem below {y b} {s : ℝ} (hb : ∀ z ∈ O, α z ∈ Icc 0 1)
    (hs : s < 1) (he : envelope C O α H y < s)
    (hm : b ∈ Metric.closedBall y ((H + 1) * C.a y)) (ho : b ∈ O) : α b < s/2 := by
  have h := (sup_bounds C hb y ((H + 1) * C.a y)).1.1
    (mem_insert_of_mem _ (mem_image_of_mem α ⟨hm,ho⟩))
  have hl := (min_lt_iff.mp he).resolve_left hs.not_gt
  linarith

#print axioms envelope_limit
#print axioms ball
#print axioms below

end DefinableGradient.Visits.Vertical
