module

public import DefinableGradient.ArcIntegral

/-! # Closing the smooth intervals and adding the estimates of Lemma 2.36 -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Arc

variable {m : ℕ} {α : ℝ → Point m} {g : ℝ → ℝ} {A a b : ℝ}

/-- Lemma 2.36 (lem:graph-arc), pass from the interiors to both endpoints
by continuity. No differentiability is required at a subdivision point. -/
theorem close_piece {V : ℝ → ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) (hV : ContinuousOn V (Icc a b))
    (hh : ∀ s t, a < s → t < b → s ≤ t → |g t - g s| ≤ A * (V t - V s)) :
    |g b - g a| ≤ A * (V b - V a) := by
  have hleft := mem_of_superset (Ioo_mem_nhdsGT hab) Ioo_subset_Icc_self
  have hright := mem_of_superset (Ioo_mem_nhdsLT hab) Ioo_subset_Icc_self
  have hga := (hg a (left_mem_Icc.mpr hab.le)).mono_of_mem_nhdsWithin hleft
  have hgb := (hg b (right_mem_Icc.mpr hab.le)).mono_of_mem_nhdsWithin hright
  have hva := (hV a (left_mem_Icc.mpr hab.le)).mono_of_mem_nhdsWithin hleft
  have hvb := (hV b (right_mem_Icc.mpr hab.le)).mono_of_mem_nhdsWithin hright
  apply le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub hga.tendsto).abs)
    ((tendsto_const_nhds.sub hva.tendsto).const_mul A)
  filter_upwards [Ioo_mem_nhdsGT hab] with s hs
  apply le_of_tendsto_of_tendsto ((hgb.tendsto.sub tendsto_const_nhds).abs)
    ((hvb.tendsto.sub tendsto_const_nhds).const_mul A)
  filter_upwards [Ioo_mem_nhdsLT hs.2] with t ht
  exact hh s t hs.1 ht.2 ht.1.le

/-- Lemma 2.36 (lem:graph-arc), eq:graph-path-sum. The subdivision is
represented by a finite set of cut points. Split at an interior cut and
add the two lengths. Redundant cuts outside the current interval are ignored. -/
theorem sum_pieces {V : ℝ → ℝ} {E : Set ℝ} (hE : E.Finite)
    (h : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → a < b → (∀ x ∈ Ioo a b, x ∉ E) →
      |g b - g a| ≤ A * (V b - V a)) :
    |g 1 - g 0| ≤ A * (V 1 - V 0) := by
  suffices ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → a < b →
      (∀ x y : ℝ, a ≤ x → y ≤ b → x < y → (∀ t ∈ Ioo x y, t ∉ E) →
        |g y - g x| ≤ A * (V y - V x)) → |g b - g a| ≤ A * (V b - V a) from
    this 0 1 le_rfl le_rfl zero_lt_one h
  clear h
  induction E, hE using Set.Finite.induction_on with
  | empty =>
    intro a b _ _ hab hh
    exact hh a b le_rfl le_rfl hab (fun x _ ↦ notMem_empty x)
  | @insert c F _ _ ih =>
    intro a b ha hb hab hh
    by_cases hc : c ∈ Ioo a b
    · have h₁ := ih a c ha (hc.2.le.trans hb) hc.1 fun x y hx hy hxy ht ↦
        hh x y hx (hy.trans hc.2.le) hxy fun t ht' ↦ by
          simp [(ht'.2.trans_le hy).ne, ht t ht']
      have h₂ := ih c b (ha.trans hc.1.le) hb hc.2 fun x y hx hy hxy ht ↦
        hh x y (hc.1.le.trans hx) hy hxy fun t ht' ↦ by
          simp [(hx.trans_lt ht'.1).ne', ht t ht']
      calc
        |g b - g a| ≤ |g b - g c| + |g c - g a| := abs_sub_le _ _ _
        _ ≤ A * (V b - V c) + A * (V c - V a) := add_le_add h₂ h₁
        _ = A * (V b - V a) := by ring
    · apply ih a b ha hb hab
      intro x y hx hy hxy ht
      refine hh x y hx hy hxy fun t ht' ↦ ?_
      have hne : t ≠ c := fun htc ↦ hc (htc ▸ Ioo_subset_Ioo hx hy ht')
      simp [hne, ht t ht']

/-- Lemma 2.36 (lem:graph-arc). The original argument after the finite
smooth subdivision, with arc length defined by polygonal sums. -/
theorem of_pieces (hc : ContinuousOn α (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    {E : Set ℝ} (hE : E.Finite)
    (hc' : ContDiffOn ℝ 1 α (Ioo 0 1 \ E)) (hg' : ContDiffOn ℝ 1 g (Ioo 0 1 \ E))
    (hv : BoundedVariationOn α (Icc 0 1)) (hA : 0 ≤ A)
    (hd : ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ α x → DifferentiableAt ℝ g x →
      |deriv g x| ≤ A * ‖deriv α x‖) :
    |g 1 - g 0| ≤ A * (eVariationOn α (Icc 0 1)).toReal := by
  let V := variationOnFromTo α (Icc 0 1) 0
  have hV : ContinuousOn V (Icc 0 1) := fun x hx ↦
    (hv.continuousWithinAt_variationOnFromTo_iff (left_mem_Icc.mpr zero_le_one) hx).mpr (hc x hx)
  suffices |g 1 - g 0| ≤ A * (V 1 - V 0) by
    simpa [V, variationOnFromTo.self, variationOnFromTo.eq_of_le _ _ zero_le_one] using this
  apply sum_pieces hE
  intro a b ha hb hab hh
  have hsub : Ioo a b ⊆ Ioo (0 : ℝ) 1 \ E := fun x hx ↦ ⟨Ioo_subset_Ioo ha hb hx, hh x hx⟩
  apply close_piece hab (hg.mono (Icc_subset_Icc ha hb)) (hV.mono (Icc_subset_Icc ha hb))
  exact fun _ _ hs ht hst ↦ graph_path ha hb hs ht hst (hc'.mono hsub) (hg'.mono hsub) hv hA hd

#print axioms close_piece
#print axioms sum_pieces
#print axioms of_pieces

end DefinableGradient.Arc
