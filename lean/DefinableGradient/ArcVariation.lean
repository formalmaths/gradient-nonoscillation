module

public import DefinableGradient.GraphStatements
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Variation along a continuous arc with finitely many exceptional parameters

Alternative proof of the analytic step of Lemma 2.36.
The cumulative variation majorizes each chord. Compare one-sided slopes
and then join the intervals on the two sides of each exceptional point.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Arc

variable {m : ℕ} {α : ℝ → Point m} {g : ℝ → ℝ} {A : ℝ}

/-- Lemma 2.36 (lem:graph-arc). Right slopes of a continuous function
outside a finite set control the change over the entire interval. -/
theorem compare_finite {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1))
    {E : Set ℝ} (hE : E.Finite)
    (hs : ∀ x ∈ Ioo (0 : ℝ) 1, x ∉ E → ∀ r > 0, ∃ᶠ z in 𝓝[>] x, slope f x z < r) :
    f 1 ≤ f 0 := by
  suffices ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → a < b →
      (∀ x ∈ Ioo a b, x ∉ E → ∀ r > 0, ∃ᶠ z in 𝓝[>] x, slope f x z < r) → f b ≤ f a from
    this 0 1 le_rfl le_rfl zero_lt_one hs
  clear hs
  induction E, hE using Set.Finite.induction_on with
  | empty =>
    intro a b ha hb hab h
    have hcont := hc.mono (Icc_subset_Icc ha hb)
    have hlim := (hcont a (left_mem_Icc.mpr hab.le)).mono_of_mem_nhdsWithin
      (mem_of_superset (Ioo_mem_nhdsGT hab) Ioo_subset_Icc_self)
    apply ge_of_tendsto hlim.tendsto
    filter_upwards [Ioo_mem_nhdsGT hab] with s hs
    refine image_le_of_liminf_slope_right_le_deriv_boundary (B := fun _ ↦ f s)
      (B' := fun _ ↦ 0) (hcont.mono (Icc_subset_Icc hs.1.le le_rfl)) le_rfl
      continuousOn_const (fun x _ ↦ (hasDerivAt_const x _).hasDerivWithinAt) ?_
      (right_mem_Icc.mpr hs.2.le)
    exact fun x hx ↦ h x ⟨hs.1.trans_le hx.1, hx.2⟩ (notMem_empty _)
  | @insert t F _ _ ih =>
    intro a b ha hb hab h
    by_cases ht : t ∈ Ioo a b
    · have h₁ := ih a t ha (ht.2.le.trans hb) ht.1 fun x hx hF ↦
        h x ⟨hx.1, hx.2.trans ht.2⟩ (by simp [hx.2.ne, hF])
      have h₂ := ih t b (ha.trans ht.1.le) hb ht.2 fun x hx hF ↦
        h x ⟨ht.1.trans hx.1, hx.2⟩ (by simp [hx.1.ne', hF])
      exact h₂.trans h₁
    · refine ih a b ha hb hab fun x hx hF ↦ h x hx ?_
      exact fun hm ↦ (mem_insert_iff.mp hm).elim (fun hxt ↦ ht (hxt ▸ hx)) hF

/-- Lemma 2.36 (lem:graph-arc), the secant of cumulative variation
dominates the norm of the secant of the path. -/
theorem chord (hv : BoundedVariationOn α (Icc 0 1))
    {x z : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) (h : x < z) :
    ‖slope α x z‖ ≤ slope (variationOnFromTo α (Icc 0 1) 0) x z := by
  rw [slope_def_field, variationOnFromTo.sub_right hv.locallyBoundedVariationOn
    (left_mem_Icc.mpr zero_le_one) hz hx, variationOnFromTo.eq_of_le _ _ h.le,
    slope_def_module, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sub_pos.mpr h)),
    mul_comm, ← div_eq_mul_inv, ← dist_eq_norm]
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr h.le)
  exact (hv.mono inter_subset_left).dist_le ⟨hz, right_mem_Icc.mpr h.le⟩
    ⟨hx, left_mem_Icc.mpr h.le⟩

/-- Lemma 2.36 (lem:graph-arc). The comparison with cumulative variation
only uses differentiability outside a finite set. -/
theorem variation_bound (ha : ContinuousOn α (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hv : BoundedVariationOn α (Icc 0 1)) (hA : 0 ≤ A)
    (he : {t ∈ Ioo (0 : ℝ) 1 | ¬(DifferentiableAt ℝ α t ∧ DifferentiableAt ℝ g t)}.Finite)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ α t → DifferentiableAt ℝ g t →
      |deriv g t| ≤ A * ‖deriv α t‖) :
    |g 1 - g 0| ≤ A * (eVariationOn α (Icc 0 1)).toReal := by
  let V := variationOnFromTo α (Icc 0 1) 0
  let f := fun t ↦ |g t - g 0| - A * V t
  have hV : ContinuousOn V (Icc 0 1) := fun x hx ↦
    (hv.continuousWithinAt_variationOnFromTo_iff (left_mem_Icc.mpr zero_le_one) hx).mpr (ha x hx)
  have hc : ContinuousOn f (Icc 0 1) :=
    (hg.sub continuousOn_const).abs.sub (continuousOn_const.mul hV)
  suffices f 1 ≤ f 0 by
    simpa [f, V, variationOnFromTo.self, sub_nonpos,
      variationOnFromTo.eq_of_le _ _ (zero_le_one : (0 : ℝ) ≤ 1)] using this
  refine compare_finite hc he ?_
  intro x hx hx' r hr
  have hd' : DifferentiableAt ℝ α x ∧ DifferentiableAt ℝ g x :=
    by_contra fun h ↦ hx' ⟨hx, h⟩
  have has := (hasDerivAt_iff_tendsto_slope.mp hd'.1.hasDerivAt).mono_left (nhdsGT_le_nhdsNE x)
  have hgs := (hasDerivAt_iff_tendsto_slope.mp hd'.2.hasDerivAt).mono_left (nhdsGT_le_nhdsNE x)
  have hl := hgs.abs.sub (has.norm.const_mul A)
  have hlt := hl.eventually_lt_const (u := r)
    (lt_of_le_of_lt (sub_nonpos.mpr (hd x hx hd'.1 hd'.2)) hr)
  apply Eventually.frequently
  filter_upwards [hlt, Ioo_mem_nhdsGT hx.2] with z hz hz'
  have hch := chord hv (Ioo_subset_Icc_self hx) ⟨(hx.1.trans hz'.1).le, hz'.2.le⟩ hz'.1
  have hch' := mul_le_mul_of_nonneg_left hch hA
  refine lt_of_le_of_lt ?_ hz
  calc
    slope f x z = (|g z - g 0| - |g x - g 0|) / (z - x) - A * slope V x z := by
      rw [slope_def_field, slope_def_field]
      dsimp only [f]
      ring
    _ ≤ |slope g x z| - A * ‖slope α x z‖ := by
      apply sub_le_sub _ hch'
      rw [slope_def_field, abs_div, abs_of_pos (sub_pos.mpr hz'.1)]
      apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hz'.1.le)
      simpa only [sub_sub_sub_cancel_right] using abs_sub_abs_le_abs_sub (g z - g 0) (g x - g 0)

#print axioms compare_finite
#print axioms chord
#print axioms variation_bound

end DefinableGradient.Arc
