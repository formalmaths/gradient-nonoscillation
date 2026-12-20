module

public import DefinableGradient.WidthsOriginalLimit
public import DefinableGradient.ArcIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Arc length on closed intervals inside the observation tail -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Observations.Widths
open Blocks

open intervalIntegral
variable {J O : Set ℝ} {a b c t s : ℝ} {k : ℕ+} {u : ℝ → Point k}
local notation "O₀" => Set.inter J (Ioi a)
local notation "H₀" => (fun r ↦ (‖u r‖ : EReal))

/-- Corollary 8.8 (nri:allwidths, eq:obs-length).
Every monotone sample used in Mathlib's variation is admissible in
Definition 8.3, with its empty sum represented by the adjoined zero. -/
theorem variation_comparison (u : ℝ → Point k) (O : Set ℝ) :
    eVariationOn u O ≤ (totalVariation O u).toENNReal := by
  apply iSup_le
  rintro ⟨m, t, hmono, ht⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hs : ((∑ i ∈ Finset.range m, ‖u (t (i + 1)) - u (t i)‖ : ℝ) : EReal) ≤
      totalVariation O u := by
    apply le_sSup
    exact Or.inr ⟨⟨m, hm⟩, t, fun i _ ↦ ht i, fun i _ ↦ hmono (Nat.le_succ i), rfl⟩
  have h := EReal.toENNReal_le_toENNReal hs
  rw [EReal.real_coe_toENNReal, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)] at h
  simpa only [edist_dist, dist_eq_norm] using! h

/-- Corollary 8.8 (nri:allwidths, eq:obs-length).
The secant speed is bounded by the secant slope of the accumulated
length. This is the chord comparison for arbitrary closed intervals. -/
theorem chord {x y : ℝ} (hv : BoundedVariationOn u (Icc t s))
    (hx : x ∈ Icc t s) (hy : y ∈ Icc t s) (hxy : x < y) :
    ‖slope u x y‖ ≤ slope (variationOnFromTo u (Icc t s) t) x y := by
  rw [slope_def_field, variationOnFromTo.sub_right hv.locallyBoundedVariationOn
    (left_mem_Icc.mpr (hx.1.trans hx.2)) hy hx, variationOnFromTo.eq_of_le _ _ hxy.le,
    slope_def_module, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sub_pos.mpr hxy)),
    mul_comm, ← div_eq_mul_inv, ← dist_eq_norm]
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hxy.le)
  exact (hv.mono inter_subset_left).dist_le ⟨hy, right_mem_Icc.mpr hxy.le⟩
    ⟨hx, left_mem_Icc.mpr hxy.le⟩

/-- Corollary 8.8 (nri:allwidths, eq:obs-length).
For the lower bound in the cited arc length formula, compare the
integrated speed with the accumulated variation using right slopes.
This extends the calculation in Arc.integral_speed to arbitrary endpoints. -/
theorem speed_le (ho : IsOpen O) (hc : ContDiffOn ℝ 1 u O)
    (hts : t ≤ s) (hsub : Icc t s ⊆ O) :
    ENNReal.ofReal (∫ r in t..s, ‖deriv u r‖) ≤ (totalVariation (Icc t s) u).toENNReal := by
  let P := fun x ↦ ∫ r in t..x, ‖deriv u r‖
  let V := variationOnFromTo u (Icc t s) t
  have hv : BoundedVariationOn u (Icc t s) := by
    rw [← uIcc_of_le hts]
    exact (hc.mono (by rwa [uIcc_of_le hts])).absolutelyContinuousOnInterval.boundedVariationOn
  have hspeed := (hc.continuousOn_deriv_of_isOpen ho le_rfl).norm
  have hp (x : ℝ) (hx : x ∈ Icc t s) : HasDerivAt P ‖deriv u x‖ x := by
    apply integral_hasDerivAt_right
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hx.1]
      exact hspeed.mono ((Icc_subset_Icc le_rfl hx.2).trans hsub)
    · exact hspeed.stronglyMeasurableAtFilter ho x (hsub hx)
    · exact hspeed.continuousAt (ho.mem_nhds (hsub hx))
  have hV : ContinuousOn V (Icc t s) := by
    intro x hx
    exact (hv.continuousWithinAt_variationOnFromTo_iff (left_mem_Icc.mpr hts) hx).mpr
      ((hc.continuousOn.mono hsub) x hx)
  have hP := continuousOn_of_forall_continuousAt fun x hx ↦ (hp x hx).continuousAt
  have main : P s - V s ≤ 0 := by
    refine image_le_of_liminf_slope_right_le_deriv_boundary (B := fun _ ↦ 0)
      (B' := fun _ ↦ 0) (hP.sub hV) (by simp [P, V, variationOnFromTo.self]) continuousOn_const
      (fun x _ ↦ (hasDerivAt_const x _).hasDerivWithinAt) ?_ (right_mem_Icc.mpr hts)
    intro x hx r hr
    have hx' := Ico_subset_Icc_self hx
    have hu := (hc.differentiableOn one_ne_zero x (hsub hx')).differentiableAt
      (ho.mem_nhds (hsub hx'))
    have hl := (((hp x hx').tendsto_slope).sub hu.hasDerivAt.tendsto_slope.norm)
      |>.mono_left (nhdsGT_le_nhdsNE x)
    have he := hl.eventually_lt_const (u := r) (by simpa using hr)
    apply Eventually.frequently
    filter_upwards [he, Ioo_mem_nhdsGT hx.2] with y hy hy'
    have ch := chord hv hx' ⟨hx.1.trans hy'.1.le, hy'.2.le⟩ hy'.1
    calc
      slope (fun w ↦ P w - V w) x y = slope P x y - slope V x y := by
        simp only [slope_def_field]
        ring
      _ ≤ slope P x y - ‖slope u x y‖ := sub_le_sub_left ch _
      _ < r := hy
  have h := ENNReal.ofReal_le_ofReal (sub_nonpos.mp main)
  unfold V at h
  rw [variationOnFromTo.eq_of_le _ _ hts, inter_self, ENNReal.ofReal_toReal hv] at h
  exact h.trans (variation_comparison _ _)

#print axioms variation_comparison
#print axioms chord
#print axioms speed_le

end DefinableGradient.Observations.Widths
