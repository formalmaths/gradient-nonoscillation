module

public import DefinableGradient.ArcVariation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The integral estimate in Lemma 2.36

On each smooth part of a finite-length arc the integral of the speed is at most
the variation. Only this direction of the arc length formula is needed.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory intervalIntegral
namespace DefinableGradient.Arc

variable {m : ℕ} {α : ℝ → Point m} {g : ℝ → ℝ} {A a b s t : ℝ}

/-- Lemma 2.36 (lem:graph-arc). Inequality from the arc length formula
on a compact interval in a smooth piece. -/
theorem integral_speed (ha : 0 ≤ a) (hb : b ≤ 1)
    (hs : a < s) (ht : t < b) (hst : s ≤ t)
    (hc : ContDiffOn ℝ 1 α (Ioo a b)) (hv : BoundedVariationOn α (Icc 0 1)) :
    (∫ x in s..t, ‖deriv α x‖) ≤
      variationOnFromTo α (Icc 0 1) 0 t - variationOnFromTo α (Icc 0 1) 0 s := by
  let P := fun u ↦ ∫ x in s..u, ‖deriv α x‖
  let V := variationOnFromTo α (Icc 0 1) 0
  have hsub : Icc s t ⊆ Ioo a b := fun x hx ↦ ⟨hs.trans_le hx.1, hx.2.trans_lt ht⟩
  have hI : Icc s t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc (ha.trans hs.le) (ht.le.trans hb)
  have hspeed := (hc.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).norm
  have hp (x : ℝ) (hx : x ∈ Icc s t) : HasDerivAt P ‖deriv α x‖ x := by
    apply integral_hasDerivAt_right
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hx.1]
      exact hspeed.mono ((Icc_subset_Icc le_rfl hx.2).trans hsub)
    · exact hspeed.stronglyMeasurableAtFilter isOpen_Ioo x (hsub hx)
    · exact hspeed.continuousAt (isOpen_Ioo.mem_nhds (hsub hx))
  have hV : ContinuousOn V (Icc s t) := by
    intro x hx
    have hα := (hc.continuousOn.continuousAt (isOpen_Ioo.mem_nhds (hsub hx)))
    exact ((hv.continuousWithinAt_variationOnFromTo_iff (left_mem_Icc.mpr zero_le_one)
      (hI hx)).mpr hα.continuousWithinAt).mono hI
  have hP := continuousOn_of_forall_continuousAt fun x hx ↦ (hp x hx).continuousAt
  have main : P t - V t ≤ -V s := by
    refine image_le_of_liminf_slope_right_le_deriv_boundary (B := fun _ ↦ -V s)
      (B' := fun _ ↦ 0) (hP.sub hV) (by simp [P]) continuousOn_const
      (fun x _ ↦ (hasDerivAt_const x _).hasDerivWithinAt) ?_ (right_mem_Icc.mpr hst)
    intro x hx r hr
    have hx' := Ico_subset_Icc_self hx
    have hα := (hc.differentiableOn one_ne_zero x (hsub hx')).differentiableAt
      (isOpen_Ioo.mem_nhds (hsub hx'))
    have hl := (((hp x hx').tendsto_slope).sub hα.hasDerivAt.tendsto_slope.norm)
      |>.mono_left (nhdsGT_le_nhdsNE x)
    have he := hl.eventually_lt_const (u := r) (by simpa using hr)
    apply Eventually.frequently
    filter_upwards [he, Ioo_mem_nhdsGT hx.2] with z hz hz'
    have ch := chord hv (hI hx') (hI ⟨hx.1.trans hz'.1.le, hz'.2.le⟩) hz'.1
    calc
      slope (fun u ↦ P u - V u) x z = slope P x z - slope V x z := by
        simp only [slope_def_field]
        ring
      _ ≤ slope P x z - ‖slope α x z‖ := sub_le_sub_left ch _
      _ < r := hz
  change P t ≤ V t - V s
  linarith

/-- Lemma 2.36 (lem:graph-arc), eq:graph-path. Integrate the derivative
inequality inside the smooth piece and compare the integral to the length. -/
theorem graph_path (ha : 0 ≤ a) (hb : b ≤ 1)
    (hs : a < s) (ht : t < b) (hst : s ≤ t)
    (hc : ContDiffOn ℝ 1 α (Ioo a b)) (hg : ContDiffOn ℝ 1 g (Ioo a b))
    (hv : BoundedVariationOn α (Icc 0 1)) (hA : 0 ≤ A)
    (hd : ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ α x → DifferentiableAt ℝ g x →
      |deriv g x| ≤ A * ‖deriv α x‖) :
    |g t - g s| ≤ A * (variationOnFromTo α (Icc 0 1) 0 t -
      variationOnFromTo α (Icc 0 1) 0 s) := by
  have hsub : Icc s t ⊆ Ioo a b := fun x hx ↦ ⟨hs.trans_le hx.1, hx.2.trans_lt ht⟩
  have hu : uIcc s t ⊆ Ioo a b := (uIcc_of_le hst).symm ▸ hsub
  have hg' (x : ℝ) (hx : x ∈ Ioo a b) :=
    (hg.differentiableOn one_ne_zero x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)
  have hi : IntervalIntegrable (deriv g) volume s t :=
    ((hg.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hu).intervalIntegrable
  have hi' : IntervalIntegrable (fun x ↦ A * ‖deriv α x‖) volume s t :=
    (continuousOn_const.mul
      ((hc.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).norm.mono hu)).intervalIntegrable
  have he := integral_eq_sub_of_hasDerivAt (fun x hx ↦ (hg' x (hu hx)).hasDerivAt) hi
  calc
    |g t - g s| = ‖∫ x in s..t, deriv g x‖ := by rw [he, Real.norm_eq_abs]
    _ ≤ ∫ x in s..t, ‖deriv g x‖ := norm_integral_le_integral_norm hst
    _ ≤ ∫ x in s..t, A * ‖deriv α x‖ := by
      apply integral_mono_on hst hi.norm hi'
      intro x hx
      rw [Real.norm_eq_abs]
      exact hd x (Ioo_subset_Ioo ha hb (hsub hx))
        ((hc.differentiableOn one_ne_zero x (hsub hx)).differentiableAt
          (isOpen_Ioo.mem_nhds (hsub hx))) (hg' x (hsub hx))
    _ = A * ∫ x in s..t, ‖deriv α x‖ := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (integral_speed ha hb hs ht hst hc hv) hA

#print axioms integral_speed
#print axioms graph_path

end DefinableGradient.Arc
