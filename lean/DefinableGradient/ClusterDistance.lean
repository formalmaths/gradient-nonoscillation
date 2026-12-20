module

public import DefinableGradient.ClusterLength
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The distance estimate in Lemma 7.2

The fundamental theorem controls displacement by the integral of speed.
The antitone change of variables formula applies even where the gap is
constant. The selected speed needs only to be integrable, so it can be
unbounded at zero.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace DefinableGradient.Cluster

variable {n : ℕ+} {J : Set ℝ} {g : ℝ → ℝ} {θ : ℝ → Point n} {p : Point n} {R : ℝ}

/-- Lemma 7.2 (lem:open-cluster), substitution in eq:cluster-distance.
Integrate against the nonnegative Jacobian of the antitone energy gap. -/
theorem substitute_gap {s t : ℝ} (hst : s < t) (hg : AntitoneOn g (Icc s t))
    (hd : ∀ x ∈ Icc s t, HasDerivAt g (deriv g x) x)
    {w : ℝ → ℝ} (hi : IntegrableOn w (Icc (g t) (g s))) :
    IntegrableOn (fun x ↦ (-deriv g x) * w (g x)) (Icc s t) ∧
    (∫ x in Icc s t, (-deriv g x) * w (g x)) = ∫ u in g t..g s, w u := by
  have hgc : ContinuousOn g (Icc s t) :=
    fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt
  have he := hgc.image_Icc_of_antitoneOn hst.le hg
  have hd' (x : ℝ) (hx : x ∈ Icc s t) : HasDerivWithinAt g (deriv g x) (Icc s t) x :=
    (hd x hx).hasDerivWithinAt
  have hts := hg (left_mem_Icc.mpr hst.le) (right_mem_Icc.mpr hst.le) hst.le
  constructor
  · apply (integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn
      measurableSet_Icc hd' hg w).mp
    rwa [he]
  · rw [intervalIntegral.integral_of_le hts, ← integral_Icc_eq_integral_Ioc, ← he]
    exact (integral_image_eq_integral_deriv_smul_of_antitoneOn
      measurableSet_Icc hd' hg w).symm

/-- Lemma 7.2 (lem:open-cluster), all three inequalities of eq:cluster-distance,
including the integral between the final and initial gaps. -/
theorem distance_chain (K : ℝ) {b : ℝ} (hb : 0 < b) {w : ℝ → ℝ}
    (hi : IntervalIntegrable w volume 0 b) (hn : ∀ u ∈ Ico 0 b, 0 ≤ w u)
    (hθ : ContDiffOn ℝ 1 θ J) (hgmono : AntitoneOn g J) (hgc : ContDiffOn ℝ 1 g J)
    (hgn : ∀ t ∈ J, 0 ≤ g t) (hconn : J.OrdConnected) (hJ : IsOpen J)
    (hspeed : ∀ t ∈ J, θ t ∈ Metric.ball p R → g t ∈ Ico 0 b →
      ‖deriv θ t‖ ≤ 2 * K ^ 2 * w (g t) * (-deriv g t))
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hst : s < t) (hsmall : g s < b)
    (hball : MapsTo θ (Icc s t) (Metric.ball p R)) :
    ‖θ t - θ s‖ ≤ (∫ x in s..t, ‖deriv θ x‖) ∧
    (∫ x in s..t, ‖deriv θ x‖) ≤ 2 * K^2 * (∫ u in g t..g s, w u) ∧
    2 * K^2 * (∫ u in g t..g s, w u) ≤ 2 * K^2 * (∫ u in (0 : ℝ)..g s, w u) := by
  have hseg := hconn.out hs ht
  have hts := hgmono hs ht hst.le
  have hd (x : ℝ) (hx : x ∈ Icc s t) : HasDerivAt g (deriv g x) x :=
    ((hgc.differentiableOn one_ne_zero).differentiableAt (hJ.mem_nhds (hseg hx))).hasDerivAt
  have hwi := (intervalIntegrable_iff_integrableOn_Icc_of_le (f := w) hb.le).mp hi
  obtain ⟨hi', he⟩ := substitute_gap hst (hgmono.mono hseg) hd
    (hwi.mono_set (Icc_subset_Icc (hgn _ ht) hsmall.le))
  have hcont := (hθ.continuousOn_deriv_of_isOpen hJ le_rfl).mono hseg
  refine ⟨?_, ?_, ?_⟩
  · have hu : uIcc s t ⊆ J := by rwa [uIcc_of_le hst.le]
    have hder (x : ℝ) (hx : x ∈ uIcc s t) : HasDerivAt θ (deriv θ x) x :=
      ((hθ.differentiableOn one_ne_zero).differentiableAt (hJ.mem_nhds (hu hx))).hasDerivAt
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (hcont.intervalIntegrable_of_Icc hst.le)]
    exact intervalIntegral.norm_integral_le_integral_norm hst.le
  · rw [intervalIntegral.integral_of_le hst.le, ← integral_Icc_eq_integral_Ioc,
      ← he, ← MeasureTheory.integral_const_mul]
    refine setIntegral_mono_on hcont.norm.integrableOn_Icc (hi'.integrable.const_mul _)
      measurableSet_Icc ?_
    intro x hx
    have hgx : g x ∈ Ico 0 b :=
      ⟨hgn _ (hseg hx), (hgmono hs (hseg hx) hx.1).trans_lt hsmall⟩
    rw [mul_comm (-deriv g x), ← mul_assoc]
    exact hspeed x (hseg hx) (hball hx) hgx
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine intervalIntegral.integral_mono_interval (hgn _ ht) hts le_rfl ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hn x ⟨hx.1.le, hx.2.trans_lt hsmall⟩
    · apply hi.mono_set
      rw [uIcc_of_le (hgn _ hs), uIcc_of_le hb.le]
      exact Icc_subset_Icc le_rfl hsmall.le

/-- Lemma 7.2 (lem:open-cluster), eq:cluster-distance and the continuity at
zero used in eq:cluster-entry. Continuity of the primitive follows from
dominated convergence using integrability in eq:cluster-length. -/
theorem distance_budget (K : ℝ) {b : ℝ} (hb : 0 < b) {w : ℝ → ℝ}
    (hi : IntervalIntegrable w volume 0 b) (hn : ∀ u ∈ Ico 0 b, 0 ≤ w u)
    (hθ : ContDiffOn ℝ 1 θ J) (hgmono : AntitoneOn g J) (hgc : ContDiffOn ℝ 1 g J)
    (hgn : ∀ t ∈ J, 0 ≤ g t) (hconn : J.OrdConnected) (hJ : IsOpen J)
    (hspeed : ∀ t ∈ J, θ t ∈ Metric.ball p R → g t ∈ Ico 0 b →
      ‖deriv θ t‖ ≤ 2 * K ^ 2 * w (g t) * (-deriv g t)) :
    let B := fun u ↦ 2 * K^2 * ∫ t in (0 : ℝ)..u, w t
    ContinuousWithinAt B (Ici 0) 0 ∧ B 0 = 0 ∧
    ∀ s ∈ J, ∀ t ∈ J, s < t → g s < b → MapsTo θ (Icc s t) (Metric.ball p R) →
      ‖θ t - θ s‖ ≤ B (g s) := by
  intro B
  refine ⟨?_, by simp [B], ?_⟩
  · have h := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    rw [uIcc_of_le hb.le] at h
    exact continuousWithinAt_const.mul
      ((h 0 (left_mem_Icc.mpr hb.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hb))
  · intro s hs t ht hst hsmall hball
    obtain ⟨h₁, h₂, h₃⟩ :=
      distance_chain K hb hi hn hθ hgmono hgc hgn hconn hJ hspeed hs ht hst hsmall hball
    exact (h₁.trans h₂).trans h₃

#print axioms substitute_gap
#print axioms distance_chain
#print axioms distance_budget

end DefinableGradient.Cluster
