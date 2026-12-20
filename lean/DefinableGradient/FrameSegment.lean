module

public import DefinableGradient.FrameSigns
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Directional estimates along half the capped radius in Lemma 2.46 -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.NormalChart
open Time Formula Minimum OMinimal
namespace FrameWeighted

variable {𝓢 : OMinimal} {m n : ℕ} {J : Set ℝ} {𝓓 : Set (Set ℝ)} {b : ℝ → Point m}
  {W U : Set (Point m)} {g : Point m → ℝ} {f : Point m → Point n}

variable {x e : Point m} {s a C : ℝ}

/-- Lemma 2.46 (eq:chart:segment), every such signed displacement remains inside U. -/
theorem segment_mem (ho : IsOpen U) (hx : x ∈ U) (he : ‖e‖ = 1)
    (hs : s = 1 ∨ s = -1) (ha : a = 1 ∨ a = -1) :
    MapsTo (fun t : ℝ ↦ x + (s * a * t) • e) (Icc 0 (cappedDistance U x / 2)) U := by
  have hp : 0 < cappedDistance U x := by
    exact (Set.ext_iff.mp (TransferBase.cap_domain ho) x).mp hx
  have hab : |s * a| = 1 := by rcases hs with rfl | rfl <;> rcases ha with rfl | rfl <;> simp
  intro t ht
  by_contra hn
  have hl := ((TransferBase.le_cap U x _).mp le_rfl).2 _ hn
  rw [sub_add_cancel_left, norm_neg, norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul, hab,
    one_mul, abs_of_nonneg ht.1] at hl
  exact (half_lt_self hp).not_ge (hl.trans ht.2)

/-- Lemma 2.46 (eq:chart:segment). The direction σ = sa makes the
signed first partial monotone along the segment, by the mean value theorem. -/
theorem segment_order (ho : IsOpen U) (hx : x ∈ U) (he : ‖e‖ = 1)
    (hr : ContDiffOn ℝ 2 g U) (hs : s = 1 ∨ s = -1) (ha : a = 1 ∨ a = -1)
    (h₁ : ∀ y ∈ U, s * D g e y = |D g e y|) (h₂ : ∀ y ∈ U, a * D (D g e) e y = |D (D g e) e y|) :
    ∀ t ∈ Icc 0 (cappedDistance U x / 2), |D g e x| ≤ |D g e (x + (s * a * t) • e)| := by
  let z := fun t : ℝ ↦ x + (s * a * t) • e
  let r := cappedDistance U x / 2
  have hz := segment_mem ho hx he hs ha
  have hder (t) (ht : t ∈ Icc 0 r) :
      HasDerivAt (fun u ↦ s * D g e (z u)) |D (D g e) e (z t)| t := by
    have h := (D_smooth ho hr e).differentiableOn_one.differentiableAt (ho.mem_nhds (hz ht))
    apply ((line h).const_mul s).congr_deriv
    rw [← h₂ _ (hz ht)]
    change s * (s * a * D (D g e) e (z t)) = a * D (D g e) e (z t)
    rcases hs with rfl | rfl <;> ring
  have hm : MonotoneOn (fun u ↦ s * D g e (z u)) (Icc 0 r) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t ht ↦ (hder t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hder t (interior_subset ht)).hasDerivWithinAt) (fun _ _ ↦ abs_nonneg _)
  intro t ht
  rw [← h₁ _ hx, ← h₁ _ (hz ht)]
  have h0 : z 0 = x := by simp [z]
  exact (show s * D g e x ≤ s * D g e (z t) from by
    simpa only [h0] using hm (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1)

/-- Lemma 2.46 (eq:chart:partial). Integrate the signed first partial.
The endpoint difference bounds the weighted derivative. -/
theorem partial_bound (ho : IsOpen U) (hx : x ∈ U) (he : ‖e‖ = 1)
    (hr : ContDiffOn ℝ 2 g U) (hs : s = 1 ∨ s = -1) (ha : a = 1 ∨ a = -1)
    (h₁ : ∀ y ∈ U, s * D g e y = |D g e y|) (h₂ : ∀ y ∈ U, a * D (D g e) e y = |D (D g e) e y|)
    (hb : ∀ y ∈ U, |g y| ≤ C) :
    cappedDistance U x * |D g e x| ≤ 4 * C := by
  let z := fun t : ℝ ↦ x + (s * a * t) • e
  let r := cappedDistance U x / 2
  have hp : 0 < cappedDistance U x := by
    exact (Set.ext_iff.mp (TransferBase.cap_domain ho) x).mp hx
  have hr' : 0 ≤ r := (half_pos hp).le
  have hz := segment_mem ho hx he hs ha
  have hc : Continuous z := continuous_const.add ((continuous_const.mul continuous_id).smul
    continuous_const)
  have hder (t) (ht : t ∈ Icc 0 r) : HasDerivAt (fun u ↦ a * g (z u)) |D g e (z t)| t := by
    have h := (hr.differentiableOn (by simp)).differentiableAt (ho.mem_nhds (hz ht))
    apply ((line h).const_mul a).congr_deriv
    rw [← h₁ _ (hz ht)]
    change a * (s * a * D g e (z t)) = s * D g e (z t)
    rcases ha with rfl | rfl <;> ring
  have hi : IntervalIntegrable (fun t ↦ |D g e (z t)|) MeasureTheory.volume 0 r := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hr']
    exact ((D_smooth ho hr e).continuousOn.comp hc.continuousOn hz).abs
  have hle : r * |D g e x| ≤ |g (z r) - g x| := by
    have h0 : z 0 = x := by simp [z]
    have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hr'
      (intervalIntegrable_const (c := |D g e x|)) hi (segment_order ho hx he hr hs ha h₁ h₂)
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hder t (by rwa [uIcc_of_le hr'] at ht)) hi
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, heq, h0, ← mul_sub] at h
    refine h.trans ((le_abs_self _).trans_eq ?_)
    rw [abs_mul, show |a| = 1 by rcases ha with rfl | rfl <;> simp, one_mul]
  have hupper := (abs_sub _ _).trans (add_le_add (hb _ (hz (right_mem_Icc.mpr hr'))) (hb x hx))
  unfold r at hle
  linarith

#print axioms segment_mem
#print axioms segment_order
#print axioms partial_bound

end FrameWeighted
end DefinableGradient.NormalChart
