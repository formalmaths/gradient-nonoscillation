module

public import DefinableGradient.ClusterDifferential
public import DefinableGradient.Coercive
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Dissipation, the limiting energy and the angle estimate

Lemma 7.2 (lem:open-cluster). This part of the argument needs neither
definability nor a regularity hypothesis on the metric. The two operator
norm bounds are used only inside D.
-/

@[expose] public section
noncomputable section
open Set Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Cluster
variable {n : ℕ+} {U : Set (Point n)} {F : Point n → ℝ} {M : Point n → Mat n}
  {ρ : ℝ → ℝ} {θ : ℝ → Point n} {J : Set ℝ}

/-- Lemma 7.2 (lem:open-cluster). The compressed energy is bounded below by −1,
so the gap from the real infimum is nonnegative. -/
theorem gap_nonneg {t : ℝ} (ht : t ∈ J) : 0 ≤ gap F θ J t := by
  have hb : BddBelow ((H F ∘ θ) '' J) := by
    refine ⟨-1, ?_⟩
    rintro _ ⟨s, _, rfl⟩
    exact (H_range _ _).1.le
  exact sub_nonneg.mpr (csInf_le hb (mem_image_of_mem _ ht))

/-- Lemma 7.2 (lem:open-cluster), the mean value theorem gives monotonicity
on the open interval. -/
theorem gap_antitone (ho : IsOpen U) (hf : ContDiffOn ℝ 1 F U) (hm : MetricValues U M)
    (h : OpenClockFlow J U F M ρ θ) :
    ContDiffOn ℝ 1 (gap F θ J) J ∧ AntitoneOn (gap F θ J) J := by
  have hd (t : ℝ) (ht : t ∈ J) : deriv (gap F θ J) t ≤ 0 :=
    neg_nonneg.mp (loss ho hf hm h ht).2
  obtain ⟨_, _, hj, _, _, hθ, hh, _⟩ := h
  have hg : ContDiffOn ℝ 1 (gap F θ J) J :=
    ((regular F hf).comp hθ hh).sub contDiffOn_const
  exact ⟨hg, antitoneOn_of_deriv_nonpos hj.convex hg.continuousOn
    ((hg.differentiableOn one_ne_zero).mono interior_subset) (fun t ht ↦ hd t (interior_subset ht))⟩

/-- Lemma 7.2 (lem:open-cluster), the right limit is the infimum, expressed
as a vanishing gap. -/
theorem gap_limit (hj : J.Nonempty) (hg : AntitoneOn (gap F θ J) J) :
    RightLimitZero J (gap F θ J) := by
  intro δ hδ
  have hl : sInf ((H F ∘ θ) '' J) < level F θ J + δ := lt_add_of_pos_right _ hδ
  obtain ⟨_, ⟨s, hs, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hj.image _) hl
  have hs' : gap F θ J s < δ := sub_lt_iff_lt_add'.mpr hlt
  exact ⟨s, hs, fun t ht hst ↦ (hg hs ht hst.le).trans_lt hs'⟩

/-- Lemma 7.2 (lem:open-cluster), at gap zero Fermat's theorem gives zero
energy derivative, so positivity of the clock and the metric forces zero speed. -/
theorem stationary (ho : IsOpen U) (hf : ContDiffOn ℝ 1 F U) (hm : MetricValues U M)
    (h : OpenClockFlow J U F M ρ θ) {t : ℝ} (ht : t ∈ J) (hz : gap F θ J t = 0) :
    deriv (gap F θ J) t = 0 ∧ deriv θ t = 0 := by
  have hmin : IsMinOn (gap F θ J) J t :=
    fun _ hs ↦ hz.trans_le (gap_nonneg hs)
  have hstat := (hmin.isLocalMin (h.2.1.mem_nhds ht)).deriv_eq_zero
  refine ⟨hstat, ?_⟩
  by_contra hne
  have hp := (hm _ (h.2.2.2.2.2.2.1 ht)).2
  have hpos := mul_pos (q_pos h ht) (quadratic_pos hp hne)
  rw [← (loss ho hf hm h ht).1, hstat, neg_zero] at hpos
  exact lt_irrefl _ hpos

/-- Lemma 7.2 (lem:open-cluster), both inequalities in eq:cluster-angle.
The inverse bound is used through the quadratic estimate of inverse_coercive. -/
theorem angle (ho : IsOpen U) (hf : ContDiffOn ℝ 1 F U) (hm : MetricValues U M)
    (h : OpenClockFlow J U F M ρ θ) {K t : ℝ} (hK : 0 < K) (ht : t ∈ J)
    (hb : ‖M (θ t)‖ + ‖(M (θ t))⁻¹‖ ≤ K) :
    ‖gradient (H F) (θ t)‖ * ‖deriv θ t‖ ≤ K * q F θ ρ t * ‖deriv θ t‖ ^ 2 ∧
    K * q F θ ρ t * ‖deriv θ t‖ ^ 2 ≤ K ^ 2 * (-deriv (gap F θ J) t) := by
  have hq := q_pos h ht
  have hp := (hm _ (h.2.2.2.2.2.2.1 ht)).2
  have hl : ‖M (θ t)‖ ≤ K := (le_add_of_nonneg_right (norm_nonneg _)).trans hb
  have hr : ‖(M (θ t))⁻¹‖ ≤ K := (le_add_of_nonneg_left (norm_nonneg _)).trans hb
  constructor
  · have hM : ‖toEuclideanLin (M (θ t)) (deriv θ t)‖ ≤ K * ‖deriv θ t‖ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
      rw [Matrix.l2_opNorm_def]
      exact (toEuclideanLin (M (θ t))).toContinuousLinearMap.le_opNorm _
    rw [signed_gradient ho hf hm h ht, norm_smul, norm_neg, Real.norm_of_nonneg hq.le]
    calc
      _ ≤ q F θ ρ t * (K * ‖deriv θ t‖) * ‖deriv θ t‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM hq.le) (norm_nonneg _)
      _ = _ := by ring
  · rw [(loss ho hf hm h ht).1]
    refine (mul_le_mul_of_nonneg_left (Bands.inverse_coercive _ hp hr (deriv θ t))
      (mul_pos hK hq).le).trans_eq ?_
    ring

/-- Lemma 7.2 (lem:open-cluster), the energy properties of
eq:cluster-dissipation and eq:cluster-angle. -/
theorem dissipation (ho : IsOpen U) (hf : ContDiffOn ℝ 1 F U) (hm : MetricValues U M)
    (h : OpenClockFlow J U F M ρ θ) {p : Point n} {R K : ℝ} (hK : 0 < K)
    (hb : ∀ z ∈ U ∩ Metric.ball p R, ‖M z‖ + ‖(M z)⁻¹‖ ≤ K) :
    let g := gap F θ J
    ContDiffOn ℝ 1 g J ∧ (∀ t ∈ J, 0 ≤ g t) ∧ AntitoneOn g J ∧ RightLimitZero J g ∧
      (∀ t ∈ J, g t = 0 → deriv θ t = 0) ∧
      (∀ t ∈ J, θ t ∈ U ∩ Metric.ball p R →
        ‖gradient (H F) (θ t)‖ * ‖deriv θ t‖ ≤ K ^ 2 * (-deriv g t)) := by
  obtain ⟨hg, ha⟩ := gap_antitone ho hf hm h
  refine ⟨hg, fun _ ht ↦ gap_nonneg ht, ha, gap_limit h.1 ha,
    fun _ ht hz ↦ (stationary ho hf hm h ht hz).2, ?_⟩
  intro t ht hd
  obtain ⟨h₁, h₂⟩ := angle ho hf hm h hK ht (hb _ hd)
  exact h₁.trans h₂

#print axioms gap_nonneg
#print axioms gap_antitone
#print axioms gap_limit
#print axioms stationary
#print axioms angle
#print axioms dissipation

end DefinableGradient.Cluster

