module

public import DefinableGradient.VisitCostLocal
public import DefinableGradient.NoReturnCurve

/-! # The local radius and the two image diameters -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits.Cost
open Matrix OMinimal Formula Minimum Time NormalChart Blocks ScalarCounts

variable (C : Width) {p : ℕ+} {K c R τ s t : ℝ} {O H : Set ℝ}
  {z : ℝ → Point C.k} {j : ℝ → Point p} {α : Point p} {W : ℝ → ℝ}
  {f : Point (dim C.m C.k) → Point p}

/-- Lemma 3.37 (nri:debit, eq:s3-local-result).
Choose the radius before the desired cost error. For the latter,
use the tolerance λ/(2(c+Rpl)) on the whole interval. -/
theorem local_result (hc : 0 < c) (hr : 0 < R) (ho : IsOpen O)
    (hz : ContDiffOn ℝ 1 z O) (hj : ContDiffOn ℝ 1 j O)
    (hvel : ∀ t ∈ O, deriv j t = f (C.x t))
    (hH : H ⊆ O) (hw : ∀ s ∈ H, ∀ t ∈ H, s ≤ t → Icc s t ⊆ H →
      W t - W s ≤ -c * (∫ b in s..t, ‖deriv z b‖) + R * (∫ b in s..t, ‖deriv j b‖))
    (herr : ∀ τ : ℝ, 0 < τ → ∃ D ∈ C.𝓓, ∀ s ∈ D ∩ H, ∀ t ∈ D ∩ H,
      ‖j s - α‖ + ‖z s - profile C s‖ ≤ τ ∧ (s ≤ t → Icc s t ⊆ D ∩ H → W t - W s ≤ τ))
    {Γ : Set (Point C.k)} (hsign : ∀ w ∈ Metric.closedBall (0 : Point C.k) K \ Γ,
      ∃ U ∈ C.𝓓, ∃ l : ℕ+, ∃ θ : ℝ, 0 < θ ∧ ∀ s ∈ H, ∀ t ∈ H, s ≤ t →
      Icc s t ⊆ U ∩ H → sSup ((fun r ↦ ‖profile C r - w‖) '' Icc s t) < θ →
      Icc s t ∈ PieceBlocks C.J C.x (cells f) l) :
    ∀ w ∈ Metric.closedBall (0 : Point C.k) K \ Γ, ∃ θ : ℝ, 0 < θ ∧
      ∀ r : ℝ, 0 < r → ∃ D ∈ C.𝓓, ∀ s ∈ H, ∀ t ∈ H ∩ Ici s,
      Icc s t ⊆ D ∩ H →
      sSup ((fun b ↦ ‖profile C b - w‖) '' (Icc s t ∩ H)) < θ →
      W t - W s ≤ r - c * ‖profile C t - profile C s‖ := by
  intro w hw'
  obtain ⟨U,hU,l,θ,hθ,hblocks⟩ := hsign _ hw'
  refine ⟨θ,hθ,?_⟩
  intro r hr'
  let B := 2 * (c + R * p.val * l.val)
  have hB : 0 < B := by unfold B; positivity
  have htau := div_pos hr' hB
  obtain ⟨D,hD,h⟩ := herr _ htau
  refine ⟨_,C.time.inter hU hD,?_⟩
  rintro s hs t ⟨ht,hst⟩ hi hsup
  have h₁ : Icc s t ⊆ H := hi.trans inter_subset_right
  have h₂ : Icc s t ⊆ U ∩ H := fun _ hb ↦ ⟨(hi hb).1.1,(hi hb).2⟩
  have h₃ : Icc s t ⊆ D ∩ H := fun _ hb ↦ ⟨(hi hb).1.2,(hi hb).2⟩
  rw [inter_eq_self_of_subset_left h₁] at hsup
  have hI := hblocks s hs t ht hst h₂ hsup
  obtain ⟨hx,hy⟩ := local_cost C hc hr ho hz hj hvel hst (h₁.trans hH) htau hI
    (fun b hb ↦ (h b (h₃ hb) b (h₃ hb)).1) (hw _ hs _ ht hst h₁)
  exact (hx.trans hy).trans_eq (by
    change -c * ‖profile C t - profile C s‖ + B * (r / B) = _
    rw [mul_div_cancel₀ _ hB.ne']
    ring)

/-- Lemma 3.37 (nri:debit), continuity of u on the given subset of visits. -/
theorem profile_continuous (hH : H ⊆ C.𝓙) : ContinuousOn (profile C) H := by
  have h := (Barrier.NoReturn.visits_data C.toNormal).2.continuousOn.mono hH
  have hm : MapsTo C.B H C.U := fun _ ht ↦ (C.tube.1 (C.coords _ (hH ht)).1).1
  exact ((C.width.1.continuousOn.comp h.fst hm).inv₀
    (fun _ ht ↦ (C.width.2.1 _ (hm ht)).ne')).smul h.snd

/-- Lemma 3.37 (nri:debit, nri:r3:debit), transfer a uniform pointwise
error to the larger of the two image diameters. -/
theorem diameters (hu : ContinuousOn (profile C) (Icc s t)) (ht : 0 < τ)
    (h : ∀ b ∈ Icc s t, ‖z b - profile C b‖ ≤ τ) :
    displacement C z s t ≤ Metric.diam (profile C '' Icc s t) + 2 * τ := by
  have hb := (isCompact_Icc.image_of_continuousOn hu).isBounded
  refine max_le (le_add_of_nonneg_right (by positivity)) ?_
  apply Metric.diam_le_of_forall_dist_le (add_nonneg Metric.diam_nonneg (by positivity))
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have hxy := Metric.dist_le_diam_of_mem hb (mem_image_of_mem (profile C) hx)
    (mem_image_of_mem (profile C) hy)
  have hh (b) (hb : b ∈ Icc s t) : dist (z b) (profile C b) ≤ τ := by
    rw [dist_eq_norm]; exact h _ hb
  linarith [hh x hx,hh y hy,dist_triangle (z x) (profile C x) (z y),
    dist_triangle_right (profile C x) (z y) (profile C y)]

#print axioms local_result
#print axioms profile_continuous
#print axioms diameters

end DefinableGradient.Visits.Cost
