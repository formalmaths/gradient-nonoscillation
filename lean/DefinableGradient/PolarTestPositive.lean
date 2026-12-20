module

public import DefinableGradient.PolarTestSlope

/-! # Width variation or a positive lower bound -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.PolarTests
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits FrameWeighted

variable (C : Data) {W O : Set (Point C.m)} {a : Point C.m → ℝ}
    {R p τ : ℝ} {t : ℝ} {b : Point C.m}

/-- Lemma 4.4 (lem:polar-type, eq:polar-positive).
In the large slope case use the opposite direction over one radius,
where the width stays positive. In the small slope case use the
operator bound on the convex ball. -/
theorem positive (hw : W ∈ C.baseFamily) (ho : IsOpen W)
    (hd : C.S.DefScalar W a) (hc : ContDiffOn ℝ 1 a W)
    (ha : ∀ y ∈ W, 0 < a y) (hR : 1 < R) (hτ : 0 < τ) :
    ∃ G ∈ C.exterior, G ⊆ C.positiveTimes ∧ ∀ t ∈ G, ball C t R ⊆ W ∧
      ((∀ b ∈ ball C t R, |a b - a (C.B t)| ≤ (C.m + 1 : ℝ) * R * τ * C.ρ t) ∨
        (∀ b ∈ ball C t R, τ * C.ρ t < a b)) := by
  have hr := zero_lt_one.trans hR
  obtain ⟨G,hG,hsub,h⟩ := slope C hw ho hd hc (show 0 < R + 1 by positivity) hτ
  refine ⟨G,hG,hsub,?_⟩
  intro t ht
  have hρ : 0 < C.ρ t := (hsub ht).2
  obtain ⟨hs,hslope⟩ := h t ht
  have hle : ball C t R ⊆ ball C t (R+1) :=
    Metric.closedBall_subset_closedBall (by
      rw [add_mul,one_mul]
      exact le_add_of_nonneg_right hρ.le)
  have hW := hle.trans hs
  refine ⟨hW,?_⟩
  rcases hslope with hsmall|⟨i,v,hv,l,hl,hlarge⟩
  · left
    intro b hb
    have hf : ∀ x ∈ ball C t R, DifferentiableAt ℝ a x :=
      fun x hx ↦ (hc.contDiffAt (ho.mem_nhds (hW hx))).differentiableAt one_ne_zero
    have h' := (convex_closedBall (C.B t) (R * C.ρ t)).norm_image_sub_le_of_norm_fderiv_le
      hf (fun x hx ↦ hsmall x (hle hx)) (Metric.mem_closedBall_self (mul_pos hr hρ).le) hb
    rw [Real.norm_eq_abs] at h'
    have hb' := Metric.mem_closedBall.mp hb
    rw [dist_eq_norm] at hb'
    exact h'.trans ((mul_le_mul_of_nonneg_left hb' (by positivity)).trans_eq (by ring))
  · right
    intro b hb
    have hv' : ‖-v‖ = 1 := by
      rcases hv with rfl|rfl <;> simp
    have hball : Metric.closedBall b (C.ρ t) ⊆ ball C t (R+1) := by
      intro y hy
      apply Metric.mem_closedBall.mpr
      refine (dist_triangle y b (C.B t)).trans ?_
      rw [add_mul,one_mul,add_comm (R * C.ρ t)]
      exact add_le_add (Metric.mem_closedBall.mp hy) (Metric.mem_closedBall.mp hb)
    obtain ⟨hx,z,hz,he⟩ := Width.ball_mean ho hc hv' hρ (hball.trans hs)
    have h₁ := hlarge.trans_le (hl.2 (mem_image_of_mem _ (hball hz)))
    have h₂ := ha _ (hs (hball hx))
    have h₃ := mul_lt_mul_of_pos_left h₁ hρ
    rw [D,map_neg] at he
    unfold D at h₃
    linarith only [he,h₂,h₃]

#print axioms positive

end DefinableGradient.Excursions.PolarTests
