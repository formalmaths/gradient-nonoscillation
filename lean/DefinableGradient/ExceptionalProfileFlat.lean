module

public import DefinableGradient.ExceptionalProfileHorizontal
public import DefinableGradient.ExceptionalProfileLimit
public import DefinableGradient.ClearanceWidth
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Persistence and the graph remainder -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.ExceptionalProfile
open Matrix OMinimal Formula Minimum Time FrameRows

variable (C : Width) {O : Set (Point C.m)} {K H : ℝ} {A : Mat C.k}
  {R : Matrix (Fin C.k) (Fin C.m) ℝ}
  {τ : ℝ}

/-- Lemma 3.35(ii) (nri:r3:good, eq:s3-flat). Apply persistence to
the simultaneous limits and the relative width estimate on the same ball. -/
theorem flat (hH : 1 ≤ H) (hl : ∀ δ : ℝ, 0 < δ → ∃ D ∈ C.family, D ⊆ O ∧ ∀ y ∈ D,
      ‖vertical C y - A‖ + ‖jacobian C.h y - R‖ < δ)
    (ht : 0 < τ) :
    ∃ D ∈ C.𝓓, D ⊆ C.𝓙 ∩ C.B ⁻¹' O ∧ ∀ t ∈ D,
      ∀ y ∈ Metric.closedBall (C.B t) (H * C.a (C.B t)),
        y ∈ O ∧ ‖jacobian C.h y - R‖ < τ ∧ ‖vertical C y - A‖ < τ ∧
          |C.a y - C.a (C.B t)| < τ * C.a (C.B t) := by
  obtain ⟨E,hE,hs,he⟩ := hl _ ht
  have hh := zero_lt_one.trans_le hH
  obtain ⟨V,hV,hv⟩ := C.persistence_original _ hh E hE
  obtain ⟨W,hW,hw⟩ := C.width_control hh (half_pos ht)
  refine ⟨_,C.time.inter hE.2.2 (C.time.inter hV.2.2 hW.2.2),
    fun t h ↦ ⟨h.1.1,hs h.1.2⟩,?_⟩
  intro t h y hy
  have hye := hv _ h.2.1.2 hy
  have hd := he y hye
  refine ⟨hs hye,(le_add_of_nonneg_left (norm_nonneg _)).trans_lt hd,
    (le_add_of_nonneg_right (norm_nonneg _)).trans_lt hd,?_⟩
  exact (hw _ h.2.2.2 _ hy).2.1.trans_lt
    (mul_lt_mul_of_pos_right (half_lt_self ht) (C.width.2.1 _ (hE.1 h.1.2)))

/-- Lemma 3.35(ii) (nri:r3:good, eq:s3-remainder). Mean value
inequality on the closed ball with derivative frozen at the center. -/
theorem remainder (hH : 1 ≤ H) (hO : O ∈ C.family) (ht : 0 < τ)
    {x z : Point C.m} (hx : x ∈ O)
    (hf : ∀ y ∈ Metric.closedBall x (H * C.a x),
      y ∈ O ∧ ‖jacobian C.h y - R‖ < τ ∧ ‖vertical C y - A‖ < τ ∧
      |C.a y - C.a x| < τ * C.a x)
    (hz : z ∈ Metric.closedBall x (H * C.a x)) :
    ‖C.h z - C.h x - toEuclideanLin (jacobian C.h x) (z - x)‖ ≤ 2 * τ * H * C.a x := by
  have ha := C.width.2.1 _ (hO.1 hx)
  have hc : x ∈ Metric.closedBall x (H * C.a x) :=
    Metric.mem_closedBall_self (mul_nonneg (zero_le_one.trans hH) ha.le)
  have hd (y) (hy : y ∈ Metric.closedBall x (H * C.a x)) :
      ‖fderiv ℝ C.h y - fderiv ℝ C.h x‖ ≤ 2 * τ := by
    rw [← Foot.jac_sub_norm]
    have hh := norm_sub_le (jacobian C.h y - R) (jacobian C.h x - R)
    rw [sub_sub_sub_cancel_right] at hh
    linarith [(hf _ hy).2.1,(hf _ hc).2.1]
  have hm := (convex_closedBall x (H * C.a x)).norm_image_sub_le_of_norm_fderiv_le'
    (fun y hy ↦ (C.graph.1.contDiffAt
      (C.base.1.mem_nhds (hO.1 (hf _ hy).1))).differentiableAt (by norm_num)) hd hc hz
  rw [jacobian,LinearEquiv.apply_symm_apply,mul_assoc (2 * τ)]
  rw [Metric.mem_closedBall,dist_eq_norm] at hz
  exact hm.trans (mul_le_mul_of_nonneg_left hz (by positivity))

#print axioms flat
#print axioms remainder

end DefinableGradient.NormalChart.ExceptionalProfile
