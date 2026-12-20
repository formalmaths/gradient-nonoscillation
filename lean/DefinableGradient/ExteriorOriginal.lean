module

public import DefinableGradient.ExteriorOriginalBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Lemma 7.4 (lem:exterior-decay), metric extension after inversion -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace DefinableGradient
open Exterior

/-- Lemma 7.4 (lem:exterior-decay). First establish
the separate definability, regularity and differential identities of
j, Q and u. Form the pulled-back metric and its difference from the
identity. The decay bounds give continuity at zero and the derivative
bound along each short segment, with the original constant 18L. -/
theorem exterior_decay_original : ExteriorDecayStatement := by
  intro S n R L β hR hL hβ E M hc hm hp hdec B V j Q hj hq N hn he
  let H := fun y ↦ M (j y) - 1
  have hV : S.DefSet V := S.difference (S.defBall _ (inv_pos.mpr hR)) (S.defSingleton _)
  have ho : IsOpen V := Metric.isOpen_ball.sdiff isClosed_singleton
  have hv : ∀ y ∈ V, y ≠ 0 := fun _ h ↦ h.2
  obtain ⟨hjd,hQd,_,hjc,hQc,_,hchart⟩ := chart_data hV ho hv hq
  have hd := Exterior.metric_def hR hm hj hjd hQd hn he
  have hM := hc.comp hjc hj
  have hH : ContDiffOn ℝ 1 H V := hM.sub contDiffOn_const
  have hN : ContDiffOn ℝ 1 N V := ((hQc.mul hM).mul hQc).congr he
  have hpos := exterior_decay_positive hp j Q N hj (fun y hy ↦ (hq y hy).2) hn he
  have hb := decay_bounds hL hc hdec ho hv hj hq (fun y hy ↦ (hchart y hy).2.2.2.1) he
  have hcont : ContinuousOn N B :=
    exterior_continuous hβ.1 hc.continuousOn (fun x hx ↦ (hdec x hx).1) hj hq hn he
  have hder (y) (hy : y ∈ V) : ‖fderiv ℝ N y‖ ≤ 9 * L * ‖y‖ ^ (β - 1) := by
    obtain ⟨_,_,hB,hDH,heq,hDQ,hDu⟩ := hb y hy
    have hnh := ho.mem_nhds hy
    have hdif : N =ᶠ[𝓝 y] fun v ↦ (Q * H * Q) v + 1 := by
      filter_upwards [hnh] with v hv'
      exact sub_eq_iff_eq_add.mp (hb v hv').1
    have hqd := (hQc.differentiableOn one_ne_zero).differentiableAt hnh
    have hhd := (hH.differentiableOn one_ne_zero).differentiableAt hnh
    have hD := (((hqd.mul hhd).mul hqd).hasFDerivAt.add_const (1 : Mat n)).congr_of_eventuallyEq
      hdif
    have hu := (reflection_identities (hv y hy) _ (hq y hy).2).2.2
    calc
      ‖fderiv ℝ N y‖ = ‖fderiv ℝ (Q * H * Q) y‖ := by rw [hD.fderiv]
      _ ≤ 2 * ‖fderiv ℝ Q y‖ * ‖H y‖ + ‖fderiv ℝ H y‖ := conjugate_bound hqd hhd hu
      _ ≤ 2 * (4 * ‖y‖⁻¹) * (L * ‖y‖ ^ β) + L * ‖y‖ ^ (β - 1) :=
        add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left (hDQ.trans hDu) (by norm_num))
          hB (norm_nonneg _) (by positivity)) (hDH.trans_eq heq)
      _ = _ := by rw [Real.rpow_sub (norm_pos_iff.mpr (hv y hy)),Real.rpow_one]; ring
  exact ⟨⟨hcont,hd⟩,hpos,exterior_decay_segment hL hβ N hN hder⟩

#print ExteriorDecayStatement
#check @exterior_decay_original
#print axioms exterior_decay_original

end DefinableGradient
