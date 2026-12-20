module

public import DefinableGradient.ReturnExclusionFieldFamily
import Mathlib.Tactic.Linarith

/-! # Proposition 6.8 (prop:return), the open sets and sphere error estimate -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C)

/-- Proposition 6.8 (prop:return), the open set W₀. Continuity of
the ambient metric at zero bounds its norm on a ball. The preimage
under P is definable, open and retained by the base family. -/
theorem metric_bound :
    ∃ M : ℝ, C.H ≤ M ∧ ∃ W ∈ C.baseFamily, IsOpen W ∧ ∀ x ∈ W, ‖C.M (C.P x)‖ ≤ M := by
  have hc := C.flow.continuousM.continuousAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self C.flow.hε.1))
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hc 1 one_pos
  have hp := Barrier.NoReturn.position C.toNormal
  let W := C.U ∩ C.P ⁻¹' Metric.ball 0 δ
  have hw : W ∈ C.baseFamily := by
    refine ⟨inter_subset_left,C.S.defSet_ball_preimage hp.2 0 _ hδ,
      C.time.upward (C.limit _ hδ) ?_ (fun _ h ↦ C.time.domain C.visits.1 h.1)⟩
    intro t ht
    refine ⟨ht.1,(C.tube.1 (C.coords _ ht.1).1).1,?_⟩
    change C.P (C.B t) ∈ Metric.ball 0 δ
    rw [Metric.mem_ball,dist_eq_norm]
    exact ht.2
  refine ⟨max C.H (1 + ‖C.M 0‖),le_max_left _ _,W,hw,
    hp.1.continuousOn.isOpen_inter_preimage C.base.1 Metric.isOpen_ball,?_⟩
  intro x hx
  have h := hd (Metric.mem_ball.mp (show C.P x ∈ Metric.ball 0 δ from hx.2))
  rw [dist_eq_norm] at h
  exact (norm_le_norm_sub_add _ _).trans
    ((add_le_add_left h.le _).trans (le_max_right _ _))

#print axioms metric_bound

/-- Proposition 6.8 (prop:return), eq:return-field-error. Take
the interior of the retained polar set in Lemma 4.7(iv), cancel the
strictly positive radial coordinate, and enlarge the constant to H. -/
theorem field_error :
    ∃ k M : ℝ, C.H ≤ k ∧ C.H ≤ M ∧ ∃ O ∈ C.polarFamily, IsOpen O ∧ O ⊆ smallDomain C ∧
    ∃ W ∈ C.baseFamily, IsOpen W ∧ (∀ x ∈ W, ‖C.M (C.P x)‖ ≤ M) ∧
    ∀ t ∈ sphere C, t.1 ∈ O →
      let s := t.1 (Fin.last C.m)
      let b := OMinimal.fstCoord C.m 1 t.1
      let χ := ‖t.1‖ ^ ((C.β : ℝ) - 1)
      ‖L.ePar t‖ + ‖L.ePerp t‖ ≤
        k * s * (‖fderiv ℝ C.N b (L.b t)‖ + χ * ‖L.Y t‖) +
          k * (χ + ‖fderiv ℝ C.N b‖) * ‖L.p t‖ := by
  obtain ⟨_,ht,_⟩ := families C L
  obtain ⟨κ,hκ,V,hV,hs,h,_⟩ := Comparison.estimates C L
  obtain ⟨M,hM,W,hW,ho,hb⟩ := metric_bound C
  refine ⟨max C.H κ,M,le_max_left _ _,hM,interior V,ht.interior_mem hV,
    isOpen_interior,interior_subset.trans hs,W,hW,ho,hb,?_⟩
  intro t ht' hy s b χ
  have hp : 0 < s := ht'.1.1.2
  have hx : 0 ≤ χ := Real.rpow_nonneg (norm_nonneg _) _
  have he : κ * s * (χ + ‖fderiv ℝ C.N b‖) * s⁻¹ =
      κ * (χ + ‖fderiv ℝ C.N b‖) := by
    rw [mul_right_comm κ s,mul_assoc,mul_inv_cancel₀ hp.ne',mul_one]
  have hk := le_max_right C.H κ
  refine (h t ht' (interior_subset hy)).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hp.le)
      (add_nonneg (norm_nonneg _) (mul_nonneg hx (norm_nonneg _)))
  · rw [he]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hk (add_nonneg hx (norm_nonneg _))) (norm_nonneg _)

#print axioms field_error

end DefinableGradient.Polar.Exclusion

