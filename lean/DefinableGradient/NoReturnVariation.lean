module

public import DefinableGradient.NoReturnRow

/-! # Metric and chart variation on the fibers -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Barrier.NoReturn
open NormalChart OMinimal Formula Minimum

open Matrix
variable (C : Normal) {b : Point C.m} {y : Point C.k}

/-- Lemma 2.59 (nri:s2:noreturn, nri:s2:fiber-metric), application of the annular bound
with center P(b) in the punctured physical domain. -/
theorem fiber_metric (hb : b ∈ base C) (hy : ‖y‖ ≤ radius C b) :
    ‖C.M (chartMap C (concatenate b y)) - C.M (C.P b)‖ ≤
      C.L * ‖C.P b‖ ^ ((C.β : ℝ)-1) * ‖C.N b‖ * ‖y‖ := by
  obtain ⟨hz,hδ⟩ := radius_ball C b hb y hy
  have hp := C.position.1 hb.1
  have he : ‖C.P b‖ < C.ε := by simpa only [Metric.mem_ball,dist_zero_right] using hp
  have hq : 0 < ‖C.P b‖ := norm_pos_iff.mpr hb.2.2
  have hm := C.flow.annular ⟨C.P b,hp⟩ ⟨chartMap C (concatenate b y),C.flow.domain hz.2⟩
    (by rwa [sub_zero]) (by rwa [sub_zero])
    (by rw [sub_zero,norm_sub_rev,mul_comm]; exact (le_div_iff₀ two_pos).mp hδ)
  simp only [sub_zero] at hm
  rw [norm_sub_rev,mul_assoc]
  refine hm.trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg C.flow.hL.le (Real.rpow_nonneg hq.le _)))
  have h := C.expression _ hz.1.1
  change C.Φ (unpack _ _ (concatenate b y)) = _ at h
  simp only [unpack_cat] at h
  rw [norm_sub_rev]
  simp only [chartMap,Function.comp_apply,unpack_cat,h,add_sub_cancel_left]
  exact chart_action_bound _ _

/-- Lemma 2.59 (nri:s2:noreturn), variation from the zero section at every
point of D. The only surviving term is DN(b)[v] y. -/
theorem fiber_derivative (hz : concatenate b y ∈ disk C) :
    ‖derMatrix C (concatenate b y) - derMatrix C (concatenate b 0)‖ ≤
      ‖fderiv ℝ C.N b‖ * ‖y‖ := by
  have hb : b ∈ base C := by
    have h : fstCoord _ _ (concatenate b y) ∈ base C := hz.1.2
    rwa [fstCoord_concat] at h
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  obtain ⟨⟨v,w⟩,rfl⟩ := (unpack C.m C.k.val).symm.surjective z
  change ‖toEuclideanLin (_ - _) (concatenate v w)‖ ≤ _ * ‖concatenate v w‖
  erw [map_sub,LinearMap.sub_apply]
  erw [der_action C (concatenate b y) (concatenate v w),
    der_action C (concatenate b 0) (concatenate v w),variation C hz,
    variation C ((domain C).2.2.2.2 b hb),map_zero,add_zero,add_sub_add_right_eq_sub,
    add_sub_cancel_left]
  have h := ((fderiv ℝ C.N b).le_opNorm v).trans
    (mul_le_mul_of_nonneg_left (Fourth.norm_first v w) (norm_nonneg _))
  exact (chart_action_bound _ _).trans ((mul_le_mul_of_nonneg_right h (norm_nonneg y)).trans_eq
    (mul_right_comm _ _ _))

#print axioms fiber_metric
#print axioms fiber_derivative

end DefinableGradient.Barrier.NoReturn
