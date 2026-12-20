module

public import DefinableGradient.FreezeDerivative
public import DefinableGradient.BlockUniform
public import DefinableGradient.FrameUniform

/-! # Bounds from the compact half-radius ball -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Freezing
open Matrix Barrier.NoReturn

open BlockRanks.ReducedChart
variable (C : Normal)

/-- Lemma 3.11 (nri:freezing, eq:disk:frame-bound), a single bound
for the graph differential, the metric, its inverse and the normal frame. -/
theorem frame_bound :
    ∃ A : ℝ, 2 ≤ A ∧ ∀ u ∈ C.U, ‖C.P u‖ ≤ C.ε / 2 →
      ‖fderiv ℝ C.P u‖ + ‖C.M (C.P u)‖ + ‖(C.M (C.P u))⁻¹‖ + ‖C.N u‖ ≤ A := by
  have hs : Metric.closedBall (0 : Point (dim C.m C.k)) (C.ε / 2) ⊆ Metric.ball 0 C.ε :=
    Metric.closedBall_subset_ball (half_lt_self C.flow.hε.1)
  obtain ⟨c,hc,hl⟩ := half_ball_lower C.flow.hε.1 C.flow.continuousM C.flow.metric
  obtain ⟨B,hB⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn
    (C.flow.continuousM.mono hs)
  obtain ⟨K,hK⟩ := C.graph.2.2
  refine ⟨max 2 (1 + K + B + c⁻¹ + (Real.sqrt c)⁻¹),le_max_left _ _,?_⟩
  intro u hu hp
  have hz : C.P u ∈ Metric.closedBall 0 (C.ε / 2) := by
    rwa [Metric.mem_closedBall,dist_zero_right]
  have hd : ‖fderiv ℝ C.P u‖ ≤ 1 + K := by
    apply norm_fderiv_le_of_lip' ℝ (by positivity)
    filter_upwards [C.base.1.mem_nhds hu] with w hw
    have hh := hK.dist_le_mul w hw u hu
    rw [dist_eq_norm,dist_eq_norm] at hh
    rw [C.position.2 w hw,C.position.2 u hu]
    change ‖concatenate w (C.h w) - concatenate u (C.h u)‖ ≤ (1 + K) * ‖w - u‖
    rw [Fourth.cat_sub,add_mul,one_mul]
    refine le_trans ?_ (add_le_add le_rfl hh)
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),Fourth.norm_cat,add_sq]
    linarith only [show 0 ≤ 2 * ‖w-u‖ * ‖C.h w - C.h u‖ by positivity]
  have hi := (frame_coercive_inverse (C.M (C.P u)) (inv_pos.mpr hc)
    (by rw [inv_inv]; exact hl _ hz)).2
  have hn : ‖C.N u‖ ≤ (Real.sqrt c)⁻¹ := by
    rw [l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    apply (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hc)).mpr
    have hv := frame_energy _ _ (C.normalFrame _ hu).2 v
    have hi' := Real.sqrt_le_sqrt ((hl _ hz _).trans_eq hv)
    rw [Real.sqrt_mul hc.le,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)] at hi'
    exact hi'
  exact (add_le_add (add_le_add (add_le_add hd (hB _ hz)) hi) hn).trans (le_max_right _ _)

/-- Lemma 3.11 (nri:freezing), the chart differential in the small tube. -/
theorem chart_bound {u : Point C.m} {v : Point C.k} {A : ℝ}
    (h : (u, v) ∈ C.T) (ha : 2 ≤ A) (hb : ‖fderiv ℝ C.P u‖ + ‖C.N u‖ ≤ A)
    (hs : ‖v‖ * ‖fderiv ℝ C.N u‖ ≤ 1) :
    ‖pairJac C.Φ u v‖ ≤ 2 * A := by
  have ha' : 0 < A := by linarith
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  obtain ⟨⟨b,q⟩,rfl⟩ := (unpack C.m C.k.val).symm.surjective z
  change ‖toEuclideanLin (pairJac C.Φ u v) (concatenate b q)‖ ≤ 2 * A * ‖concatenate b q‖
  rw [chart_apply C h,frozen,columns_action,jacobian,LinearEquiv.apply_symm_apply]
  have hq : ‖q‖ ≤ ‖concatenate b q‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),Fourth.norm_cat]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have h₁ := Fourth.norm_first b q
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  refine (add_le_add (add_le_add ((fderiv ℝ C.P u).le_opNorm b) (chart_action_bound _ _))
    (chart_action_bound _ _)).trans ?_
  calc
    _ ≤ ‖fderiv ℝ C.P u‖ * ‖concatenate b q‖ + ‖C.N u‖ * ‖concatenate b q‖ +
        (‖fderiv ℝ C.N u‖ * ‖concatenate b q‖) * ‖v‖ := by
      have hd := (fderiv ℝ C.N u).le_opNorm b
      gcongr
      exact hd.trans (by gcongr)
    _ = (‖fderiv ℝ C.P u‖ + ‖C.N u‖ + ‖v‖ * ‖fderiv ℝ C.N u‖) * ‖concatenate b q‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

#print axioms frame_bound
#print axioms chart_bound

end DefinableGradient.NormalChart.Freezing
