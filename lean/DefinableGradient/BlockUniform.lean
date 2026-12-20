module

public import DefinableGradient.BlockRegion
public import DefinableGradient.BlockRotate
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith

/-! # Uniform chart bounds for the proof of Theorem 2.22 -/
@[expose] public section
noncomputable section
open Set Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace DefinableGradient.BlockRanks.ReducedChart
open NormalChart

/-- Theorem 2.22 (eq:return-chart-uniform). Minimize the metric quadratic form
over the closed half-radius ball times the unit sphere, then use homogeneity. -/
theorem half_ball_lower {d : ℕ} {ε : ℝ} {M : Point d → Mat d} (he : 0 < ε)
    (hc : ContinuousOn M (Metric.ball 0 ε)) (hm : MetricValues (Metric.ball 0 ε) M) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ Metric.closedBall (0 : Point d) (ε / 2), ∀ v : Point d,
      c * ‖v‖ ^ 2 ≤ ⟪v, toEuclideanLin (M z) v⟫ := by
  let K := Metric.closedBall (0 : Point d) (ε / 2) ×ˢ Metric.sphere (0 : Point d) 1
  let q := fun w : Point d × Point d ↦ ⟪w.2, toEuclideanLin (M w.1) w.2⟫
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hb : MapsTo Prod.fst K (Metric.ball 0 ε) :=
    fun _ hw ↦ Metric.closedBall_subset_ball (half_lt_self he) hw.1
  have hq : ContinuousOn q K := by
    have hpair := (hc.comp continuous_fst.continuousOn hb).prodMk continuous_snd.continuousOn
    have hact :=
      (Matrix.continuous_uncurry_toEuclideanCLM (𝕜 := ℝ) (n := Fin d)).comp_continuousOn hpair
    have hlin : ContinuousOn (fun w : Point d × Point d ↦ toEuclideanLin (M w.1) w.2) K := by
      simp_rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
      exact hact
    exact continuous_snd.continuousOn.inner hlin
  have hp (w) (hw : w ∈ K) : 0 < q w := by
    have hn : ‖w.2‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hw.2
    have hne : w.2.ofLp ≠ 0 := by
      intro h
      have heq : w.2 = 0 := congrArg (WithLp.toLp 2) h
      simp [heq] at hn
    dsimp only [q]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    exact (hm _ (hb hw)).2.dotProduct_mulVec_pos hne
  obtain ⟨c, hcpos, hmin⟩ := hK.exists_forall_le' hq hp
  refine ⟨c, hcpos, fun z hz v ↦ ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hw : (z, ‖v‖⁻¹ • v) ∈ K := by
    refine ⟨hz, Metric.mem_sphere.mpr ?_⟩
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  have h := hmin _ hw
  dsimp only [q] at h
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← pow_two,
    inv_pow, inv_mul_eq_div] at h
  exact (le_div_iff₀ (sq_pos_of_pos hn)).mp h

/-- Theorem 2.22 (eq:return-frame). The normal columns form an orthonormal
family for the metric at the corresponding graph point. -/
theorem frame_energy {d k : ℕ} (M : Mat d) (N : Matrix (Fin d) (Fin k) ℝ)
    (h : N.transpose * M * N = 1) (v : Point k) :
    ⟪toEuclideanLin N v, toEuclideanLin M (toEuclideanLin N v)⟫ = ‖v‖ ^ 2 := by
  have he : toEuclideanLin N.transpose (toEuclideanLin M (toEuclideanLin N v)) = v := by
    apply WithLp.ofLp_injective
    change N.transpose *ᵥ (M *ᵥ (N *ᵥ v.ofLp)) = v.ofLp
    rw [mulVec_mulVec, mulVec_mulVec, h, one_mulVec]
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at he
  rw [← LinearMap.adjoint_inner_right, he, real_inner_self_eq_norm_sq]

#print axioms half_ball_lower
#print axioms frame_energy

variable (C : ReducedChart)

/-- Theorem 2.22 (eq:return-chart-uniform). Apply the compact lower bound
to every normal vector at the corresponding point in the restricted graph. -/
theorem frame_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ b ∈ C.W, ∀ v : Point C.k,
      let w := toEuclideanLin (C.chart.N b) v
      c * ‖w‖ ^ 2 ≤ ⟪w, toEuclideanLin (C.chart.M b) w⟫ ∧
      ⟪w, toEuclideanLin (C.chart.M b) w⟫ = ‖v‖ ^ 2 := by
  obtain ⟨G, hg, hf⟩ := rotate_local C.flow C.chart.R
  have he := C.chart.rotated_metric hg
  obtain ⟨c, hc, hbound⟩ := half_ball_lower hf.hε.1 hf.continuousM hf.metric
  refine ⟨c, hc, fun b hb v ↦ ⟨?_, frame_energy _ _ (C.chart.frame_eq b hb.1).2 v⟩⟩
  rw [he hb.1]
  exact hbound (C.chart.P b) (by rw [Metric.mem_closedBall, dist_zero_right]; exact hb.2.le) _

/-- Theorem 2.22 (eq:return-chart-uniform). Pass to the operator norm in the
frame estimate to obtain the bound by the reciprocal square root of c. -/
theorem uniform_frame_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ b ∈ C.W, ‖C.chart.N b‖ ≤ B := by
  obtain ⟨c, hc, h⟩ := C.frame_lower
  refine ⟨(Real.sqrt c)⁻¹, by positivity, fun b hb ↦ ?_⟩
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hc)).mpr
  have hi := Real.sqrt_le_sqrt ((h b hb v).1.trans_eq (h b hb v).2)
  rw [Real.sqrt_mul hc.le, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hi
  exact hi

/-- Theorem 2.22 (eq:return-chart-uniform). The graph map has a uniformly
bounded derivative by Lipschitz continuity of its final coordinates. -/
theorem graph_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ b ∈ C.W, ‖fderiv ℝ C.chart.P b‖ ≤ B := by
  obtain ⟨L, hL⟩ := C.chart.graph.2.2
  refine ⟨1 + L, by positivity, fun b hb ↦ ?_⟩
  apply norm_fderiv_le_of_lip' ℝ (by positivity)
  filter_upwards [C.chart.domains.1.mem_nhds hb.1] with u hu
  have he : ‖C.chart.P u - C.chart.P b‖ ^ 2 =
      ‖u - b‖ ^ 2 + ‖C.chart.h u - C.chart.h b‖ ^ 2 := by
    rw [C.chart.graph_eq _ hu, C.chart.graph_eq _ hb.1]
    change ‖concatenate u (C.chart.h u) - concatenate b (C.chart.h b)‖ ^ 2 = _
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp [concatenate, Fin.append_left, Fin.append_right]
  have hh := hL.dist_le_mul u hu b hb.1
  rw [dist_eq_norm, dist_eq_norm] at hh
  calc
    _ ≤ ‖u - b‖ + ‖C.chart.h u - C.chart.h b‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), he, add_sq]
      linarith only [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (norm_nonneg (u - b)))
        (norm_nonneg (C.chart.h u - C.chart.h b))]
    _ ≤ ‖u - b‖ + L * ‖u - b‖ := add_le_add le_rfl hh
    _ = _ := by rw [add_mul, one_mul]

/-- Theorem 2.22 (eq:return-chart-uniform). Enlarge H by the uniform frame and
graph derivative bounds and use the smaller distance for the remaining terms. -/
theorem uniform : ∃ K : ℝ, C.chart.H ≤ K ∧ ∀ b ∈ C.W,
    ‖C.chart.g b‖ + ‖(C.chart.g b)⁻¹‖ + ‖C.chart.N b‖ + ‖fderiv ℝ C.chart.P b‖ +
      C.Δ b * (‖iteratedFDeriv ℝ 2 C.chart.P b‖ + ‖fderiv ℝ C.chart.N b‖) ≤ K := by
  obtain ⟨B, hB, hN⟩ := C.uniform_frame_bound
  obtain ⟨D, hD, hP⟩ := C.graph_bound
  refine ⟨C.chart.H + B + D, by linarith, fun b hb ↦ ?_⟩
  have hΔ := mul_le_mul_of_nonneg_right (C.distance b hb).2
    (add_nonneg (norm_nonneg (iteratedFDeriv ℝ 2 C.chart.P b))
      (norm_nonneg (fderiv ℝ C.chart.N b)))
  linarith only [hΔ, hN b hb, hP b hb, C.chart.control b hb.1]

#print axioms frame_lower
#print axioms uniform_frame_bound
#print axioms graph_bound
#print axioms uniform

end DefinableGradient.BlockRanks.ReducedChart
