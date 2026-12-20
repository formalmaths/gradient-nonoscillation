module

public import DefinableGradient.FreezeIdentities

/-! # Radial projection and bounds on pairings -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Freezing
open Matrix Barrier.NoReturn

/-- Lemma 3.11 (nri:freezing, eq:disk:perp), subtract the perpendicular
projection. The scalar bound is the Cauchy–Schwarz estimate after cancellation. -/
theorem split {k : ℕ} (v q : Point k) (hv : v ≠ 0) (π₀ : Mat k)
    (hp : π₀ = 1 - ‖v‖ ^ (-2 : ℝ) • vecMulVec v.ofLp v.ofLp) :
    ∃ c : ℝ, q = toEuclideanLin π₀ q + c • v ∧ |c| * ‖v‖ ^ 2 ≤ ‖v‖ * ‖q‖ := by
  have hd : dotProduct v.ofLp q.ofLp = ⟪v, q⟫ := by
    rw [PiLp.inner_apply]
    simp only [dotProduct, Real.inner_apply]
  have hact : toEuclideanLin (vecMulVec v.ofLp v.ofLp) q = ⟪v, q⟫ • v := by
    apply PiLp.ext
    intro i
    change (vecMulVec v.ofLp v.ofLp *ᵥ q.ofLp) i = _
    rw [vecMulVec_mulVec,hd]
    exact mul_comm _ _
  have hn := norm_pos_iff.mpr hv
  refine ⟨(‖v‖ ^ 2)⁻¹ * ⟪v, q⟫,?_,?_⟩
  · rw [hp,Real.rpow_neg (norm_nonneg _),Real.rpow_two,map_sub,LinearMap.sub_apply,
      Rotation.act_one,map_smul,LinearMap.smul_apply,hact,smul_smul,sub_add_cancel]
  · rw [abs_mul,abs_of_pos (by positivity : 0 < (‖v‖ ^ 2)⁻¹),mul_right_comm,
      inv_mul_cancel₀ (by positivity),one_mul]
    exact abs_real_inner_le_norm _ _

/-- Lemma 3.11 (nri:freezing, eq:disk:perp), one metric pairing. -/
theorem pairing {d : ℕ} {x y : Point d} {M : Mat d} {B H K : ℝ}
    (hx : ‖x‖ ≤ B) (hm : ‖M‖ ≤ H) (hy : ‖y‖ ≤ K) :
    |⟪x, chartAction M y⟫| ≤ B * (H * K) := by
  have hb := (norm_nonneg _).trans hx
  have hh := (norm_nonneg _).trans hm
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul hx ((chart_action_bound _ _).trans (by gcongr)) (norm_nonneg _) hb)

/-- Lemma 3.11 (nri:freezing), applying the bound for the derivative
to the unit test pair's first component. -/
theorem unit_apply {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {L : E →L[ℝ] F} {A : ℝ} {b : E}
    (hl : ‖L‖ ≤ A) (hb : ‖b‖ ≤ 1) : ‖L b‖ ≤ A :=
  (L.le_opNorm b).trans ((mul_le_of_le_one_right (norm_nonneg _) hb).trans hl)

#print axioms split
#print axioms pairing
#print axioms unit_apply

end DefinableGradient.NormalChart.Freezing
