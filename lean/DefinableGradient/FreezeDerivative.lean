module

public import DefinableGradient.FreezeBlocks
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! # Differentiating the metric along the graph -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Freezing
open Matrix Barrier.NoReturn

variable (C : Normal) {u : Point C.m}

/-- Lemma 3.11 (nri:freezing, eq:disk:metric-quotient), annular estimate
on a sufficiently short positive line segment. -/
theorem quotient (hu : u ∈ C.U) (hp : C.P u ≠ 0) (b : Point C.m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo 0 δ, u + t • b ∈ C.U ∧
      2 * ‖C.P (u + t • b) - C.P u‖ ≤ ‖C.P u‖ ∧
      t⁻¹ * ‖(C.M ∘ C.P) (u + t • b) - (C.M ∘ C.P) u‖ ≤
        C.L * ‖C.P u‖ ^ ((C.β : ℝ) - 1) * t⁻¹ * ‖C.P (u + t • b) - C.P u‖ := by
  have hp' := norm_pos_iff.mpr hp
  have h₀ : Tendsto (fun t : ℝ ↦ u + t • b) (𝓝[>] 0) (𝓝 u) := by
    have ha : Continuous (fun t : ℝ ↦ u + t • b) := by fun_prop
    simpa only [zero_smul,add_zero] using
      (ha.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have h₁ := ((position C).1.continuousOn.continuousAt (C.base.1.mem_nhds hu)).tendsto.comp h₀
  have h₂ := (h₀.eventually (C.base.1.mem_nhds hu)).and
    (h₁.eventually (Metric.ball_mem_nhds _ (half_pos hp')))
  obtain ⟨δ,hδ,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h₂
  refine ⟨δ,hδ,fun t ht ↦ ?_⟩
  obtain ⟨hz,hz'⟩ := hs ht
  have hr : ‖C.P (u + t • b) - C.P u‖ < ‖C.P u‖ / 2 := by
    simpa only [Function.comp_apply,Metric.mem_ball,dist_eq_norm] using hz'
  have hr' : 2 * ‖C.P (u + t • b) - C.P u‖ ≤ ‖C.P u‖ := by linarith
  refine ⟨hz,hr',?_⟩
  have hx := C.position.1 hu
  have hx' : ‖C.P u‖ < C.ε := by simpa only [Metric.mem_ball,dist_zero_right] using hx
  have hm := C.flow.annular ⟨_,hx⟩ ⟨_,C.position.1 hz⟩
    (by rwa [sub_zero]) (by rwa [sub_zero]) (by rw [sub_zero,norm_sub_rev]; exact hr')
  simp only [sub_zero] at hm
  rw [norm_sub_rev,norm_sub_rev (C.P _),mul_right_comm _ t⁻¹,mul_comm _ t⁻¹]
  exact mul_le_mul_of_nonneg_left hm (inv_pos.mpr ht.1).le

/-- Lemma 3.11 (nri:freezing, it:disk:metric-derivative), the two
directional limits followed by the operator norm inequality. -/
theorem derivative (hc : ContDiffOn ℝ 1 (C.M ∘ C.P) C.U)
    (hu : u ∈ C.U) (hp : C.P u ≠ 0) :
    ‖fderiv ℝ (C.M ∘ C.P) u‖ ≤ C.L * ‖C.P u‖ ^ ((C.β : ℝ) - 1) * ‖fderiv ℝ C.P u‖ := by
  have h₁ := (hc.contDiffAt (C.base.1.mem_nhds hu)).differentiableAt one_ne_zero
  have h₂ := ((position C).1.contDiffAt (C.base.1.mem_nhds hu)).differentiableAt (by norm_num)
  have h₀ := C.flow.hL
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro b
  obtain ⟨δ,hδ,hs⟩ := quotient C hu hp b
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((fderiv ℝ C.P u).le_opNorm b) (by positivity))
  apply le_of_tendsto_of_tendsto
    (h₁.hasFDerivAt.hasLineDerivAt b).tendsto_slope_zero_right.norm
    ((h₂.hasFDerivAt.hasLineDerivAt b).tendsto_slope_zero_right.norm.const_mul _)
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht.1)]
  rw [← mul_assoc]
  exact (hs _ ht).2.2

#print axioms quotient
#print axioms derivative

end DefinableGradient.NormalChart.Freezing
