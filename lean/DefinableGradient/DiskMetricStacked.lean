module

public import DefinableGradient.DiskMetricStack

/-! # The differential estimates for the stacked map -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored)

/-- Lemma 3.16 (lem:disk-metric, eq:disk:stacked), differentiate F on a slice. -/
theorem stack_derivative {n : ℕ} {u : Point n} {φ : Point n → Point C.m × Point C.k}
    (hφ : DifferentiableAt ℝ φ u) (hx : φ u ∈ C.W ×ˢ C.D) (b : Point n) :
    fderiv ℝ (fun t ↦ stack C (φ t)) u b =
      appendColumns (dim C.m C.k) C.k
        (fderiv ℝ (fun t ↦ w C (φ t)) u b,fderiv ℝ (fun t ↦ C.N (C.b (φ t))) u b) := by
  have hn := (ProfileJet.lift_regular C).1.mem_nhds hx
  have h := ((smooth C).1.contDiffAt hn).differentiableAt (by norm_num)
  have h' := ((smooth C).2.contDiffAt hn).differentiableAt (by norm_num)
  have hs := (h.comp u hφ).hasFDerivAt.prodMk (h'.comp u hφ).hasFDerivAt
  exact DFunLike.congr_fun
    ((appendColumns (dim C.m C.k) C.k).hasFDerivAt.comp u hs).fderiv b

/-- Lemma 3.16 (lem:disk-metric, eq:disk:stacked), the vertical norm
bound and the horizontal directional estimate, with the stated constants. -/
theorem stacked {y} (hy : y ∈ C.W) {z} (hz : z ∈ C.D)
    (hh : ‖fderiv ℝ (fun r ↦ w C (y, r)) z‖ +
      ‖fderiv ℝ (fun r ↦ C.N (C.b (y, r))) z‖ ≤ 1) :
    ‖fderiv ℝ (fun r ↦ stack C (y, r)) z‖ ≤ Real.sqrt (C.k.val + 1) ∧
      ∀ c, ‖fderiv ℝ (fun x ↦ w C (x, z)) y c‖ +
        ‖fderiv ℝ (fun x ↦ C.N (C.b (x, z))) y c‖ ≤
        2 * ‖fderiv ℝ (fun x ↦ stack C (x, z)) y c‖ := by
  have hx : (y,z) ∈ C.W ×ˢ C.D := ⟨hy,hz⟩
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro Z
    have hZ : DifferentiableAt ℝ (fun r ↦ (y, r)) z :=
      (differentiableAt_const y).prodMk differentiableAt_id
    rw [stack_derivative C hZ hx Z]
    apply append_upper
    refine (add_le_add (ContinuousLinearMap.le_opNorm _ _)
      (ContinuousLinearMap.le_opNorm _ _)).trans ?_
    rw [← add_mul]
    exact (mul_le_mul_of_nonneg_right hh (norm_nonneg Z)).trans_eq (one_mul _)
  · intro c
    have hy' : DifferentiableAt ℝ (fun x ↦ (x, z)) y :=
      differentiableAt_id.prodMk (differentiableAt_const z)
    rw [stack_derivative C hy' hx c]
    exact append_lower _ _

#print axioms stack_derivative
#print axioms stacked

end DefinableGradient.NormalChart.DiskMetric
