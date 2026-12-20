module

public import DefinableGradient.DiskMetricObservation

/-! # The horizontal derivative bounds from the four blocks -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored) {i : ℕ+} {E : Set (Point C.m)} {f : Point C.m → Point i}

/-- Lemma 3.16 (lem:disk-metric, eq:disk:source), reading the derivative of
the Jacobian block gives the second derivative in operator norm. -/
theorem second_bound {y} (hy : y ∈ C.U) (c : Point C.m) :
    ‖fderiv ℝ (fderiv ℝ C.P) y c‖ ≤ ‖fderiv ℝ (flatten ∘ jacobian C.P) y c‖ := by
  let T := chartAction.comp (FrameSmooth.readMatrix (dim C.m C.k).val C.m)
  have hd := (FrameSmooth.pack_regular (j := 2) (Foot.graph_regular C.toDisk).2).contDiffAt
    (C.base.1.mem_nhds hy)
  have he : fderiv ℝ (fderiv ℝ C.P) y c = T (fderiv ℝ (flatten ∘ jacobian C.P) y c) := by
    rw [← FrameSmooth.read_jac C.P]
    exact DFunLike.congr_fun (T.hasFDerivAt.comp y
      (hd.differentiableAt (by norm_num)).hasFDerivAt).fderiv c
  rw [he]
  exact (T.le_opNorm _).trans ((mul_le_mul_of_nonneg_right
    (FrameSmooth.action_read_norm _ _) (norm_nonneg _)).trans_eq (one_mul _))

/-- Lemma 3.16 (lem:disk-metric, eq:disk:source), directional bounds
for all four blocks of j. The Hessian acts by D(∇a). -/
theorem block_bounds (hE : E ∈ C.family) (ho : IsOpen E)
    (hf : ContDiffOn ℝ 2 f E) {y} (hy : y ∈ E) (c : Point C.m) :
    let D := ‖fderiv ℝ (observation C f) y c‖
    ‖fderiv ℝ f y c‖ ≤ D ∧ ‖fderiv ℝ (fderiv ℝ C.P) y c‖ ≤ D ∧
      ‖fderiv ℝ (gradient C.a) y c‖ ≤ D ∧ ‖y‖ ^ ((C.β : ℝ) - 1) * ‖c‖ ≤ (C.β : ℝ)⁻¹ * D := by
  have hn := ho.mem_nhds hy
  have h₁ := (hf.contDiffAt hn).differentiableAt (by norm_num)
  have h₂ := ((graph_data C hE).2.2.contDiffAt hn).differentiableAt (by norm_num)
  have h₃ := ((Foot.grad_regular C.toDisk).contDiffAt
    (C.base.1.mem_nhds (hE.1 hy))).differentiableAt (by norm_num)
  have h₄ := ((radial_data C hE).2.2.contDiffAt hn).differentiableAt (by norm_num)
  have h₅ : DifferentiableAt ℝ (fun x ↦ concatenate (gradient C.a x) (radial C x)) y :=
    (unpack C.m C.m).symm.toContinuousLinearMap.differentiableAt.comp y (h₃.prodMk h₄)
  have h₆ : DifferentiableAt ℝ (fun x ↦ concatenate (flatten (jacobian C.P x))
      (concatenate (gradient C.a x) (radial C x))) y :=
    (unpack _ _).symm.toContinuousLinearMap.differentiableAt.comp y (h₂.prodMk h₅)
  obtain ⟨hA,hB⟩ := concat_derivative h₁ h₆ c
  obtain ⟨hJ,hG⟩ := concat_derivative h₂ h₅ c
  obtain ⟨hg,hr⟩ := concat_derivative h₃ h₄ c
  have hb : 0 < (C.β : ℝ) := by exact_mod_cast C.flow.hβ.1
  exact ⟨hA,(second_bound C (hE.1 hy) c).trans (hJ.trans hB),hg.trans (hG.trans hB),
    (radial_bound C (hE.1 hy) c).trans (mul_le_mul_of_nonneg_left
      (hr.trans (hG.trans hB)) (by positivity))⟩

#print axioms second_bound
#print axioms block_bounds

end DefinableGradient.NormalChart.DiskMetric
