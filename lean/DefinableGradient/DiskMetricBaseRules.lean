module

public import DefinableGradient.DiskMetricSymmetry

/-! # Differentiating the first identity on the base slice -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored) {y : Point C.m} {z : Point C.k}

/-- Lemma 3.16 (lem:disk-metric, eq:disk:cancel), differentiability on
the base slice. The derivative of M ∘ P is the prescribed D𝓜 on U. -/
theorem base_rules (hy : y ∈ C.W) (hz : z ∈ C.D) :
    DifferentiableAt ℝ (fun x ↦ w C (x, z)) y ∧
    DifferentiableAt ℝ (fun x ↦ gamma C (x, z)) y ∧
    HasFDerivAt (C.M ∘ C.P) (fderiv ℝ C.𝓜 y) y := by
  have hn := (ProfileJet.lift_regular C).1.mem_nhds (show (y,z) ∈ C.W ×ˢ C.D from ⟨hy,hz⟩)
  have hY : DifferentiableAt ℝ (fun x ↦ (x,z)) y :=
    differentiableAt_id.prodMk (differentiableAt_const z)
  have hu := C.base.1.mem_nhds (C.baseW.1.1 hy)
  have he : C.𝓜 =ᶠ[𝓝 y] (C.M ∘ C.P) := Filter.eventuallyEq_of_mem hu C.frozen
  refine ⟨(((smooth C).1.contDiffAt hn).differentiableAt (by norm_num))
      |>.comp (f := fun x ↦ (x,z)) y hY,
    (((lifted_regular C).1.contDiffAt hn).differentiableAt (by norm_num))
      |>.comp (f := fun x ↦ (x,z)) y hY,?_⟩
  rw [he.fderiv_eq]
  exact ((C.smoothM.contDiffAt hu).differentiableAt (by norm_num)).hasFDerivAt

/-- Lemma 3.16 (lem:disk-metric, eq:disk:cancel), differentiate the
first identity paired with an arbitrary b. All three terms from the
left and both terms from the right are retained. -/
theorem base_product (hy : y ∈ C.W) (hz : z ∈ C.D) (b c : Point C.m) :
    let Dw := fderiv ℝ (fun x ↦ w C (x, z)) y c
    let Dγ := fderiv ℝ (fun x ↦ gamma C (x, z)) y c
    ⟪fderiv ℝ C.P y b,chartAction (C.M (C.P y)) Dw⟫ +
      ⟪fderiv ℝ C.P y b,chartAction (fderiv ℝ C.𝓜 y c) (w C (y,z))⟫ +
      ⟪fderiv ℝ (fderiv ℝ C.P) y c b,chartAction (C.M (C.P y)) (w C (y,z))⟫ =
      gamma C (y,z) * ⟪b,fderiv ℝ (gradient C.a) y c⟫ + Dγ * ⟪b,gradient C.a y⟫ := by
  obtain ⟨hw,hg,hm⟩ := base_rules C hy hz
  have hu := C.base.1.mem_nhds (C.baseW.1.1 hy)
  have hp := (((Foot.graph_regular C.toDisk).1.contDiffAt hu).fderiv_right
    (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have ha := ((Foot.grad_regular C.toDisk).contDiffAt hu).differentiableAt (by norm_num)
  have hl := (Freezing.evaluation hp.hasFDerivAt b).inner ℝ
    ((chartAction.hasFDerivAt.comp y hm).clm_apply hw.hasFDerivAt)
  have hr := (innerSL ℝ b).hasFDerivAt.comp y (hg.hasFDerivAt.smul ha.hasFDerivAt)
  have he := hl.unique (hr.congr_of_eventuallyEq (by
    filter_upwards [C.baseW.2.mem_nhds hy] with x hx
    have h := cross C hx hz b
    rw [jacobian,LinearEquiv.apply_symm_apply,real_inner_comm b (gradient C.a x)] at h
    change ⟪fderiv ℝ C.P x b,chartAction (C.M (C.P x)) (w C (x,z))⟫ =
      ⟪b,gamma C (x,z) • gradient C.a x⟫
    rw [real_inner_smul_right]
    exact h))
  have h := DFunLike.congr_fun he c
  rw [ContinuousLinearMap.comp_apply,fderivInnerCLM_apply] at h
  dsimp only
  rw [← inner_add_right]
  change _ = ⟪b,gamma C (y,z) • fderiv ℝ (gradient C.a) y c +
      fderiv ℝ (fun x ↦ gamma C (x,z)) y c • gradient C.a y⟫ at h
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right] at h
  exact h

#print axioms base_rules
#print axioms base_product

end DefinableGradient.NormalChart.DiskMetric
