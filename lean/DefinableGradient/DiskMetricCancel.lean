module

public import DefinableGradient.DiskMetricBaseRules

/-! # The two differentiated identities in the base variable -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored) {y : Point C.m} {z : Point C.k}

/-- Lemma 3.16 (lem:disk-metric, eq:disk:cancel), first row. Recover
the vector identity from the product rule in all test directions. -/
theorem cancel_first (hy : y ∈ C.W) (hz : z ∈ C.D) (c : Point C.m) :
    let Dw := fderiv ℝ (fun x ↦ w C (x, z)) y c
    let Dγ := fderiv ℝ (fun x ↦ gamma C (x, z)) y c
    toEuclideanLin (jacobian C.P y)ᵀ (toEuclideanLin (C.M (C.P y)) Dw) =
      toEuclideanLin (S C y z) c + Dγ • gradient C.a y -
        toEuclideanLin (jacobian C.P y)ᵀ (chartAction (fderiv ℝ C.𝓜 y c) (w C (y,z))) := by
  apply ext_inner_left ℝ
  intro b
  have h := base_product C hy hz b c
  dsimp only at h
  rw [inner_sub_right,inner_add_right,real_inner_smul_right,pair_transpose,pair_transpose,
    S_pair C (C.baseW.1.1 hy),jacobian,LinearEquiv.apply_symm_apply,ContinuousLinearMap.coe_coe]
  change ⟪fderiv ℝ C.P y b,chartAction (C.M (C.P y)) (fderiv ℝ (fun x ↦ w C (x,z)) y c)⟫ = _
  linarith only [h]

/-- Lemma 3.16 (lem:disk-metric, eq:disk:cancel), second row.
Differentiate the energy in y, retaining the variation of 𝓜. -/
theorem cancel_second (hy : y ∈ C.W) (hz : z ∈ C.D) (c : Point C.m) :
    let Dv := fderiv ℝ (fun x ↦ v C (x, z)) y c
    let Dγ := fderiv ℝ (fun x ↦ gamma C (x, z)) y c
    ⟪v C (y,z),toEuclideanLin (A C y) Dv⟫ =
      -Dγ - (2 : ℝ)⁻¹ * ⟪w C (y,z),chartAction (fderiv ℝ C.𝓜 y c) (w C (y,z))⟫ := by
  obtain ⟨hw,hg,hm⟩ := base_rules C hy hz
  have hM := (chartAction.hasFDerivAt.comp y hm).clm_apply hw.hasFDerivAt
  have ht := (hw.hasFDerivAt.inner ℝ hM).add_const (‖z‖^2)
  have hd := ht.unique (((hg.hasFDerivAt.const_mul 2).const_sub 1).congr_of_eventuallyEq (by
    filter_upwards [C.baseW.2.mem_nhds hy] with x hx
    have he := energy C hx hz
    rw [v,A,diagonal,Rotation.act_one,Barrier.inner_concat,real_inner_self_eq_norm_sq] at he
    exact he))
  have h := DFunLike.congr_fun hd c
  rw [ContinuousLinearMap.comp_apply,fderivInnerCLM_apply] at h
  let D := fderiv ℝ (fun x ↦ w C (x,z)) y c
  let g := fderiv ℝ (fun x ↦ gamma C (x,z)) y c
  let p := w C (y,z)
  let T := chartAction (C.M (C.P y))
  let U := chartAction (fderiv ℝ C.𝓜 y c)
  change ⟪p,T D + U p⟫ + ⟪D,T p⟫ = -(2 * g) at h
  have hsym : ⟪D,T p⟫ = ⟪p,T D⟫ := Freezing.symmetric C.toNormal (C.baseW.1.1 hy) _ _
  rw [hsym,inner_add_right] at h
  dsimp only
  rw [(v_derivatives C hy hz c 0).1,v,A,diagonal,Barrier.inner_concat,map_zero,
    inner_zero_right,add_zero]
  change ⟪p,T D⟫ = -g - (2 : ℝ)⁻¹ * ⟪p,U p⟫
  linarith only [h]

#print axioms cancel_first
#print axioms cancel_second

end DefinableGradient.NormalChart.DiskMetric
