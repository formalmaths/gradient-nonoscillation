module

public import DefinableGradient.DiskRowsInverse

/-! # The physical field in disk coordinates -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskRows
open Matrix OMinimal Formula Minimum DiskMetric

variable (C : Anchored) {y : Point C.m} {z : Point C.k}

/-- Lemma 3.17 (lem:disk-rows, eq:disk:physical-pull), both equalities,
using the chain rule on the open admissible locus. -/
theorem physical_pull (hy : y ∈ C.W) (hz : z ∈ C.D) (ho : (y, z) ∈ C.𝓞)
    (c : Point C.m) (Z q : Point C.k)
    (hq : q = (C.a y)⁻¹ • gradient (fun v ↦ C.H (y, v)) z)
    (hx : fderiv ℝ C.Λ (y, z) (c, Z) = C.X (C.Λ (y, z))) :
    toEuclideanLin (physical C y z) (concatenate c Z) =
        -toEuclideanLin (pairJac C.Λ y z)ᵀ (gradient C.F (C.Λ (y, z))) ∧
    -toEuclideanLin (pairJac C.Λ y z)ᵀ (gradient C.F (C.Λ (y, z))) =
        -concatenate (gradient (fun u ↦ C.H (u, z)) y) (C.a y • q) := by
  have hΩ : C.Λ (y, z) ∈ C.Ω := by rw [C.admissible] at ho; exact ho.2
  have hF := (C.flow.regular.contDiffAt
    (C.flow.openDomain.mem_nhds hΩ)).differentiableAt one_ne_zero
  have hX := (field_equation (F := C.F) _ _ (C.flow.metric _ (C.flow.domain hΩ)).2).mpr
    (C.flow.field _ hΩ)
  have hw : (y, z) ∈ C.W ×ˢ C.D := ⟨hy,hz⟩
  have hΦ := (C.chart.1.contDiffAt
    (C.tube.2.1.mem_nhds (C.lift.2.1 hw))).differentiableAt one_ne_zero
  have hΛ := (hΦ.hasFDerivAt.comp (y, z) (theta_derivative C hy hz).1.hasFDerivAt
    ).congr_of_eventuallyEq (f₁ := C.Λ)
      (Filter.eventuallyEq_of_mem ((ProfileJet.lift_regular C).1.mem_nhds hw) C.physical)
  have hH := (hF.hasFDerivAt.comp (y, z) hΛ.differentiableAt.hasFDerivAt
    ).congr_of_eventuallyEq (f₁ := C.H)
      (Filter.eventuallyEq_of_mem ((ProfileJet.open_admissible C).mem_nhds ho) C.energy)
  constructor
  · unfold physical
    rw [rectangular_action,pair_action hΛ.differentiableAt,hx,rectangular_action,
      ← hX,map_neg,neg_neg]
  · rw [hq,smul_inv_smul₀ (C.width.2.1 y (C.baseW.1.1 hy)).ne']
    congr 1
    apply ext_inner_left ℝ
    intro v
    obtain ⟨⟨b,t⟩,rfl⟩ := (unpack C.m C.k.val).symm.surjective v
    change ⟪concatenate b t,_⟫ = ⟪concatenate b t,_⟫
    rw [pair_transpose,pair_action hΛ.differentiableAt,Barrier.inner_concat,
      real_inner_comm (gradient C.F _),inner_gradient_left,real_inner_comm _ b,
      inner_gradient_left,real_inner_comm _ t,inner_gradient_left,
      ← direction hH.differentiableAt,hH.fderiv,ContinuousLinearMap.comp_apply]

#print axioms physical_pull

end DefinableGradient.NormalChart.DiskRows
