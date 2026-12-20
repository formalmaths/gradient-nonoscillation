module

public import DefinableGradient.DiskMetricLift

/-! # Differentiation of the lifted point in the auxiliary coordinates -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored) {y : Point C.m} {z : Point C.k}

/-- Lemma 3.16 (lem:disk-metric, eq:disk:lift), the lifted point
(P(b),az) and its expression in terms of v agree on the product. -/
theorem lift_equation (hy : y ∈ C.W) (hz : z ∈ C.D) :
    concatenate (C.P (C.b (y, z))) (C.a y • z) =
      concatenate (C.P y) (0 : Point C.k) + C.a y • v C (y, z) := by
  have hx : (y, z) ∈ C.W ×ˢ C.D := ⟨hy,hz⟩
  have ha := C.width.2.1 y (C.baseW.1.1 hy)
  apply (unpack (dim C.m C.k).val C.k.val).injective
  rw [map_add,map_smul,v,unpack_cat,unpack_cat,unpack_cat]
  apply Prod.ext
  · change _ = C.P y + C.a y • w C (y, z)
    rw [chord_eq C hx,smul_inv_smul₀ ha.ne',add_comm,sub_add_cancel]
  · exact (zero_add _).symm

/-- Lemma 3.16 (lem:disk-metric, eq:disk:lift), differentiate both
expressions for the lifted point in the direction (c, Z). -/
theorem lift_product (hy : y ∈ C.W) (hz : z ∈ C.D) (c : Point C.m) (Z : Point C.k) :
    concatenate (fderiv ℝ C.P (C.b (y, z)) (tangent C (y, z) c Z)) (normal C (y, z) c Z) =
      toEuclideanLin (Q C y z) c + C.a y • fderiv ℝ (v C) (y, z) (c, Z) := by
  have hx : (y, z) ∈ C.W ×ˢ C.D := ⟨hy,hz⟩
  have hn := (ProfileJet.lift_regular C).1.mem_nhds hx
  have hu := C.base.1.mem_nhds (C.baseW.1.1 hy)
  have hb := (C.foot.1.contDiffAt hn).differentiableAt (by norm_num)
  have hv := ((lifted_regular C).2.contDiffAt hn).differentiableAt (by norm_num)
  have ha := (C.width.1.contDiffAt hu).differentiableAt (by norm_num)
  have hp := (Foot.graph_regular C.toDisk).1
  have hp₁ := (hp.contDiffAt hu).differentiableAt (by norm_num)
  have hp₂ := (hp.contDiffAt (C.base.1.mem_nhds (C.foot.2.1 hx))).differentiableAt (by norm_num)
  let L := (unpack (dim C.m C.k).val C.k.val).symm.toContinuousLinearMap
  have h₀ := ha.hasFDerivAt.comp (y, z) hasFDerivAt_fst
  have h₁ := L.hasFDerivAt.comp (y, z) ((hp₂.hasFDerivAt.comp (y, z) hb.hasFDerivAt).prodMk
    (h₀.smul hasFDerivAt_snd))
  have h₂ := (L.hasFDerivAt.comp (y, z) ((hp₁.hasFDerivAt.comp (y, z) hasFDerivAt_fst).prodMk
    (hasFDerivAt_const (0 : Point C.k) (y, z)))).add (h₀.smul hv.hasFDerivAt)
  have he := h₁.unique (h₂.congr_of_eventuallyEq (by
    filter_upwards [hn] with x h using lift_equation C h.1 h.2))
  rw [Q_apply,jacobian,LinearEquiv.apply_symm_apply,ContinuousLinearMap.coe_coe,
    inner_gradient_left,add_assoc,add_comm (_ • v C (y, z))]
  exact DFunLike.congr_fun he (c, Z)

/-- Lemma 3.16 (lem:disk-metric, eq:disk:pull), action of 𝔇 from
the two column blocks. -/
theorem auxiliary_action (hy : y ∈ C.W) (hz : z ∈ C.D) (c : Point C.m) (Z : Point C.k) :
    toEuclideanLin (auxiliary C y z) (concatenate c Z) =
      concatenate (fderiv ℝ C.P (C.b (y, z)) (tangent C (y, z) c Z)) (normal C (y, z) c Z) := by
  have hn := (ProfileJet.lift_regular C).1.mem_nhds (show (y, z) ∈ C.W ×ˢ C.D from ⟨hy,hz⟩)
  have hv := ((lifted_regular C).2.contDiffAt hn).differentiableAt (by norm_num)
  rw [lift_product C hy hz,direction hv,auxiliary,columns_action]
  simp only [map_add,map_smul,jacobian,LinearEquiv.apply_symm_apply,
    ContinuousLinearMap.coe_coe,LinearMap.add_apply,LinearMap.smul_apply,smul_add,add_assoc]

#print axioms lift_equation
#print axioms lift_product
#print axioms auxiliary_action

end DefinableGradient.NormalChart.DiskMetric
