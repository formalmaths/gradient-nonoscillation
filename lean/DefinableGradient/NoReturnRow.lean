module

public import DefinableGradient.NoReturnField

/-! # The normal row and the vertical gradient -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Barrier.NoReturn
open NormalChart OMinimal Formula Minimum

open Matrix
variable (C : Normal)

/-- Lemma 2.59 (nri:s2:noreturn), the derivative acting in chart coordinates. -/
theorem der_action (z w : Point (dim C.m C.k)) :
    toEuclideanLin (derMatrix C z) w = fderiv ℝ (chartMap C) z w := by
  simp only [derMatrix,jacobian,LinearEquiv.apply_symm_apply,ContinuousLinearMap.coe_coe]
  rfl

/-- Lemma 2.59 (nri:s2:noreturn), the chart restricted to the zero section. -/
theorem chart_zero (b) (hb : b ∈ base C) :
    chartMap C (concatenate b (0 : Point C.k)) = C.P b := by
  have hz := (domain C).2.2.2.2 b hb
  have h := C.expression _ hz.1.1
  unfold chartMap
  simpa only [Function.comp_apply,unpack_cat,map_zero,add_zero] using h

/-- Lemma 2.59 (nri:s2:noreturn, nri:s2:row), the two blocks at the zero section. -/
theorem row_zero (b) (hb : b ∈ base C) (z : Point (dim C.m C.k)) :
    toEuclideanLin (row C b 0) z = last C.m C.k.val z := by
  obtain ⟨⟨v,w⟩,rfl⟩ := (unpack C.m C.k.val).symm.surjective z
  change toEuclideanLin (row C b 0) (concatenate v w) = last _ _ (concatenate v w)
  obtain ⟨hp,hn⟩ := C.normalFrame b hb.1
  have ht : fderiv ℝ C.P b v = toEuclideanLin (jacobian C.P b) v := by
    simp only [jacobian,LinearEquiv.apply_symm_apply,ContinuousLinearMap.coe_coe]
  rw [last_concat,row,chart_zero C b hb]
  change toEuclideanLin (_ * derMatrix C (concatenate b 0))
    (concatenate v w : Point (dim C.m C.k)) = w
  refine (rectangular_action ((C.N b)ᵀ * C.M (C.P b)) (derMatrix C (concatenate b 0))
    (concatenate v w)).trans ?_
  erw [der_action C (concatenate b 0) (concatenate v w),
    variation C ((domain C).2.2.2.2 b hb),map_zero,add_zero,map_add,ht,← rectangular_action,hp]
  change _ + toEuclideanLin _ (toEuclideanLin (C.N b) w) = _
  rw [← rectangular_action,hn,Rotation.act_one,map_zero,LinearMap.zero_apply,zero_add]

set_option maxHeartbeats 800000 in
-- Both Euclidean representations occur in the vertical chain rule.
/-- Lemma 2.59 (nri:s2:noreturn, nri:s2:row),
the vertical derivative of the subtracted potential. -/
theorem vertical {b : Point C.m} {y : Point C.k} (hz : concatenate b y ∈ disk C) :
    gradient (fun v ↦ potential C (concatenate b v)) y =
    toEuclideanLin (C.N b)ᵀ (gradient C.F (chartMap C (concatenate b y))) := by
  let L := (unpack C.m C.k.val).symm.toContinuousLinearMap
  have hv := L.hasFDerivAt.comp y ((hasFDerivAt_const b y).prodMk (hasFDerivAt_id y))
  have hp := ((regular C).contDiffAt ((domain C).2.2.1.mem_nhds hz)).differentiableAt one_ne_zero
  have hg :=
    (C.flow.regular.contDiffAt (C.flow.openDomain.mem_nhds hz.2)).differentiableAt one_ne_zero
  have h := ((hg.hasFDerivAt.comp _ hp.hasFDerivAt).comp y hv).sub_const (C.F (C.P b))
  apply ext_inner_right ℝ
  intro w
  simp only [potential,fstCoord_concat,inner_gradient_left]
  calc
    _ = fderiv ℝ C.F (chartMap C (concatenate b y))
        (fderiv ℝ (chartMap C) (concatenate b y) (concatenate (0 : Point C.m) w)) :=
      congrArg (fun T : Point C.k →L[ℝ] ℝ ↦ T w) h.fderiv
    _ = _ := by
      rw [variation C hz,map_zero,map_zero]
      rw [map_zero,zero_add]
      rw [show (0 : Point C.k →L[ℝ] Point (dim C.m C.k)) y = 0 from rfl,zero_add]
      rw [
        ← conjTranspose_eq_transpose_of_trivial,toEuclideanLin_conjTranspose_eq_adjoint,
        LinearMap.adjoint_inner_left,inner_gradient_left]
      rfl

/-- Lemma 2.59 (nri:s2:noreturn, nri:s2:row), the transformed field paired with the normal row. -/
theorem row_field {b : Point C.m} {y : Point C.k} (hz : concatenate b y ∈ disk C) :
    toEuclideanLin (row C b y) (field C (concatenate b y)) =
      -gradient (fun v ↦ potential C (concatenate b v)) y := by
  have he := (field_equation (F := C.F) _ _ (C.flow.metric _ (C.flow.domain hz.2)).2).mpr
    (C.flow.field _ hz.2)
  rw [row,rectangular_action,(field_iff C _ hz _).mpr rfl,rectangular_action,
    vertical C hz,← he,map_neg,neg_neg]

#print axioms der_action
#print axioms chart_zero
#print axioms row_zero
#print axioms vertical
#print axioms row_field

end DefinableGradient.Barrier.NoReturn
