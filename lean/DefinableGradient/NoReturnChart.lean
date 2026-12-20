module

public import DefinableGradient.NoReturnDomain
public import DefinableGradient.TransferBlock
public import DefinableGradient.InverseVariation

/-! # The inverse identity and the variation of the chart -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Barrier.NoReturn
open NormalChart OMinimal Formula Minimum

variable (C : Normal)

/-- Lemma 2.59 (nri:s2:noreturn), regularity in joint Euclidean coordinates. -/
theorem regular : ContDiffOn ℝ 1 (chartMap C) (disk C) :=
  C.chart.1.comp (unpack _ _).contDiff.contDiffOn (fun _ hz ↦ hz.1.1)

/-- Lemma 2.59 (nri:s2:noreturn). Differentiate the
left inverse on the open disk to obtain a matrix left inverse. -/
theorem chart_det (z) (hz : z ∈ disk C) : (jacobian (chartMap C) z).det ≠ 0 := by
  let J := unpack C.m C.k.val
  let I := J.symm ∘ C.invΦ
  have hv : chartMap C z ∈ C.V := C.chart.2.2.1 hz.1.1
  have hf := ((regular C).contDiffAt ((domain C).2.2.1.mem_nhds hz)).differentiableAt one_ne_zero
  have hi : DifferentiableAt ℝ I (chartMap C z) := J.symm.differentiableAt.comp _
    ((C.chart.2.1.contDiffAt (C.openV.mem_nhds hv)).differentiableAt one_ne_zero)
  have he : id =ᶠ[𝓝 z] I ∘ chartMap C := by
    filter_upwards [(domain C).2.2.1.mem_nhds hz] with w hw
    change w = J.symm (C.invΦ (C.Φ (J w)))
    rw [C.chart.2.2.2.2.1 hw.1.1,J.symm_apply_apply]
  have hl := ((hi.hasFDerivAt.comp z hf.hasFDerivAt).congr_of_eventuallyEq he).unique
    (hasFDerivAt_id z)
  apply Matrix.det_ne_zero_of_left_inverse (B := jacobian I (chartMap C z))
  apply Matrix.toEuclideanLin.injective
  ext1 v
  refine (rectangular_action (jacobian I (chartMap C z)) (jacobian (chartMap C) z) v).trans ?_
  refine Eq.trans ?_ (Rotation.act_one v).symm
  simp only [jacobian,LinearEquiv.apply_symm_apply,ContinuousLinearMap.coe_coe]
  exact DFunLike.congr_fun hl v

set_option maxHeartbeats 800000 in
-- The product rule expands nested continuous linear maps in two coordinate systems.
/-- Lemma 2.59 (nri:s2:noreturn), nri:s2:chart-variation.
The frame term is differentiated as a bilinear evaluation. -/
theorem variation {b : Point C.m} {y : Point C.k} (hz : concatenate b y ∈ disk C)
    (v : Point C.m) (w : Point C.k) :
    fderiv ℝ (chartMap C) (concatenate b y) (concatenate v w) =
      fderiv ℝ C.P b v + chartAction (fderiv ℝ C.N b v) y + chartAction (C.N b) w := by
  let q := concatenate b y
  let J := unpack C.m C.k.val
  have hq : (J q).1 ∈ C.U := (C.tube.1 hz.1.1).1
  have hp := ((position C).1.contDiffAt (C.base.1.mem_nhds hq)).differentiableAt (by norm_num)
  have hn := (C.frame.1.contDiffAt (C.base.1.mem_nhds hq)).differentiableAt one_ne_zero
  have hd := J.hasFDerivAt (x := q)
  have h₁ := hp.hasFDerivAt.comp (f := fun z ↦ (J z).1) q hd.fst
  have h₂ := (chartAction.hasFDerivAt.comp q
    (hn.hasFDerivAt.comp (f := fun z ↦ (J z).1) q hd.fst)).clm_apply hd.snd
  have he : chartMap C =ᶠ[𝓝 q] fun z ↦ C.P (J z).1 + chartAction (C.N (J z).1) (J z).2 := by
    filter_upwards [(domain C).2.2.1.mem_nhds hz] with z h
    exact C.expression _ h.1.1
  have hdv := (h₁.add h₂).congr_of_eventuallyEq (f₁ := chartMap C) he
  rw [hdv.fderiv]
  simp only [q,J,Function.comp_apply,add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.flip_apply,unpack_cat,add_assoc]
  rw [add_comm (chartAction (C.N b) w)]

#print axioms regular
#print axioms chart_det
#print axioms variation

end DefinableGradient.Barrier.NoReturn
