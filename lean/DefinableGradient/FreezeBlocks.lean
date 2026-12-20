module

public import DefinableGradient.NoReturnChart
public import DefinableGradient.DiskEstimates

/-! # The blocks of the chart derivative and the frozen metric -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Freezing
open Matrix Barrier.NoReturn

variable (C : Normal) {u : Point C.m} {v : Point C.k}

/-- Lemma 3.11 (nri:freezing, eq:disk:metric-error), the frozen columns Y. -/
def frozen (u : Point C.m) := columns (jacobian C.P u) (C.N u)

/-- Lemma 3.11 (nri:freezing, eq:normal-frame), the four products of the
two column blocks, including when the first block has no columns. -/
theorem blocks (hu : u ∈ C.U) :
    (frozen C u)ᵀ * C.M (C.P u) * frozen C u = diskDiag (C.g u) (1 : Mat C.k) := by
  obtain ⟨hn,hi⟩ := C.normalFrame u hu
  have hp : (jacobian C.P u)ᵀ * C.M (C.P u) * C.N u = 0 := by
    have ha := congrArg Matrix.transpose hn
    rw [transpose_mul, transpose_mul, transpose_transpose,
      ← (C.flow.metric _ (C.position.1 hu)).1, ← Matrix.mul_assoc,transpose_zero] at ha
    exact ha
  rw [C.metric u hu]
  ext i j
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;>
    refine Fin.addCases (fun c ↦ ?_) (fun d ↦ ?_) j <;>
    simp only [diskDiag, finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd,
      fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂]
  · simp only [Matrix.mul_apply,transpose_apply,frozen,columns,Fin.append_left]
  · simpa only [Matrix.mul_apply,transpose_apply,frozen,columns,Fin.append_left,Fin.append_right]
      using congrFun (congrFun hp a) d
  · simpa only [Matrix.mul_apply,transpose_apply,frozen,columns,Fin.append_left,Fin.append_right]
      using congrFun (congrFun hn b) c
  · simpa only [Matrix.mul_apply,transpose_apply,frozen,columns,Fin.append_left,Fin.append_right]
      using congrFun (congrFun hi b) d

/-- Lemma 3.11 (nri:freezing), action of DΦ on an ordered pair. -/
theorem chart_apply (h : (u, v) ∈ C.T) (b : Point C.m) (q : Point C.k) :
    toEuclideanLin (pairJac C.Φ u v) (concatenate b q) =
      toEuclideanLin (frozen C u) (concatenate b q) + chartAction (fderiv ℝ C.N u b) v := by
  have hu := (C.tube.1 h).1
  have hp := ((position C).1.contDiffAt (C.base.1.mem_nhds hu)).differentiableAt (by norm_num)
  have hn := (C.frame.1.contDiffAt (C.base.1.mem_nhds hu)).differentiableAt one_ne_zero
  have h₁ := (hp.hasFDerivAt.add
    ((chartAction.hasFDerivAt.comp _ hn.hasFDerivAt).clm_apply (hasFDerivAt_const v u)))
      |>.congr_of_eventuallyEq
      (f₁ := fun x ↦ C.Φ (x,v)) (by
        filter_upwards [(continuousAt_id.prodMk_nhds continuousAt_const) (C.tube.2.1.mem_nhds h)]
          with x hx
        exact C.expression _ hx)
  have h₂ := ((chartAction (C.N u)).hasFDerivAt.const_add (C.P u)).congr_of_eventuallyEq
    (f₁ := fun z ↦ C.Φ (u,z)) (by
      filter_upwards [(continuousAt_const.prodMk_nhds continuousAt_id) (C.tube.2.1.mem_nhds h)]
        with z hz
      exact C.expression _ hz)
  change toEuclideanLin (columns _ _) _ = _
  rw [columns_action,frozen,columns_action]
  simp only [jacobian,LinearEquiv.apply_symm_apply,ContinuousLinearMap.coe_coe,h₁.fderiv,h₂.fderiv]
  change fderiv ℝ C.P u b + (chartAction (C.N u) 0 + chartAction (fderiv ℝ C.N u b) v) +
      chartAction (C.N u) q = _
  rw [map_zero,zero_add,add_right_comm]
  rfl

/-- Lemma 3.11 (nri:freezing, it:disk:zero), along the zero section. -/
theorem zero_section (hu : u ∈ C.U) :
    let Z := pairJac C.Φ u 0
    Zᵀ * C.M (C.Φ (u, 0)) * Z - diskDiag (C.g u) (1 : Mat C.k) = 0 := by
  have ht : (u, 0) ∈ C.T := C.tube.2.2.2 ⟨hu,rfl⟩
  have he : C.Φ (u, 0) = C.P u := by simpa using C.expression _ ht
  have hz : pairJac C.Φ u 0 = frozen C u := by
    apply Matrix.toEuclideanLin.injective
    ext1 w
    obtain ⟨⟨b,q⟩,rfl⟩ := (unpack C.m C.k.val).symm.surjective w
    change toEuclideanLin (pairJac C.Φ u 0) (concatenate b q) =
      toEuclideanLin (frozen C u) (concatenate b q)
    rw [chart_apply C ht,map_zero,add_zero]
  dsimp only
  apply sub_eq_zero.mpr
  rw [hz,he]
  exact blocks C hu

#print axioms zero_section

#print axioms blocks
#print axioms chart_apply

end DefinableGradient.NormalChart.Freezing
