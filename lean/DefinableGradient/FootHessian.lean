module

public import DefinableGradient.FootObservation

/-! # The scaled Hessian and variation of the graph derivative -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) {ε : ℝ}

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:small), use the gradient
as the observation. Its differential is the Hessian. -/
theorem hessian_observe (hε : 0 < ε) :
    ∃ E ∈ C.family, ∀ y ∈ E, ∀ u ∈ Metric.closedBall y (C.a y),
      |1 - C.a u * (C.a y)⁻¹| + ‖gradient C.a u‖ +
        C.a y * ‖fderiv ℝ (gradient C.a) u‖ ≤ ε := by
  obtain ⟨V,hV,h⟩ := coefficient_base C
  have hd := gradient_def C.S (n := ⟨C.m,C.positiveDim⟩) C.base.1
    (C.width.1.of_le (by norm_num)) C.width.2.2
  have hb : Bornology.IsBounded (gradient C.a '' V) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨1,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    rw [gradient,LinearIsometryEquiv.norm_map]
    exact (h.2.2 x hx).2
  obtain ⟨E,hE,he⟩ := C.toWidth.observation (q := ⟨C.m,C.positiveDim⟩) one_pos hε hV h.1
    (((grad_regular C).of_le (by norm_num)).mono hV.1) hb
    (C.S.defMap_subset C.positiveDim C.positiveDim hd hV.2.1 hV.1)
  refine ⟨E,hE,fun y hy u hu ↦ ?_⟩
  have hne : ‖gradient C.a u‖ = ‖fderiv ℝ C.a u‖ := by
    rw [gradient,LinearIsometryEquiv.norm_map]
  rw [hne,abs_sub_comm,mul_comm (C.a u)]
  exact (he y hy u (by rwa [one_mul])).2

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:small), mean value estimate
for DP on the same entire closed ball. -/
theorem derivative_variation {V : Set (Point C.m)} (hV : V ∈ C.family)
    {y} (hy : y ∈ V) (hε : 0 < ε)
    (h : ∀ u ∈ Metric.closedBall y (C.a y), u ∈ V ∧
      C.a y * ‖fderiv ℝ (fderiv ℝ C.P) u‖ ≤ ε)
    {u} (hu : u ∈ Metric.closedBall y (C.a y)) :
    ‖fderiv ℝ C.P u - fderiv ℝ C.P y‖ ≤ ε := by
  have ha := C.width.2.1 y (hV.1 hy)
  have hc : ContDiffOn ℝ 2 (fderiv ℝ C.P) C.U :=
    (graph_regular C).1.fderiv_of_isOpen C.base.1 (by norm_num)
  have h₁ (x) (hx : x ∈ Metric.closedBall y (C.a y)) : DifferentiableAt ℝ (fderiv ℝ C.P) x :=
    (hc.contDiffAt (C.base.1.mem_nhds (hV.1 (h x hx).1))).differentiableAt (by norm_num)
  have h₂ (x) (hx : x ∈ Metric.closedBall y (C.a y)) :
      ‖fderiv ℝ (fderiv ℝ C.P) x‖ ≤ ε / C.a y :=
    (le_div_iff₀ ha).mpr ((mul_comm _ _).trans_le (h x hx).2)
  have h₃ := (convex_closedBall y (C.a y)).norm_image_sub_le_of_norm_fderiv_le
    h₁ h₂ (Metric.mem_closedBall_self ha.le) hu
  rw [Metric.mem_closedBall,dist_eq_norm] at hu
  exact h₃.trans ((mul_le_mul_of_nonneg_left hu (div_pos hε ha).le).trans_eq
    (div_mul_cancel₀ _ ha.ne'))

#print axioms hessian_observe
#print axioms derivative_variation

end DefinableGradient.NormalChart.Foot
