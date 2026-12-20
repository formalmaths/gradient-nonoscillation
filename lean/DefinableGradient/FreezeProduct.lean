module

public import DefinableGradient.FreezeMove
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Product rule for the metric pairing with a normal vector -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Freezing
open Matrix Barrier.NoReturn

variable (C : Normal) {u : Point C.m}

/-- Lemma 3.11 (nri:freezing, eq:disk:tangent), constant-vector
evaluation of a differentiable family of linear maps. -/
theorem evaluation {m k d : ℕ} {g : Point m → Point k →L[ℝ] Point d}
    {L : Point m →L[ℝ] Point k →L[ℝ] Point d} {x : Point m} (hg : HasFDerivAt g L x)
    (q : Point k) : HasFDerivAt (fun y ↦ g y q) (L.flip q) x := by
  simpa only [ContinuousLinearMap.comp_zero,zero_add] using
    hg.clm_apply (hasFDerivAt_const q x)

/-- Lemma 3.11 (nri:freezing, eq:disk:radial), the normal field N(·)v. -/
theorem normal_deriv (hu : u ∈ C.U) (v : Point C.k) :
    HasFDerivAt (fun y ↦ chartAction (C.N y) v)
      ((chartAction.comp (fderiv ℝ C.N u)).flip v) u := by
  have hn := (C.frame.1.contDiffAt (C.base.1.mem_nhds hu)).differentiableAt one_ne_zero
  exact evaluation (chartAction.hasFDerivAt.comp _ hn.hasFDerivAt) v

/-- Lemma 3.11 (nri:freezing, eq:disk:tangent, eq:disk:radial), the three
product-rule terms for a locally constant metric pairing with N(·)v. -/
theorem product (hc : ContDiffOn ℝ 1 (C.M ∘ C.P) C.U) (hu : u ∈ C.U)
    (v : Point C.k) {a : Point C.m → Point (dim C.m C.k)}
    {L : Point C.m →L[ℝ] Point (dim C.m C.k)} (ha : HasFDerivAt a L u)
    {c : ℝ} (he : ∀ y ∈ C.U, ⟪a y, chartAction (C.M (C.P y)) (chartAction (C.N y) v)⟫ = c)
    (f : Point C.m) :
    ⟪a u, chartAction (C.M (C.P u)) (chartAction (fderiv ℝ C.N u f) v)⟫ +
    ⟪a u, chartAction (fderiv ℝ (C.M ∘ C.P) u f) (chartAction (C.N u) v)⟫ +
    ⟪L f, chartAction (C.M (C.P u)) (chartAction (C.N u) v)⟫ = 0 := by
  have hm := (hc.contDiffAt (C.base.1.mem_nhds hu)).differentiableAt one_ne_zero
  have hn := (chartAction.hasFDerivAt.comp u hm.hasFDerivAt).clm_apply (normal_deriv C hu v)
  have hd := (ha.inner ℝ hn).congr_of_eventuallyEq (f₁ := fun _ ↦ c) (by
    filter_upwards [C.base.1.mem_nhds hu] with y hy
    exact (he y hy).symm)
  have h := DFunLike.congr_fun (hd.unique (hasFDerivAt_const c u)) f
  rw [ContinuousLinearMap.comp_apply,fderivInnerCLM_apply] at h
  rw [← inner_add_right]
  exact h

/-- Lemma 3.11 (nri:freezing, eq:disk:radial), the frozen bilinear form is symmetric. -/
theorem symmetric (hu : u ∈ C.U) (x y : Point (dim C.m C.k)) :
    ⟪x, chartAction (C.M (C.P u)) y⟫ = ⟪y, chartAction (C.M (C.P u)) x⟫ := by
  change ⟪x, toEuclideanLin (C.M (C.P u)) y⟫ = ⟪y, toEuclideanLin (C.M (C.P u)) x⟫
  rw [real_inner_comm _ y,← LinearMap.adjoint_inner_right,
    ← toEuclideanLin_conjTranspose_eq_adjoint,conjTranspose_eq_transpose_of_trivial,
    ← (C.flow.metric _ (C.position.1 hu)).1]

#print axioms evaluation
#print axioms normal_deriv
#print axioms product
#print axioms symmetric

end DefinableGradient.NormalChart.Freezing
