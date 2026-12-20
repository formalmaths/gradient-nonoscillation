module

public import DefinableGradient.FreezeProduct

/-! # Tangent and radial identities for the frozen metric -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Freezing
open Matrix Barrier.NoReturn

variable (C : Normal) {u : Point C.m}

/-- Lemma 3.11 (nri:freezing, eq:disk:tangent), differentiate tangent-normal
orthogonality once with fixed tangent direction b. -/
theorem tangent_product (hc : ContDiffOn ℝ 1 (C.M ∘ C.P) C.U) (hu : u ∈ C.U)
    (b f : Point C.m) (v : Point C.k) :
    ⟪fderiv ℝ C.P u b, chartAction (C.M (C.P u)) (chartAction (fderiv ℝ C.N u f) v)⟫ +
    ⟪fderiv ℝ C.P u b, chartAction (fderiv ℝ (C.M ∘ C.P) u f) (chartAction (C.N u) v)⟫ +
    ⟪fderiv ℝ (fderiv ℝ C.P) u f b, chartAction (C.M (C.P u)) (chartAction (C.N u) v)⟫ = 0 := by
  have hp := (position C).1.contDiffAt (C.base.1.mem_nhds hu)
  have hd := (hp.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  refine product C hc hu v (evaluation hd.hasFDerivAt b) (c := 0) ?_ f
  intro y hy
  rw [symmetric C hy]
  have he := frame_gram_form (C.N y) (C.M (C.P y)) (jacobian C.P y) v b
  rw [(C.normalFrame _ hy).1,map_zero,LinearMap.zero_apply,inner_zero_right,
    jacobian,LinearEquiv.apply_symm_apply] at he
  exact he

/-- Lemma 3.11 (nri:freezing, eq:disk:tangent), subtract the two
product rules after applying Schwarz's theorem to P. -/
theorem tangent (hc : ContDiffOn ℝ 1 (C.M ∘ C.P) C.U) (hu : u ∈ C.U)
    (b f : Point C.m) (v : Point C.k) :
    ⟪fderiv ℝ C.P u b, chartAction (C.M (C.P u)) (chartAction (fderiv ℝ C.N u f) v)⟫ =
    ⟪fderiv ℝ C.P u f, chartAction (C.M (C.P u)) (chartAction (fderiv ℝ C.N u b) v)⟫ +
    (⟪fderiv ℝ C.P u f, chartAction (fderiv ℝ (C.M ∘ C.P) u b) (chartAction (C.N u) v)⟫ -
    ⟪fderiv ℝ C.P u b, chartAction (fderiv ℝ (C.M ∘ C.P) u f) (chartAction (C.N u) v)⟫) := by
  have hp := (position C).1.contDiffAt (C.base.1.mem_nhds hu)
  have he := (hp.isSymmSndFDerivAt (by simp)).eq f b
  have h₁ := tangent_product C hc hu b f v
  have h₂ := tangent_product C hc hu f b v
  rw [he] at h₁
  linarith only [h₁,h₂]

/-- Lemma 3.11 (nri:freezing, eq:disk:radial), differentiate the normal
energy, then combine the two equal terms. -/
theorem radial (hc : ContDiffOn ℝ 1 (C.M ∘ C.P) C.U) (hu : u ∈ C.U)
    (f : Point C.m) (v : Point C.k) :
    2 * ⟪chartAction (C.N u) v, chartAction (C.M (C.P u)) (chartAction (fderiv ℝ C.N u f) v)⟫ =
      -⟪chartAction (C.N u) v, chartAction (fderiv ℝ (C.M ∘ C.P) u f) (chartAction (C.N u) v)⟫ := by
  have he := product C hc hu v (normal_deriv C hu v) (c := ‖v‖ ^ 2)
    (fun y hy ↦ BlockRanks.ReducedChart.frame_energy _ _ (C.normalFrame _ hy).2 v) f
  simp only [ContinuousLinearMap.flip_apply,ContinuousLinearMap.comp_apply] at he
  rw [symmetric C hu (chartAction (fderiv ℝ C.N u f) v)] at he
  linarith only [he]

#print axioms tangent_product
#print axioms tangent
#print axioms radial

end DefinableGradient.NormalChart.Freezing
