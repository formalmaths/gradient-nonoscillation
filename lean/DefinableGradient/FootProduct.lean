module

public import DefinableGradient.FootSmall

/-! # Differentiating the quadratic expression in the chord -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:jac), the rank-one summand. -/
theorem tensor_action {m d : ℕ} (a : Point m) (w x : Point d) :
    chartAction (vecMulVec a.ofLp w.ofLp) x = ⟪w, x⟫ • a := by
  have hd : dotProduct w.ofLp x.ofLp = ⟪w, x⟫ := by
    rw [PiLp.inner_apply]
    simp only [dotProduct,Real.inner_apply]
  apply PiLp.ext
  intro i
  change (vecMulVec a.ofLp w.ofLp *ᵥ x.ofLp) i = _
  rw [vecMulVec_mulVec,hd]
  exact mul_comm _ _

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:jac), product rule for the
quadratic chord term with y and z held fixed. -/
theorem chord_product {m d : ℕ} {u : Point m} {w : Point m → Point d}
    {L : Point m →L[ℝ] Point d} (hw : HasFDerivAt w L u)
    (J : Matrix (Fin d) (Fin m) ℝ) (M : Mat d) (p : Point m) (c : ℝ)
    (hs : ∀ x y, ⟪x, chartAction M y⟫ = ⟪y, chartAction M x⟫) :
    HasFDerivAt (fun t ↦ chartAction Jᵀ (chartAction M (w t)) -
      ((2 : ℝ)⁻¹ * (c - ⟪w t, chartAction M (w t)⟫)) • p)
      ((chartAction (Jᵀ + vecMulVec p.ofLp (w u).ofLp)).comp ((chartAction M).comp L)) u := by
  have hm := (chartAction M).hasFDerivAt.comp u hw
  have hj := (chartAction Jᵀ).hasFDerivAt.comp u hm
  have hg := ((hw.inner ℝ hm).const_sub c).const_mul (2 : ℝ)⁻¹
  refine (hj.sub (hg.smul_const p)).congr_fderiv ?_
  ext1 b
  change chartAction Jᵀ (chartAction M (L b)) -
    ((2 : ℝ)⁻¹ * - (fderivInnerCLM ℝ (w u,chartAction M (w u)) (L b,chartAction M (L b)))) • p =
    chartAction (Jᵀ + vecMulVec p.ofLp (w u).ofLp) (chartAction M (L b))
  rw [fderivInnerCLM_apply,map_add,add_apply,tensor_action]
  dsimp only
  rw [hs (L b) (w u)]
  rw [show ∀ x : ℝ, (2 : ℝ)⁻¹ * -(x + x) = -x from fun x ↦ by ring,neg_smul,sub_neg_eq_add]

#print axioms tensor_action
#print axioms chord_product

end DefinableGradient.NormalChart.Foot
