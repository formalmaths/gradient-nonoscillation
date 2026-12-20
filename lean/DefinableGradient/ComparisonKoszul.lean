module

public import DefinableGradient.ComparisonChristoffel

/-! # The Koszul formula in the graph coordinates -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Comparison
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace Sample
variable (C : DataLift) {b c w : Point C.m} {y z v : Point (C.m + 1)}
    {G : Set (Point C.m)} {Λ : ℝ}
    {E : Point C.m → Mat (C.m + 1)} {L : Point (C.m + 1) → Mat (C.m + 1)}
    {j : Fin (C.m + 1)}

/-- Lemma 4.12 (nri:rows, eq:lift-koszul). Differentiate the pullback
pairing in a constant direction. Keep all three product-rule terms. -/
theorem pullback_deriv (hb : b ∈ C.U) (x u v : Point C.m) :
    let P := fderiv ℝ C.P b
    let H := fderiv ℝ (fderiv ℝ C.P) b
    let M := chartAction (C.M (C.P b))
    ⟪u,toEuclideanLin (fderiv ℝ C.g b x) v⟫ =
      ⟪P u,M (H x v)⟫ + ⟪P u,chartAction (fderiv ℝ (C.M ∘ C.P) b x) (P v)⟫ +
        ⟪P v,M (H x u)⟫ := by
  intro P H M
  have hn := C.base.1.mem_nhds hb
  have hp := ((Barrier.NoReturn.position C.toNormal).1.contDiffAt hn).fderiv_right
    (m := 1) (by norm_num)
  have hd := (hp.differentiableAt one_ne_zero).hasFDerivAt
  have hm := (C.smoothM.contDiffAt hn).differentiableAt (by norm_num)
  have h₁ := (Freezing.evaluation hd u).inner ℝ
    ((chartAction.hasFDerivAt.comp b hm.hasFDerivAt).clm_apply (Freezing.evaluation hd v))
  have h₂ := (innerSL ℝ u).hasFDerivAt.comp b (Freezing.evaluation
    (chartAction.hasFDerivAt.comp b (regular_metric C hb).hasFDerivAt) v)
  have hh := h₂.unique (h₁.congr_of_eventuallyEq (by
    filter_upwards [hn] with a ha
    change ⟪u,toEuclideanLin (C.g a) v⟫ =
      ⟪fderiv ℝ C.P a u,toEuclideanLin (C.M (C.P a)) (fderiv ℝ C.P a v)⟫
    rw [C.metric _ ha,← frame_gram_form,jacobian,LinearEquiv.apply_symm_apply,
      ContinuousLinearMap.coe_coe]))
  have h := DFunLike.congr_fun hh x
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,fderivInnerCLM_apply] at h
  change ⟪u,toEuclideanLin (fderiv ℝ C.g b x) v⟫ =
    ⟪P u,M (H x v) + chartAction (fderiv ℝ (C.M ∘ C.P) b x) (P v)⟫ +
      ⟪H x u,M (P v)⟫ at h
  have ht : ⟪H x u,M (P v)⟫ = ⟪P v,M (H x u)⟫ := Freezing.symmetric C.toNormal hb _ _
  rwa [inner_add_right,ht] at h

/-- Lemma 4.12 (nri:rows, eq:lift-koszul). Schwarz symmetry cancels the
two pairs of mixed terms and doubles the remaining second derivative. -/
theorem koszul (hb : b ∈ C.U) (w c ξ : Point C.m) :
    let P := fderiv ℝ C.P b
    let H := fderiv ℝ (fderiv ℝ C.P) b
    let M := chartAction (C.M (C.P b))
    let d := fderiv ℝ (C.M ∘ C.P) b
    2 * ⟪ξ,toEuclideanLin (C.g b) (correction C.g b w c)⟫ =
      2 * ⟪P ξ,M (H w c)⟫ + ⟪P ξ,chartAction (d w) (P c)⟫ +
        ⟪P ξ,chartAction (d c) (P w)⟫ - ⟪P w,chartAction (d ξ) (P c)⟫ := by
  dsimp only
  have hp := (Barrier.NoReturn.position C.toNormal).1.contDiffAt (C.base.1.mem_nhds hb)
  have hs := hp.isSymmSndFDerivAt (by simp)
  rw [christoffel C hb,pullback_deriv C hb,pullback_deriv C hb,pullback_deriv C hb,
    hs.eq c w,hs.eq w ξ,hs.eq c ξ]
  ring

#print axioms pullback_deriv
#print axioms koszul

end DefinableGradient.Lift.Comparison
