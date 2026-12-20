module

public import DefinableGradient.ReturnHeightAreaRadial
import Mathlib.Tactic.Linarith

/-! # Lemma 6.6 (nri:height), the triangular Jacobian of a row image -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Return.Height
open Filter Topology MeasureTheory
open scoped ENNReal

variable {ρ τ l b : ℝ} {n : ℕ+} {f : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}

open LinearMap Matrix in
/-- Lemma 6.6 (nri:height), eq:height-image. The determinant of the
triangular differential (u,v) ↦ (u,L(u,v)) is L(0,1). -/
theorem triangle (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (h : ∀ z, (L z).1 = z.1) :
    LinearMap.det L.toLinearMap = (L (0,1)).2 := by
  let b := Module.finBasis ℝ ℝ
  let M := L.toLinearMap
  let X := LinearMap.inl ℝ ℝ ℝ
  let Y := LinearMap.inr ℝ ℝ ℝ
  let P := LinearMap.fst ℝ ℝ ℝ
  let Q := LinearMap.snd ℝ ℝ ℝ
  have h₁ : P ∘ₗ M ∘ₗ X = LinearMap.id := LinearMap.ext (fun x ↦ h (x,0))
  have h₂ : P ∘ₗ M ∘ₗ Y = 0 := LinearMap.ext (fun y ↦ h (0,y))
  rw [← LinearMap.det_toMatrix (b.prod b),LinearMap.toMatrix_prod_eq_fromBlocks]
  change (fromBlocks (LinearMap.toMatrix b b (P ∘ₗ M ∘ₗ X))
    (LinearMap.toMatrix b b (P ∘ₗ M ∘ₗ Y)) (LinearMap.toMatrix b b (Q ∘ₗ M ∘ₗ X))
    (LinearMap.toMatrix b b (Q ∘ₗ M ∘ₗ Y))).det = _
  rw [h₁,h₂,map_zero,det_fromBlocks_zero₁₂,LinearMap.det_toMatrix,LinearMap.det_toMatrix,
    LinearMap.det_id,one_mul,LinearMap.det_ring]
  rfl

#print axioms triangle

/-- Lemma 6.6 (nri:height), first inequality of eq:height-area. Apply
the area formula to the non-injective map (v,s) ↦ (v,|f(v,s)|). -/
theorem image_estimate (hs : MeasurableSet S) (hc : ∀ z ∈ S, ContDiffAt ℝ 1 f z)
    (hn : ∀ z ∈ S, f z ≠ 0) :
    volume ((fun z ↦ (z.1, |f z|)) '' S) ≤
      ∫⁻ z in S, ENNReal.ofReal |energy f z.1 z.2| := by
  let g := fun z ↦ |f z|
  let L := fun z ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ g z)
  have hD (z) (hz : z ∈ S) : DifferentiableAt ℝ g z :=
    ((hc z hz).abs (hn z hz)).differentiableAt one_ne_zero
  have hF (z) (hz : z ∈ S) :
      HasFDerivWithinAt (fun z ↦ (z.1, |f z|)) (L z) S z :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk
      (hD z hz).hasFDerivAt).hasFDerivWithinAt
  rw [Measure.volume_eq_prod]
  refine (addHaar_image_le_lintegral_abs_det_fderiv
    ((volume : Measure ℝ).prod (volume : Measure ℝ)) hs hF).trans (le_of_eq ?_)
  apply setLIntegral_congr_fun hs
  intro z hz
  have hL : LinearMap.det (L z).toLinearMap = fderiv ℝ g z (0,1) :=
    triangle (L z) (fun _ ↦ rfl)
  have he : deriv (fun t ↦ g (z.1,t)) z.2 = fderiv ℝ g z (0,1) :=
    ((hD z hz).hasFDerivAt.comp_hasDerivAt (l := g) (f := fun t ↦ (z.1,t)) z.2
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2))).deriv
  have hf : DifferentiableAt ℝ (fun t ↦ f (z.1,t)) z.2 :=
    ((hc z hz).differentiableAt one_ne_zero).comp _ ((differentiableAt_const _).prodMk
      differentiableAt_id)
  change ENNReal.ofReal |LinearMap.det (L z).toLinearMap| = _
  rw [hL,← he]
  exact congrArg ENNReal.ofReal (abs_deriv hf (hn z hz))

#print axioms image_estimate

end DefinableGradient.Return.Height
