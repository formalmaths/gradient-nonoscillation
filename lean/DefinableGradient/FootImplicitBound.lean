module

public import DefinableGradient.FootBase

/-! # Implicit differentiation along either coordinate -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:varphi). Differentiate the
implicit equation along a parameter slice. Solve for the derivative of
the branch using the inverse matrix from eq:disk:solution. -/
theorem implicit_bound {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {m : ℕ}
    {x : X} {p : X → Y} {q : X → Point m} {f : Y × Point m → Point m} {H : ℝ}
    (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x)
    (hf : DifferentiableAt ℝ f (p x, q x))
    (he : ∀ᶠ t in 𝓝 x, f (p t, q t) = 0)
    (hd : (jacobian (fun t ↦ f (p x, t)) (q x)).det ≠ 0)
    (hb : ‖(jacobian (fun t ↦ f (p x, t)) (q x))⁻¹‖ ≤ H) :
    ‖fderiv ℝ q x‖ ≤ H * ‖fderiv ℝ (fun t ↦ f (p t, q x)) x‖ := by
  let A := jacobian (fun t ↦ f (p x,t)) (q x)
  let B := fderiv ℝ (fun t ↦ f (p t,q x)) x
  let L := fderiv ℝ f (p x,q x)
  have h₀ := hf.hasFDerivAt.comp x (hp.hasFDerivAt.prodMk hq.hasFDerivAt)
  have hz := h₀.unique ((hasFDerivAt_const (𝕜 := ℝ) (0 : Point m) x).congr_of_eventuallyEq
    (show f ∘ (fun t ↦ (p t,q t)) =ᶠ[𝓝 x] (fun _ ↦ 0) from he))
  have h₁ := hf.hasFDerivAt.comp x (hp.hasFDerivAt.prodMk (hasFDerivAt_const (q x) x))
  have h₂ := hf.hasFDerivAt.comp (q x)
    ((hasFDerivAt_const (p x) (q x)).prodMk (hasFDerivAt_id (q x)))
  have hq' (v : X) : fderiv ℝ q x v = chartAction A⁻¹ (-(B v)) := by
    have h : L (fderiv ℝ p x v, fderiv ℝ q x v) = 0 :=
      DFunLike.congr_fun hz v
    have hB : B v = L (fderiv ℝ p x v,0) := DFunLike.congr_fun h₁.fderiv v
    have hA (u : Point m) : toEuclideanLin A u = L (0,u) := by
      unfold A
      rw [jacobian,LinearEquiv.apply_symm_apply]
      exact DFunLike.congr_fun h₂.fderiv u
    have hsub : -(B v) = toEuclideanLin A (fderiv ℝ q x v) := by
      rw [hB,hA,neg_eq_iff_add_eq_zero,← map_add]
      simpa only [Prod.mk_add_mk,zero_add,add_zero] using h
    rw [hsub]
    change _ = toEuclideanLin A⁻¹ _
    rw [← rectangular_action,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),Rotation.act_one]
  have hH := (norm_nonneg _).trans hb
  refine (fderiv ℝ q x).opNorm_le_bound (by positivity) fun v ↦ ?_
  rw [hq']
  refine (Freezing.action hb _).trans ?_
  rw [norm_neg,mul_assoc]
  exact mul_le_mul_of_nonneg_left (B.le_opNorm v) hH

#print axioms implicit_bound

end DefinableGradient.NormalChart.Foot
