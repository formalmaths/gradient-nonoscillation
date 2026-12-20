module

public import DefinableGradient.ReturnHeightMetricPartials

/-! # The derivative along a selected height -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.Height
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands InnerProductSpace

/-- Lemma 6.6 (nri:height, eq:height-selection). Differentiate the
identity holding near the selected point. Split its differential into
the base, radial and label contributions. -/
theorem selection_derivative {m : ℕ} {u θ ψ : Point m → ℝ} {ξ : Point m}
    {F : Point m → ℝ → ℝ → ℝ}
    (hf : DifferentiableAt ℝ (fun w : (Point m × ℝ) × ℝ ↦ F w.1.1 w.1.2 w.2)
      ((ξ, u ξ), θ ξ))
    (hu : DifferentiableAt ℝ u ξ) (ht : DifferentiableAt ℝ θ ξ) (hp : DifferentiableAt ℝ ψ ξ)
    (he : ψ =ᶠ[𝓝 ξ] (fun x ↦ F x (u x) (θ x))) :
    fderiv ℝ (fun x ↦ F x (u ξ) (θ ξ)) ξ =
      fderiv ℝ ψ ξ - deriv (fun r ↦ F ξ r (θ ξ)) (u ξ) • fderiv ℝ u ξ -
        deriv (F ξ (u ξ)) (θ ξ) • fderiv ℝ θ ξ := by
  let L := fderiv ℝ (fun w : (Point m × ℝ) × ℝ ↦ F w.1.1 w.1.2 w.2) ((ξ,u ξ),θ ξ)
  have h₁ : HasDerivAt (fun r ↦ ((ξ,r),θ ξ)) ((0,1),0) (u ξ) :=
    ((hasDerivAt_const _ ξ).prodMk (hasDerivAt_id' _)).prodMk (hasDerivAt_const _ (θ ξ))
  have h₂ : HasDerivAt (fun s ↦ ((ξ,u ξ),s)) ((0,0),1) (θ ξ) :=
    (hasDerivAt_const _ (ξ,u ξ)).prodMk (hasDerivAt_id' _)
  have hh₁ := hf.hasFDerivAt.comp_hasDerivAt (u ξ) h₁
  have hh₂ := hf.hasFDerivAt.comp_hasDerivAt (θ ξ) h₂
  have hv : deriv (fun r ↦ F ξ r (θ ξ)) (u ξ) = L ((0,1),0) :=
    hh₁.deriv
  have hs : deriv (F ξ (u ξ)) (θ ξ) = L ((0,0),1) :=
    hh₂.deriv
  apply ContinuousLinearMap.ext
  intro w
  have h₀ := (hasFDerivAt_id (𝕜 := ℝ) ξ).prodMk (hasFDerivAt_const (u ξ) ξ)
  have h₃ := hf.hasFDerivAt.comp ξ (h₀.prodMk (hasFDerivAt_const (θ ξ) ξ))
  have hx : fderiv ℝ (fun x ↦ F x (u ξ) (θ ξ)) ξ w = L ((w,0),0) :=
    DFunLike.congr_fun h₃.fderiv w
  have hj := (hasFDerivAt_id ξ).prodMk hu.hasFDerivAt
  have h₄ := hf.hasFDerivAt.comp ξ (hj.prodMk ht.hasFDerivAt)
  have hψ : fderiv ℝ ψ ξ w = L ((w,fderiv ℝ u ξ w),fderiv ℝ θ ξ w) :=
    DFunLike.congr_fun (hp.hasFDerivAt.unique (h₄.congr_of_eventuallyEq he)) w
  have hw : ((w,fderiv ℝ u ξ w),fderiv ℝ θ ξ w) =
      ((w,(0 : ℝ)),(0 : ℝ)) + fderiv ℝ u ξ w • (((0 : Point m),(1 : ℝ)),(0 : ℝ)) +
        fderiv ℝ θ ξ w • (((0 : Point m),(0 : ℝ)),(1 : ℝ)) := by
    ext <;> simp
  change _ = fderiv ℝ ψ ξ w - deriv (fun r ↦ F ξ r (θ ξ)) (u ξ) * fderiv ℝ u ξ w -
    deriv (F ξ (u ξ)) (θ ξ) * fderiv ℝ θ ξ w
  rw [hx,hψ,hv,hs,hw,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

#print axioms selection_derivative

end DefinableGradient.Return.Height
