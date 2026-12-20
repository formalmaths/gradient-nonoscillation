module

public import DefinableGradient.ReturnExclusionCounts

/-! # The determinant in the regular row count -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

namespace Regular

variable {X : Set (ℝ × ℝ)} {t f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}

/-- Proposition 6.8 (prop:return, before eq:return-regular-count).
The row map (v,s) ↦ (s,g(v,s)) has determinant −∂ᵥg. -/
theorem determinant (hg : DifferentiableAt ℝ g p) :
    LinearMap.det (fderiv ℝ (fun z ↦ (z.2, g z)) p).toLinearMap =
      -deriv (fun r ↦ g (r, p.2)) p.1 := by
  have he : deriv (fun r ↦ g (r, p.2)) p.1 = fderiv ℝ g p (1, 0) :=
    (hg.hasFDerivAt.comp_hasDerivAt (l := g) (f := fun r ↦ (r, p.2)) p.1
      ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
  have hd := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.prodMk hg.hasFDerivAt).fderiv
  erw [he, hd, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero,
    Module.Basis.finTwoProd_one, Module.Basis.coe_finTwoProd_repr]
  change (0 : ℝ) * fderiv ℝ g p (0, 1) - 1 * fderiv ℝ g p (1, 0) = _
  ring

/-- Proposition 6.8 (prop:return, eq:return-regular-count).
Compose the level map with (v,s) ↦ (v,F(v,s)). Derivative
multiplicativity and the preceding determinant calculation transfer
each nonzero radial derivative to a nonsingular level. -/
theorem nonsingular {F : ℝ × ℝ → ℝ}
    (hF : DifferentiableAt ℝ F p)
    (ht : DifferentiableAt ℝ t (p.1, F p)) (hf : DifferentiableAt ℝ f (p.1, F p))
    (he : ∀ᶠ z in 𝓝 p, t (z.1, F z) = z.2 ∧ f (z.1, F z) = g z)
    (hn : deriv (fun r ↦ g (r, p.2)) p.1 ≠ 0) :
    LinearMap.det (fderiv ℝ (fun z ↦ (t z, f z)) (p.1, F p)).toLinearMap ≠ 0 := by
  let P := fun z ↦ (z.1, F z)
  let Q := fun z ↦ (t z, f z)
  have hd : DifferentiableAt ℝ P p := differentiableAt_fst.prodMk hF
  have hq : DifferentiableAt ℝ Q (P p) := ht.prodMk hf
  have hid : Q ∘ P =ᶠ[𝓝 p] (fun z ↦ (z.2, g z)) :=
    he.mono fun _ h ↦ Prod.ext h.1 h.2
  have hg : DifferentiableAt ℝ g p := ((hq.comp p hd).congr_of_eventuallyEq hid.symm).snd
  have hp := ((hq.hasFDerivAt.comp p hd.hasFDerivAt).congr_of_eventuallyEq hid.symm).fderiv
  have h := determinant hg
  rw [hp] at h
  change LinearMap.det ((fderiv ℝ Q (P p)).toLinearMap.comp (fderiv ℝ P p).toLinearMap) = _ at h
  rw [LinearMap.det_comp] at h
  exact left_ne_zero_of_mul (h.trans_ne (neg_ne_zero.mpr hn))

#print axioms determinant
#print axioms nonsingular

end DefinableGradient.Polar.Exclusion.Regular
