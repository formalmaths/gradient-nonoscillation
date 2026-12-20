module

public import DefinableGradient.ReturnExclusionInverseChart

/-! # Differentiating the inverse label identity -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

variable {ℓ : ℕ} {Z : Set (Point ℓ × ℝ)} {V : Set (Point ℓ)} {ρ : ℝ}
  {F S : Point ℓ × ℝ → ℝ} {y : Point ℓ} {s E : ℝ}

/-- Proposition 6.8 (prop:return, eq:return-inverse-gradient).
Differentiate S(y,F(y,s)) = s near the point, first on the last axis
and then on arbitrary horizontal directions. -/
theorem inverse_derivative (hd : DifferentiableAt ℝ F (y, s))
    (hc : DifferentiableAt ℝ S (y, F (y, s)))
    (hi : (fun z ↦ S (z.1, F z)) =ᶠ[𝓝 (y, s)] Prod.snd) :
    deriv (fun t ↦ S (y, t)) (F (y, s)) * deriv (fun t ↦ F (y, t)) s = 1 ∧
    fderiv ℝ (fun x ↦ S (x, F (y, s))) y =
      -(deriv (fun t ↦ F (y, t)) s)⁻¹ • fderiv ℝ (fun x ↦ F (x, s)) y := by
  let E := F (y,s)
  let L := fderiv ℝ S (y,E)
  have hh := hc.hasFDerivAt.comp (y,s) (hasFDerivAt_fst.prodMk hd.hasFDerivAt)
  have hd' := (hh.congr_of_eventuallyEq hi.symm).unique hasFDerivAt_snd
  have h (v : Point ℓ × ℝ) : L (v.1,fderiv ℝ F (y,s) v) = v.2 :=
    DFunLike.congr_fun hd' v
  have hr (b : Point ℓ) (t : ℝ) : L (b,t) =
      fderiv ℝ (fun x ↦ S (x,E)) y b + t * deriv (fun r ↦ S (y,r)) E := by
    rw [show (b,t) = (b,(0 : ℝ)) + t • ((0 : Point ℓ),(1 : ℝ)) by ext <;> simp,
      map_add,map_smul,smul_eq_mul]
    exact congrArg₂ (· + ·) (Levels.EnergyBands.at_fixed hc b)
      (congrArg (t * ·) (Levels.EnergyBands.vertical hc))
  have h₀ : deriv (fun r ↦ S (y,r)) E * deriv (fun t ↦ F (y,t)) s = 1 := by
    have hv := h (0,1)
    rw [hr,Levels.EnergyBands.vertical hd] at hv
    change _ + _ = (1 : ℝ) at hv
    simpa only [map_zero,zero_add,mul_comm] using hv
  refine ⟨h₀,?_⟩
  apply ContinuousLinearMap.ext
  intro b
  have hb := h (b,0)
  rw [hr,Levels.EnergyBands.at_fixed hd] at hb
  change fderiv ℝ (fun x ↦ S (x,E)) y b +
    fderiv ℝ (fun x ↦ F (x,s)) y b * deriv (fun r ↦ S (y,r)) E = 0 at hb
  rw [eq_inv_of_mul_eq_one_left h₀] at hb
  change fderiv ℝ (fun x ↦ S (x,E)) y b =
    -(deriv (fun t ↦ F (y,t)) s)⁻¹ * fderiv ℝ (fun x ↦ F (x,s)) y b
  rw [eq_neg_of_add_eq_zero_left hb,neg_mul,mul_comm]

#print axioms inverse_derivative

end DefinableGradient.Polar.Exclusion
