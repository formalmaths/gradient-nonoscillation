module

public import DefinableGradient.ReturnExclusionInverseDerivative

/-! # The inverse derivative and membership in the positive smooth domain -/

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
The open band image gives a smooth neighborhood in the attained
set, and the reciprocal derivative is positive there. The final
identity is an equality of base covectors. -/
theorem inverse_gradient (ho : IsOpen V) (hc : ContDiffOn ℝ 2 F (V ×ˢ Ioo 0 ρ))
    (hm : ∀ y ∈ V, ∀ s ∈ Ioo 0 ρ, (y, F (y, s)) ∈ Z)
    (hi : ∀ y ∈ V, ∀ s ∈ Ioo 0 ρ, 0 < deriv (fun t ↦ F (y, t)) s ∧ S (y, F (y, s)) = s)
    (hy : y ∈ V) (hs : s ∈ Ioo 0 ρ) (he : E = F (y, s)) :
    (y, E) ∈ smoothDomain Z S ∧
    deriv (fun t ↦ S (y, t)) E * deriv (fun t ↦ F (y, t)) s = 1 ∧
    fderiv ℝ (fun x ↦ S (x, E)) y =
      -(deriv (fun t ↦ F (y, t)) s)⁻¹ • fderiv ℝ (fun x ↦ F (x, s)) y := by
  subst E
  let B := (fun z ↦ (z.1,F z)) '' (V ×ˢ Ioo 0 ρ)
  obtain ⟨hsub,hB,hcB⟩ := band_inverse ho hc hm hi
  have hz : (y,s) ∈ V ×ˢ Ioo 0 ρ := ⟨hy,hs⟩
  have hmem : (y,F (y,s)) ∈ B := ⟨(y,s),hz,rfl⟩
  have hA := (ho.prod isOpen_Ioo).mem_nhds hz
  have h₁ := (hc.contDiffAt hA).differentiableAt (by norm_num)
  have h₂ := (hcB.contDiffAt (hB.mem_nhds hmem)).differentiableAt (by norm_num)
  have h₃ : (fun z ↦ S (z.1,F z)) =ᶠ[𝓝 (y,s)] Prod.snd := by
    filter_upwards [hA] with z h using (hi z.1 h.1 z.2 h.2).2
  have hd := inverse_derivative h₁ h₂ h₃
  refine ⟨smoothDomain_mem.mpr ⟨⟨B,hsub,hB,hmem,hcB⟩,?_⟩,hd⟩
  exact (eq_inv_of_mul_eq_one_left hd.1).symm ▸ inv_pos.mpr (hi y hy s hs).1

/-- Proposition 6.8 (prop:return, eq:return-inverse-gradient and
eq:return-row-identities). Recover the parameter and identify the
base covector with its Euclidean gradient for the row formula. -/
theorem inverse_gradient_vector (ho : IsOpen V) (hc : ContDiffOn ℝ 2 F (V ×ˢ Ioo 0 ρ))
    (hm : ∀ y ∈ V, ∀ s ∈ Ioo 0 ρ, (y, F (y, s)) ∈ Z)
    (hi : ∀ y ∈ V, ∀ s ∈ Ioo 0 ρ, 0 < deriv (fun t ↦ F (y, t)) s ∧ S (y, F (y, s)) = s)
    (hy : y ∈ V) (hs : s ∈ Ioo 0 ρ) (he : E = F (y, s)) :
    S (y, E) = s ∧ gradient (fun x ↦ S (x, E)) y =
      -(deriv (fun t ↦ F (y, t)) s)⁻¹ • gradient (fun x ↦ F (x, s)) y := by
  refine ⟨he.symm ▸ (hi y hy s hs).2,?_⟩
  rw [gradient,gradient,(inverse_gradient ho hc hm hi hy hs he).2.2,map_smul]

#print axioms inverse_gradient
#print axioms inverse_gradient_vector

end DefinableGradient.Polar.Exclusion
