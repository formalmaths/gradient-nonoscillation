module

public import DefinableGradient.ReturnHeightMetricChain

/-! # The selected base derivative relative to the height derivative -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.Height
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands InnerProductSpace

variable {C : Width} {q : ℕ} {W : Set (Point C.m)} {b τ l ρ H : ℝ}
  {φ : (Point C.m × ℝ) × ℝ → Point q} {O : Set (Point C.m × ℝ)} {i : Fin q}
  {ξ : Point C.m} {u θ ψ : Point C.m → ℝ} {v s : ℝ}

/-- Lemma 6.6 (nri:height, eq:height-selection). Estimate the three
terms in the differentiated selection and divide by the lower-bounded
absolute value of the label derivative. -/
theorem selection (hl : 0 < l) (hO : O ⊆ C.U ×ˢ Ioi (0 : ℝ)) (ho : IsOpen O)
    (hy : MapsTo (physical C) (W ×ˢ radialRange) O) (hφ : ContDiffOn ℝ 1 φ (O ×ˢ Ioo 0 ρ))
    (hz : ((ξ, u ξ), θ ξ) ∈ retained C W b τ l ρ φ i)
    (hu : DifferentiableAt ℝ u ξ) (ht : DifferentiableAt ℝ θ ξ) (hp : DifferentiableAt ℝ ψ ξ)
    (he : ψ =ᶠ[𝓝 ξ] (fun x ↦ row C φ i x (u x) (θ x))) :
    ‖fderiv ℝ (fun x ↦ row C φ i x (u ξ) (θ ξ)) ξ‖ / |deriv (row C φ i ξ (u ξ)) (θ ξ)| ≤
      l⁻¹ * ‖fderiv ℝ ψ ξ‖ + τ / 4 * ‖fderiv ℝ u ξ‖ + ‖fderiv ℝ θ ξ‖ := by
  let z := ((ξ, u ξ), θ ξ)
  have hf := (row_smooth i hO ho hφ (z := z)
    (hy ⟨hz.1,hz.2.1⟩) hz.2.2.1).differentiableAt one_ne_zero
  let r := deriv (fun w ↦ row C φ i ξ w (θ ξ)) (u ξ)
  let t := deriv (row C φ i ξ (u ξ)) (θ ξ)
  have hs : l ≤ |t| := hz.2.2.2.2.1
  have hr : 4 * |r| ≤ τ * |t| := hz.2.2.2.2.2
  have h₁ : ‖fderiv ℝ ψ ξ‖ ≤ l⁻¹ * ‖fderiv ℝ ψ ξ‖ * |t| := by
    calc
      _ = l⁻¹ * ‖fderiv ℝ ψ ξ‖ * l := by rw [mul_right_comm,inv_mul_cancel₀ hl.ne',one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  have h₂ : ‖r • fderiv ℝ u ξ‖ ≤ τ / 4 * ‖fderiv ℝ u ξ‖ * |t| := by
    rw [norm_smul,Real.norm_eq_abs,mul_right_comm (τ / 4)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) (norm_nonneg _)
  have h₃ : ‖t • fderiv ℝ θ ξ‖ = ‖fderiv ℝ θ ξ‖ * |t| := by
    rw [norm_smul,Real.norm_eq_abs,mul_comm]
  refine (div_le_iff₀ (hl.trans_le hs)).mpr ?_
  rw [selection_derivative (F := row C φ i) hf hu ht hp he,add_mul,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) h₃.le)

#print axioms selection

end DefinableGradient.Return.Height
