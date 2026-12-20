module

public import DefinableGradient.ReturnHeightMetricScale

/-! # The derivative estimate for a selected retained height -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.Height
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands InnerProductSpace

variable {C : Width} {q : ℕ} {W : Set (Point C.m)} {b τ l ρ H : ℝ}
  {φ : (Point C.m × ℝ) × ℝ → Point q} {O : Set (Point C.m × ℝ)} {i : Fin q}
  {ξ : Point C.m} {u θ ψ : Point C.m → ℝ} {v s : ℝ}

/-- Lemma 6.6 (nri:height, eq:height-metric). The full pointwise
estimate at a selected retained height, before restricting the base
by the clearance lemma. -/
theorem metric (hτ : 0 < τ) (hl : 0 < l) (hH : 1 ≤ H)
    (hg : ∀ x ∈ W, ‖(C.g x)⁻¹‖ ≤ H) (hO : O ⊆ C.U ×ˢ Ioi (0 : ℝ)) (ho : IsOpen O)
    (hy : MapsTo (physical C) (W ×ˢ radialRange) O) (hφ : ContDiffOn ℝ 1 φ (O ×ˢ Ioo 0 ρ))
    (hz : ((ξ, u ξ), θ ξ) ∈ retained C W b τ l ρ φ i)
    (hu : DifferentiableAt ℝ u ξ) (ht : DifferentiableAt ℝ θ ξ) (hp : DifferentiableAt ℝ ψ ξ)
    (he : ψ =ᶠ[𝓝 ξ] (fun x ↦ row C φ i x (u x) (θ x))) :
    u ξ * C.a ξ * dual C ξ (heightGradient (fun x ↦ φ x i) (physical C (ξ, u ξ)) (θ ξ)) /
      |deriv (row C φ i ξ (u ξ)) (θ ξ)| ≤
    τ / 4 + Real.sqrt H * (τ / 4 * ‖fderiv ℝ C.a ξ‖ + C.a ξ * ‖fderiv ℝ θ ξ‖) +
      Real.sqrt H * C.a ξ * (l⁻¹ * ‖fderiv ℝ ψ ξ‖ + τ / 4 * ‖fderiv ℝ u ξ‖) := by
  have hx : ξ ∈ W := hz.1
  have hv : u ξ ∈ radialRange := hz.2.1
  have hs : θ ξ ∈ Ioo 0 ρ := hz.2.2.1
  have hy' : physical C (ξ, u ξ) ∈ O := hy ⟨hx,hv⟩
  have ha : 0 < C.a ξ := C.width.2.1 ξ (hO hy').1
  have hv₀ : 0 ≤ u ξ := (by norm_num : (0 : ℝ) ≤ 3/5).trans hv.1
  have hf := selection hl hO ho hy hφ hz hu ht hp he
  let r := deriv (fun w ↦ row C φ i ξ w (θ ξ)) (u ξ)
  have h₁ := coordinate_bound hH (hg ξ hx) ha hv₀ (fun x ↦ row C φ i x (u ξ) (θ ξ)) r
  have h₂ : 0 < |deriv (row C φ i ξ (u ξ)) (θ ξ)| := hl.trans_le hz.2.2.2.2.1
  rw [partials i hO ho hy hφ hx hv hs]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hv₀ ha.le))
    h₂.le).trans (scale_bound (r := r) hτ ha hv h₂ (Real.sqrt_nonneg H)
      (norm_nonneg _) (norm_nonneg _) hz.2.2.2.2.2 hf)

#print axioms metric

end DefinableGradient.Return.Height
