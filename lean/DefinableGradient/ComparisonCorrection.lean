module

public import DefinableGradient.ComparisonPairing

/-! # The scaled estimate for the base connection -/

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

/-- Lemma 4.12 (nri:rows, eq:lift-correction). Multiply by the height and
insert the two observation tests into the bound on Γ. -/
theorem scaled_correction (hΛ : 1 ≤ Λ)
    (hm : ∀ b ∈ C.W, max ‖fderiv ℝ C.P b‖ (max ‖C.M (C.P b)‖ ‖(C.g b)⁻¹‖) ≤ Λ ∧
      ‖fderiv ℝ (C.M ∘ C.P) b‖ ≤ Λ * ‖b‖ ^ ((C.β : ℝ) - 1))
    (σ : Fin (dim C.m C.k) → Fin C.m → Fin C.q)
    (hσ : ∀ x ∈ C.O, ∀ i l, C.f x (σ i l) = jacobian C.P (base x) i l)
    (τ : Fin (C.m + 1) → Fin C.q)
    (hτ : ∀ x ∈ C.O, ∀ j, C.f x (τ j) =
      (‖x‖ ^ ((C.β : ℝ) - 1) • x : Point (C.m + 1)) j)
    (hcov : Cover C G L) (hsu : G ⊆ C.W) (hy : y ∈ C.annulus)
    (hb : base y ∈ G) (hr : C.a (base y) < ‖base y‖)
    (v : Point (C.m + 1)) (w : Point C.m) :
    Lift.last y * ‖correction C.g (base y) w (base v)‖ ≤
      Λ^4 * C.κ * ‖w‖ *
        (Real.sqrt (((dim C.m C.k).val : ℝ) * C.m) + 3 * Real.sqrt (C.m + 1 : ℝ) / C.β) *
        ‖toEuclideanLin (L y) v‖ := by
  have hs : 0 < Lift.last y := (annular C hy).2.1.2
  have hβ : 0 < (C.β : ℝ) := by exact_mod_cast C.flow.hβ.1
  have hJ := jacobian_test C σ hσ hcov hy hb v
  have hu := radial_test C τ hτ hcov hy hb hr v
  have hψ := hu.1.trans hu.2
  have hΓ := correction_bound C hΛ hm (hsu hb) w (base v)
  refine (mul_le_mul_of_nonneg_left hΓ hs.le).trans ?_
  have hn := mul_nonneg (pow_nonneg (zero_le_one.trans hΛ) 4) (norm_nonneg w)
  have h := mul_le_mul_of_nonneg_left
    (add_le_add hJ (mul_le_mul_of_nonneg_left hψ (by norm_num : (0 : ℝ) ≤ 3/2))) hn
  dsimp only at h
  field_simp at h ⊢
  linarith only [h]

#print axioms scaled_correction

end DefinableGradient.Lift.Comparison
