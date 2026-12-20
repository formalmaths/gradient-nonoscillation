module

public import DefinableGradient.ReturnCentralPayGradient
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The three normalized variables in the field estimate -/

@[expose] public section
noncomputable section
open Set
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.Central
open Matrix NormalChart

variable {m k l p : ℕ} {a R μ γ κ K τ α ν lam π : ℝ} {A : Point k} {q de dH dχ X c : Point m}
  {G : Mat m} {L : Mat (m + 1)} {W : Point (m + 1)}
  {dζ : Point m × ℝ →L[ℝ] Point m × ℝ} {dψ : Point m →L[ℝ] Point l}
  {dj : Point m →L[ℝ] Point p} {dσ : Point m →L[ℝ] Point k}

variable {Δ Θ Ξ t : ℝ}

/-- Lemma 6.4 (nri:central, eq:central-variables). Divide by the positive
label derivative. Estimate Dψ on X with the amplified bound and on c − X
with the small operator norm of the observation. -/
theorem observation_bound (ha : 0 < a) (hl : 0 < lam)
    (hclear : a * ‖dψ‖ ≤ τ) (hpacket : ∀ w, ‖dψ w‖ ≤ τ * ‖dj w‖)
    (hcost : a ^ 2 * ‖dj X‖ ≤ γ * lam)
    (hΔ : lam * Δ = a * ‖c - X‖) (hΘ : lam * Θ = a ^ 2 * |t|)
    (hΞ : lam * Ξ = a ^ 2 * ‖dψ c‖) :
    0 ≤ Δ ∧ 0 ≤ Θ ∧ 0 ≤ Ξ ∧ Ξ ≤ τ * (γ + Δ) := by
  have ht := (mul_nonneg ha.le (norm_nonneg _)).trans hclear
  have hsum : ‖dψ c‖ ≤ ‖dψ X‖ + ‖dψ (c - X)‖ := by
    have h := norm_add_le (dψ X) (dψ (c - X))
    rwa [← map_add,add_sub_cancel] at h
  refine ⟨nonneg_of_mul_nonneg_right (hΔ.symm ▸ mul_nonneg ha.le (norm_nonneg _)) hl,
    nonneg_of_mul_nonneg_right (hΘ.symm ▸ mul_nonneg (sq_nonneg _) (abs_nonneg _)) hl,
    nonneg_of_mul_nonneg_right (hΞ.symm ▸ mul_nonneg (sq_nonneg _) (norm_nonneg _)) hl,?_⟩
  apply le_of_mul_le_mul_left _ hl
  rw [hΞ]
  calc
    _ ≤ a ^ 2 * (τ * ‖dj X‖ + ‖dψ‖ * ‖c - X‖) :=
      mul_le_mul_of_nonneg_left (hsum.trans (add_le_add (hpacket X) (dψ.le_opNorm _))) (sq_nonneg _)
    _ = τ * (a ^ 2 * ‖dj X‖) + (a * ‖dψ‖) * (a * ‖c - X‖) := by ring
    _ ≤ τ * (γ * lam) + τ * (a * ‖c - X‖) :=
      add_le_add (mul_le_mul_of_nonneg_left hcost ht)
        (mul_le_mul_of_nonneg_right hclear (by positivity))
    _ = _ := by rw [← hΔ]; ring

/-- Lemma 6.4 (nri:central, eq:central-absorb). Apply the field estimates
to the base and radial variables separately, then use the gradient and
cost estimates to remove the two error terms. -/
theorem field_bounds (ha : 0 < a) (hl : 0 < lam)
    (hfield : max (a⁻¹ * ‖c + toEuclideanLin G⁻¹ dH‖)
      ((a ^ 2)⁻¹ * |a ^ 2 * t + π|) ≤ K * ‖dψ c‖ + τ * |t|)
    (hπ : |π| ≤ γ * lam) (hg : a * ‖toEuclideanLin G⁻¹ dH + X‖ ≤ τ * γ * lam)
    (hΔ : lam * Δ = a * ‖c - X‖) (hΘ : lam * Θ = a ^ 2 * |t|)
    (hΞ : lam * Ξ = a ^ 2 * ‖dψ c‖) :
    Δ ≤ τ * γ + K * Ξ + τ * Θ ∧ Θ ≤ γ + K * Ξ + τ * Θ := by
  obtain ⟨hc,ht⟩ := max_le_iff.mp hfield
  rw [inv_mul_le_iff₀ ha] at hc
  rw [inv_mul_le_iff₀ (sq_pos_of_pos ha)] at ht
  have he : a ^ 2 * (K * ‖dψ c‖ + τ * |t|) = lam * (K * Ξ + τ * Θ) := by
    rw [mul_add lam,mul_left_comm lam K,mul_left_comm lam τ,hΞ,hΘ]
    ring
  constructor
  · apply le_of_mul_le_mul_left _ hl
    rw [hΔ]
    have hsub := norm_sub_le (c + toEuclideanLin G⁻¹ dH) (toEuclideanLin G⁻¹ dH + X)
    rw [show c + toEuclideanLin G⁻¹ dH - (toEuclideanLin G⁻¹ dH + X) = c - X by abel] at hsub
    calc
      _ ≤ a * (‖c + toEuclideanLin G⁻¹ dH‖ + ‖toEuclideanLin G⁻¹ dH + X‖) :=
        mul_le_mul_of_nonneg_left hsub ha.le
      _ ≤ a ^ 2 * (K * ‖dψ c‖ + τ * |t|) + τ * γ * lam := by
        rw [mul_add,sq, mul_assoc a a]
        exact add_le_add (mul_le_mul_of_nonneg_left hc ha.le) hg
      _ = _ := by rw [he]; ring
  · apply le_of_mul_le_mul_left _ hl
    rw [hΘ]
    have hsub := abs_sub (a ^ 2 * t + π) π
    rw [add_sub_cancel_right,abs_mul,abs_of_nonneg (sq_nonneg a)] at hsub
    exact (hsub.trans (add_le_add ht hπ)).trans_eq (by rw [he]; ring)

#print axioms observation_bound
#print axioms field_bounds

end DefinableGradient.Return.Central
