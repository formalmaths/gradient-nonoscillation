module

public import DefinableGradient.ReturnCentralPayVariables
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absorption with the prescribed parameter and the payment estimate -/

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

variable {Δ Θ Ξ t M : ℝ}

/-- Lemma 6.4 (nri:central, eq:central-absorb). Substitute Kτ = 1/16
and τ ≤ 1/16. Add the two inequalities before absorbing one eighth
of the sum and using the bound for Ξ again. -/
theorem absorb (hγ : 0 < γ) (hK : 1 ≤ K) (hτ : τ = (16 * K)⁻¹)
    (hΔ : 0 ≤ Δ) (hΘ : 0 ≤ Θ) (hx : Ξ ≤ τ * (γ + Δ))
    (hd : Δ ≤ τ * γ + K * Ξ + τ * Θ) (ht : Θ ≤ γ + K * Ξ + τ * Θ) :
    τ ≤ 1 / 16 ∧ Δ + Θ ≤ 19 * γ / 16 + (Δ + Θ) / 8 ∧
    Δ + Θ ≤ 2 * γ ∧ Θ ≤ 2 * γ ∧ K * Ξ ≤ 3 * γ / 16 := by
  have hk := zero_lt_one.trans_le hK
  have he : K * τ = 1 / 16 := by rw [hτ]; field_simp
  have hτ' : τ ≤ 1 / 16 := by
    have hp : 0 < τ := by rw [hτ]; positivity
    exact (le_mul_of_one_le_left hp.le hK).trans_eq he
  have hX : K * Ξ ≤ 1 / 16 * (γ + Δ) := by
    have hh := mul_le_mul_of_nonneg_left hx hk.le
    rwa [← mul_assoc,he] at hh
  have hs : Δ + Θ ≤ 19 * γ / 16 + (Δ + Θ) / 8 := by
    linarith only [hd,ht,hX,mul_le_mul_of_nonneg_right hτ' hγ.le,
      mul_le_mul_of_nonneg_right hτ' hΘ]
  have hs' : Δ + Θ ≤ 2 * γ := by linarith only [hs,hγ]
  exact ⟨hτ',hs,hs',(le_add_of_nonneg_left hΔ).trans hs',by linarith only [hX,hs',hΘ]⟩

/-- Lemma 6.4 (nri:central, eq:central-paid, eq:central-final).
Insert the normalized variables in the payment estimate and use
Θ ≤ 2γ and KΞ ≤ 3γ/16 to obtain the stated factor three. -/
theorem payment (hγ : 0 < γ) (hκ : 0 < κ) (hl : 0 < lam)
    (hpay : M ≤ κ * a ^ 2 * ((1 + τ) * |t| + K * ‖dψ c‖))
    (hΘ : lam * Θ = a ^ 2 * |t|) (hΞ : lam * Ξ = a ^ 2 * ‖dψ c‖)
    (hτ : τ ≤ 1 / 16) (ht : Θ ≤ 2 * γ) (ht' : 0 ≤ Θ) (hx : K * Ξ ≤ 3 * γ / 16) :
    M ≤ 3 * κ * γ * lam := by
  have h : (1 + τ) * Θ + K * Ξ ≤ 3 * γ := by
    linarith only [hγ,ht,hx,mul_le_mul_of_nonneg_right hτ ht']
  calc
    _ ≤ κ * a ^ 2 * ((1 + τ) * |t| + K * ‖dψ c‖) := hpay
    _ = κ * lam * ((1 + τ) * Θ + K * Ξ) := by
      calc
        _ = κ * ((1 + τ) * (a ^ 2 * |t|) + K * (a ^ 2 * ‖dψ c‖)) := by ring
        _ = _ := by rw [← hΘ,← hΞ]; ring
    _ ≤ κ * lam * (3 * γ) := mul_le_mul_of_nonneg_left h (mul_pos hκ hl).le
    _ = _ := by ring

#print axioms absorb
#print axioms payment

end DefinableGradient.Return.Central
