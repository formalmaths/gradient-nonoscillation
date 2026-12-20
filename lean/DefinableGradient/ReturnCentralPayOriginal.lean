module

public import DefinableGradient.ReturnCentralPayAbsorb

/-! # The pointwise payment in the proof of Lemma 6.4 -/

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

/-- Lemma 6.4 (nri:central, eq:central-amplified through eq:central-final).
Pointwise argument at a retained triple with s = χ(y,R,v). Solve for
the two velocities, introduce Δ, Θ and Ξ, and pay the field estimate.
The fixed partial derivatives and linear maps are evaluated at that triple. -/
theorem pointwise (ha : 0 < a) (hμ : 0 < μ) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hκ : 0 < κ) (hK : 1 ≤ K) (hτ : τ = (16 * K)⁻¹)
    (hα : 0 < α) (hG : ‖G⁻¹‖ ≤ α) (hν : ν = (2 * α)⁻¹ * τ * γ) (hl : 0 < lam)
    (hreserve : μ ^ 2 = ‖A‖ ^ 2 + a ^ 2 * ‖dj (toEuclideanLin G⁻¹ q)‖ ^ 2)
    (hdisk : de = q + a • toEuclideanLin (toEuclideanLin.symm dσ.toLinearMap).transpose A)
    (hbase : dH = de - lam • dχ) (hsmall : max (a * μ) |π| ≤ γ * lam)
    (hscaled : a * max ‖dσ‖ ‖dχ‖ ≤ ν) (hclear : a * ‖dψ‖ ≤ τ)
    (hpacket : ∀ w, ‖dψ w‖ ≤ τ * ‖dj w‖)
    (hpayment : ∀ c t, LinearMap.det dζ.toLinearMap ≠ 0 ∧
      a * R * ‖toEuclideanLin L (Cap.pair (dζ (c, t)))‖ ≤
        κ * a ^ 2 * ((1 + τ) * |t| + K * ‖dψ c‖))
    (hfield : ∀ c t, Cap.pair (dζ (c, t)) = -W →
      max (a⁻¹ * ‖c + toEuclideanLin G⁻¹ dH‖) ((a ^ 2)⁻¹ * |a ^ 2 * t + π|) ≤
        K * ‖dψ c‖ + τ * |t|) :
    a * R * ‖toEuclideanLin L W‖ ≤ 3 * κ * γ * lam := by
  let X := -toEuclideanLin G⁻¹ q
  obtain ⟨c,t,hct⟩ := solve (hpayment 0 0).1 W
  have hpaid := (hpayment c t).2
  rw [hct,map_neg,norm_neg] at hpaid
  have haux := hfield c t hct
  obtain ⟨hcost,hπ⟩ := max_le_iff.mp (cost ha hμ hreserve hsmall)
  obtain ⟨hA,hX⟩ := max_le_iff.mp hcost
  obtain ⟨hg,hg'⟩ := gradient_error ha hγ hα hG hν hl hdisk hbase hscaled hA
  let Δ := a * ‖c - X‖ / lam
  let Θ := a ^ 2 * |t| / lam
  let Ξ := a ^ 2 * ‖dψ c‖ / lam
  have hΔ : lam * Δ = a * ‖c - X‖ := mul_div_cancel₀ _ hl.ne'
  have hΘ : lam * Θ = a ^ 2 * |t| := mul_div_cancel₀ _ hl.ne'
  have hΞ : lam * Ξ = a ^ 2 * ‖dψ c‖ := mul_div_cancel₀ _ hl.ne'
  obtain ⟨hd,ht,_,hx⟩ := observation_bound ha hl hclear hpacket hX hΔ hΘ hΞ
  obtain ⟨h₁,h₂⟩ := field_bounds ha hl haux hπ (hg.trans hg') hΔ hΘ hΞ
  obtain ⟨hτ',_,_,ht',hx'⟩ := absorb hγ.1 hK hτ hd ht hx h₁ h₂
  exact payment hγ.1 hκ hl hpaid hΘ hΞ hτ' ht' ht hx'

#print axioms pointwise

end DefinableGradient.Return.Central
