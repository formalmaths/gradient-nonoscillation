module

public import DefinableGradient.HolderOriginalCircle
public import DefinableGradient.HolderOriginalGradient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Proposition 9.4 (nri:holderexample), the curve and gradient equations -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples
open Shear

local notation "rot" => Matrix.toEuclideanLin Shear.J

variable {k : ℕ} {a : ℝ → ℝ} {c : ℝ → Point 2} {θ : ℝ → Point 3}
    (hθ : ∀ t ∈ Ioi (0 : ℝ), a t = Real.exp (-t) ∧
      c t = Real.exp (-(k : ℝ) * t) • E (-t) ∧ θ t = triple (a t) (c t))
include hθ

/-- Proposition 9.4(vii) (nri:holderexample), eq:power-curve.
The planar amplitude is aᵏ, so the scalar coefficient of Jc is a⁻¹.
Differentiate the prescribed trajectory on the open time interval. -/
theorem power_curve (hk : 2 ≤ k) {v : Point 3 → Point 2} (hv :
    ∀ x y, triple x y ≠ 0 →
      v (triple x y) = (2 * x ^ (2 * k - 1) * (x ^ (2 * k) + ‖y‖ ^ 2)⁻¹) • rot y)
    {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    0 < a t ∧ ‖c t‖ = (a t) ^ k ∧ a t • v (θ t) = rot (c t) ∧
      HasDerivAt θ (triple (-a t) ((-(k : ℝ)) • c t - rot (c t))) t := by
  obtain ⟨ha,hc,he⟩ := hθ t ht
  have hp : 0 < a t := ha.symm ▸ Real.exp_pos _
  have hn : ‖c t‖ = (a t) ^ k := by
    rw [hc,ha,← Real.exp_natCast_mul,mul_neg,← neg_mul]
    exact (power_spiral k t).1
  refine ⟨hp,hn,?_,?_⟩
  · have hne : triple (a t) (c t) ≠ 0 := fun h ↦
      hp.ne' (congrArg (fun w : Point 3 ↦ w 0) h)
    rw [he,hv _ _ hne,hn,← pow_mul,Nat.mul_comm k 2,smul_smul]
    have hpow : a t ^ (2*k) = a t ^ (2*k-1) * a t := by
      rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ 2*k)]
    rw [hpow,show a t * (2 * a t ^ (2*k-1) *
      (a t ^ (2*k-1)*a t + a t ^ (2*k-1)*a t)⁻¹) = 1 by field_simp;ring,one_smul]
  · rw [ha,hc]
    have hda : HasDerivAt (fun r ↦ Real.exp (-r)) (-Real.exp (-t)) t := by
      simpa using! (hasDerivAt_id' t).neg.exp
    apply (triple_deriv hda (power_spiral (k : ℝ) t).2).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds ht] with r hr
    obtain ⟨ha,hc,he⟩ := hθ r hr
    rw [he,ha,hc]

#print axioms power_curve

/-- Proposition 9.4(vii) (nri:holderexample), eq:power-gradient.
The rotation is skew, so the shear is orthogonal to the planar part
of the gradient. Use the inverse from Lemma 9.3(i) in the flow law. -/
theorem power_flow (hk : 2 ≤ k) {F : Point 3 → ℝ}
    (hF : ∀ x y, F (triple x y) = (x ^ 2 + (k : ℝ) * ‖y‖ ^ 2) / 2)
    {v : Point 3 → Point 2} (hv :
    ∀ x y, triple x y ≠ 0 →
      v (triple x y) = (2 * x ^ (2 * k - 1) * (x ^ (2 * k) + ‖y‖ ^ 2)⁻¹) • rot y)
    {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    HasDerivAt θ (-metricGradient (B ∘ v) F (θ t)) t := by
  obtain ⟨hp,_,hv',hd⟩ := power_curve hθ hk hv ht
  have ho : ⟪c t, v (θ t)⟫ = 0 := by
    apply mul_left_cancel₀ hp.ne'
    rw [mul_zero,← real_inner_smul_right,hv',rotation_orth]
  have hg : gradient F (θ t) = triple (a t) ((k : ℝ) • c t) := by
    rw [(hθ _ ht).2.2,(power_gradient hF).2]
  have ho' : ⟪(k : ℝ) • c t, v (θ t)⟫ = 0 := by rw [real_inner_smul_left,ho,mul_zero]
  rw [metricGradient,hg,Function.comp_apply,shear_inverse_orthogonal _ _ _ ho',hv']
  have hn : -triple (a t) ((k : ℝ) • c t + rot (c t)) =
      triple (-a t) ((-(k : ℝ)) • c t - rot (c t)) := by
    rw [neg_smul,sub_eq_add_neg,← neg_add]
    ext i
    fin_cases i <;> rfl
  rwa [hn]

#print axioms power_flow

end DefinableGradient.Examples
