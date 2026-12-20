module

public import DefinableGradient.HolderOriginalScale
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Proposition 9.4 (nri:holderexample), the annular test at arbitrary positive radius -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples
open Shear

local notation "rot" => Matrix.toEuclideanLin Shear.J


variable {k : ℕ} {v : Point 3 → Point 2}

/-- Proposition 9.4(vi) (nri:holderexample), eq:power-test. The jump
is computed for every positive x before choosing a small radius. -/
theorem power_jump (hk : 2 ≤ k) (hv :
    ∀ x y, triple x y ≠ 0 →
      v (triple x y) = (2 * x ^ (2 * k - 1) * (x ^ (2 * k) + ‖y‖ ^ 2)⁻¹) • rot y)
    {x : ℝ} (hx : 0 < x) :
    let y := x ^ k • E 0
    ‖v (triple x y) - v (triple x 0)‖ ≤
      ‖(B ∘ v) (triple x y) - (B ∘ v) (triple x 0)‖ ∧
    ‖v (triple x y) - v (triple x 0)‖ = x ^ (k - 1) := by
  intro y
  refine ⟨((shear_original _ _ _ _ shear_equations _).2.2.1 _).1,?_⟩
  have hne (u : Point 2) : triple x u ≠ 0 := fun h ↦
    hx.ne' (congrArg (fun w : Point 3 ↦ w 0) h)
  have hn : ‖y‖ = x ^ k := test_norm (pow_pos hx k)
  have he : x ^ (2 * k) = x ^ (2 * k - 1) * x := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ 2*k)]
  have hc : 2 * x ^ (2*k-1) * (x ^ (2*k) + ‖y‖ ^ 2)⁻¹ = x⁻¹ := by
    rw [hn,← pow_mul,Nat.mul_comm k 2,he]
    field_simp
    ring
  have hr : ‖rot y‖ = ‖y‖ := norm_rotation _
  rw [hv _ _ (hne y),hv _ _ (hne 0),map_zero,smul_zero,sub_zero,hc,norm_smul,hr,hn,
    Real.norm_of_nonneg (by positivity : 0 ≤ x⁻¹)]
  rw [← div_eq_inv_mul,div_eq_iff hx.ne',← pow_succ,Nat.sub_add_cancel (by omega)]

#print axioms power_jump

/-- Proposition 9.4(vi) (nri:holderexample). Reuse
the radius choice and test distances in the established annular test. -/
theorem power_failure (hk : 2 ≤ k) (hv :
    ∀ x y, triple x y ≠ 0 →
      v (triple x y) = (2 * x ^ (2 * k - 1) * (x ^ (2 * k) + ‖y‖ ^ 2)⁻¹) • rot y) :
    FailsAnnular (B ∘ v) := by
  apply annular_test
  intro x hx hq
  have hn := test_norm (pow_pos hx k)
  refine ⟨x^k • E 0,by rw [hn]; positivity,?_,?_⟩
  · rw [hn]
    have hp := pow_le_pow_of_le_one hx.le (by linarith : x ≤ 1) hk
    nlinarith
  obtain ⟨h₁,h₂⟩ := power_jump hk hv hx
  rw [hn,norm_sub_rev]
  apply le_trans _ h₁
  rw [h₂,inv_mul_le_iff₀ hx,← pow_succ',Nat.sub_add_cancel (by omega)]

#print axioms power_failure

end DefinableGradient.Examples
