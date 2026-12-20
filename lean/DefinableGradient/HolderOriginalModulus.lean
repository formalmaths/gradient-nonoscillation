module

public import DefinableGradient.HolderOriginalComponents
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Proposition 9.4 (nri:holderexample), the Hölder estimate for the matrix -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples
open Shear

local notation "rot" => Matrix.toEuclideanLin Shear.J

/-- Proposition 9.4(v) (nri:holderexample). Split
the difference at (x,z), using the zero shear on the axis. Insert
the two Hölder bounds into the difference estimate of Lemma 9.3. -/
theorem power_modulus {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα : α = 1 - 1 / (k : ℝ))
    {v : Point 3 → Point 2} (hv0 : v 0 = 0) (hv :
    ∀ x y, triple x y ≠ 0 →
      v (triple x y) = (2 * x ^ (2 * k - 1) * (x ^ (2 * k) + ‖y‖ ^ 2)⁻¹) • rot y)
    (R : ℝ) (hR : 1 ≤ R) :
    ∃ L > (0 : ℝ), ∀ w z, max ‖w‖ ‖z‖ ≤ R →
      ‖(B ∘ v) w - (B ∘ v) z‖ ≤ L * ‖w - z‖ ^ α := by
  have hk' : 2 ≤ (k : ℝ) := by exact_mod_cast hk
  have hR' : 0 < R := by linarith
  have hα' : α ∈ Ioo (0 : ℝ) 1 := by
    have hp : 0 < (k : ℝ) := by linarith
    rw [hα]
    exact ⟨sub_pos.mpr ((div_lt_one hp).mpr (by linarith)),sub_lt_self _ (by positivity)⟩
  let C := (2 * (k : ℝ) - 1) * R ^ (k - 2) * (2 * R) ^ (1 - α)
  have hC : 0 < C := by
    have h : 0 < 2 * (k : ℝ) - 1 := by linarith
    unfold C
    positivity
  refine ⟨(1 + 2 * R ^ (k - 1)) * (2 + C),by positivity,?_⟩
  intro w z hwz
  obtain ⟨x,y,rfl⟩ := triple_cases w
  obtain ⟨s,u,rfl⟩ := triple_cases z
  obtain ⟨hx,hs⟩ := max_le_iff.mp hwz
  have hx' := (triple_bounds _ _).1.trans hx
  have hs' := (triple_bounds _ _).1.trans hs
  let D := ‖triple x y - triple s u‖ ^ α
  have he : triple x y - triple s u = triple (x-s) (y-u) := by
    ext i
    fin_cases i <;> rfl
  have h₁ : |x-s| ^ α ≤ D := by
    unfold D
    rw [he]
    exact Real.rpow_le_rpow (abs_nonneg _) (triple_bounds _ _).1 hα'.1.le
  have h₂ : ‖y-u‖ ^ α ≤ D := by
    unfold D
    rw [he]
    exact Real.rpow_le_rpow (norm_nonneg _) (triple_bounds _ _).2 hα'.1.le
  obtain ⟨hl,hc⟩ := power_longitudinal hk hv0 hv hα' hR hx' hs' u
  have ht : ‖v (triple x y) - v (triple x u)‖ ≤ 2 * D := by
    by_cases h : x = 0
    · rw [h,(power_bound hk hv0 hv).1,(power_bound hk hv0 hv).1,sub_zero,norm_zero]
      unfold D
      positivity
    obtain ⟨h₃,h₄⟩ := power_transverse hk hv0 hv hα' hα h y u
    exact h₃.trans (h₄.trans (mul_le_mul_of_nonneg_left h₂ zero_le_two))
  have hvv : ‖v (triple x y) - v (triple s u)‖ ≤ (2+C) * D := by
    rw [add_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (v (triple x u)) _).trans
      (add_le_add ht (hl.trans (hc.trans (mul_le_mul_of_nonneg_left h₁ hC.le))))
  have h₅ := ((power_bound hk hv0 hv).2 x y).trans (pow_le_pow_left₀ (abs_nonneg _) hx' _)
  have h₆ := ((power_bound hk hv0 hv).2 s u).trans (pow_le_pow_left₀ (abs_nonneg _) hs' _)
  rw [mul_assoc]
  exact (((shear_original _ _ _ _ shear_equations (v (triple x y))).2.2.1
    (v (triple s u))).2).trans (mul_le_mul (by linarith) hvv (norm_nonneg _) (by positivity))

#print axioms power_modulus

end DefinableGradient.Examples
