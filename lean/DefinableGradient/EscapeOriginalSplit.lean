module

public import DefinableGradient.HolderOriginalCircle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # The operator norm and the two partial derivatives -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples.Escape
open Shear
local notation "act" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)

/-- Proposition 9.6 (prop:metric), eq:escape-combined and eq:escape-axis.
Restrict Dv to both coordinate directions, then use the triangle
inequality and the two norm-one coordinate projections. -/
theorem split_norm {v : Point 3 → Point 2} {x : ℝ} {y : Point 2}
    (hv : DifferentiableAt ℝ v (triple x y)) {a : Point 2} {B : Point 2 →L[ℝ] Point 2}
    (hx : HasDerivAt (fun t ↦ v (triple t y)) a x)
    (hy : HasFDerivAt (fun u ↦ v (triple x u)) B y) :
    ‖B‖ ≤ ‖fderiv ℝ v (triple x y)‖ ∧
    ‖fderiv ℝ v (triple x y)‖ ≤ ‖a‖ + ‖B‖ := by
  let L := fderiv ℝ v (triple x y)
  have h₁ : L (triple 1 0) = a :=
    (hv.hasFDerivAt.comp_hasDerivAt x
      (triple_deriv (hasDerivAt_id' x) (hasDerivAt_const x y))).unique hx
  have h₂ (b : Point 2) : L (triple 0 b) = B b := by
    have hb : HasDerivAt (fun t : ℝ ↦ y + t • b) b 0 := by
      simpa using! (((hasDerivAt_id' (0:ℝ)).smul_const b).const_add y)
    have hc := triple_deriv (hasDerivAt_const 0 x) hb
    have hd : DifferentiableAt ℝ v (triple x (y + (0:ℝ) • b)) := by simpa using hv
    have he : HasFDerivAt (fun u ↦ v (triple x u)) B (y + (0:ℝ) • b) := by simpa using hy
    have h₀ := he.comp_hasDerivAt 0 hb
    have ht := (hd.hasFDerivAt.comp_hasDerivAt 0 hc).unique h₀
    simpa [L] using ht
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro b
    have hn : ‖triple 0 b‖ = ‖b‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),triple_norm_sq]
      simp
    rw [← h₂]
    exact (L.le_opNorm _).trans_eq (by rw [hn])
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  obtain ⟨t,b,rfl⟩ := triple_cases u
  have heq : L (triple t b) = t • a + B b := by
    rw [← h₁,← h₂,← map_smul,← map_add]
    congr 1
    ext i
    fin_cases i <;> simp [triple]
  change ‖L (triple t b)‖ ≤ _
  rw [heq,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_left (triple_bounds _ _).1 (norm_nonneg _)
  exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (triple_bounds _ _).2 (norm_nonneg _))

#print axioms split_norm

end DefinableGradient.Examples.Escape
