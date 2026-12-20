module

public import DefinableGradient.HolderOriginalScale
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Proposition 9.4 (nri:holderexample), the circle and product rules -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples
open Shear

local notation "rot" => Matrix.toEuclideanLin Shear.J

/-- Proposition 9.4(vii) (nri:holderexample), eq:power-curve.
Assemble coordinate derivatives into a Euclidean vector derivative. -/
theorem shear_vector_deriv {n : ℕ} {f : ℝ → Point n} {p : Point n} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun r ↦ f r i) (p i) t) : HasDerivAt f p t := by
  have hp : HasDerivAt (fun r ↦ (f r).ofLp) p.ofLp t := hasDerivAt_pi.mpr h
  let A := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
  exact A.hasFDerivAt.comp_hasDerivAt t hp

#print axioms shear_vector_deriv

/-- Proposition 9.4(vii) (nri:holderexample), eq:power-curve.
Differentiate the scalar and planar components of a triple. -/
theorem triple_deriv {a : ℝ → ℝ} {c : ℝ → Point 2} {x t : ℝ} {y : Point 2}
    (ha : HasDerivAt a x t) (hc : HasDerivAt c y t) :
    HasDerivAt (fun r ↦ triple (a r) (c r)) (triple x y) t := by
  apply shear_vector_deriv
  have hh (i : Fin 2) : HasDerivAt (fun r ↦ c r i) (y i) t :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t hc
  intro i
  fin_cases i
  · exact ha
  · exact hh 0
  · exact hh 1

#print axioms triple_deriv

/-- Proposition 9.4(vii) (nri:holderexample).
The skew rotation is orthogonal to its argument. -/
theorem rotation_orth (u : Point 2) : ⟪u,rot u⟫ = 0 := by
  change ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) Shear.J u⟫ = 0
  simp [J,PiLp.inner_apply,mulVec,dotProduct,Fin.sum_univ_two]
  ring

#print axioms rotation_orth

/-- Proposition 9.4(vii) (nri:holderexample).
The circle parametrization has unit norm and derivative JE. -/
theorem shear_circle (s : ℝ) : ‖E s‖ = 1 ∧ HasDerivAt E (rot (E s)) s := by
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [sq2,one_pow]
    exact Real.cos_sq_add_sin_sq _
  · apply shear_vector_deriv
    change ∀ i, HasDerivAt (fun r ↦ E r i)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) J (E s) i) s
    intro i
    fin_cases i
    · simpa [J,E] using Real.hasDerivAt_cos s
    · simpa [J,E] using Real.hasDerivAt_sin s

#print axioms shear_circle

/-- Proposition 9.4(vii),(ix) (nri:holderexample), eq:power-curve and
eq:power-sphere. The same product rule applies with rates k and k−1. -/
theorem power_spiral (l t : ℝ) :
    let c := fun r ↦ Real.exp (-l * r) • E (-r)
    ‖c t‖ = Real.exp (-l * t) ∧ HasDerivAt c ((-l) • c t - rot (c t)) t := by
  intro c
  have hd : HasDerivAt (fun r ↦ E (-r)) (-(rot (E (-t)))) t := by
    simpa only [neg_one_smul] using!
      (shear_circle (-t)).2.scomp t (hasDerivAt_id' t).neg
  have he : HasDerivAt (fun r ↦ Real.exp (-l * r)) (Real.exp (-l * t) * -l) t := by
    simpa using! ((hasDerivAt_id' t).const_mul (-l)).exp
  constructor
  · rw [show c t = _ from rfl,norm_smul,(shear_circle (-t)).1,mul_one,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  · have h := he.smul hd
    have hcalc : (-l) • c t - rot (c t) =
        Real.exp (-l * t) • -(rot (E (-t))) + (Real.exp (-l * t) * -l) • E (-t) := by
      unfold c
      rw [map_smul]
      module
    rw [hcalc]
    exact h

#print axioms power_spiral

/-- Proposition 9.4(vii) (nri:holderexample), eq:power-gradient. Apply
the explicit inverse matrix of Lemma 9.3 when c is orthogonal to u. -/
theorem shear_inverse_orthogonal (a : ℝ) (c u : Point 2) (ho : ⟪c, u⟫ = 0) :
    Matrix.toEuclideanLin (B u)⁻¹ (triple a c) = triple a (c + a • u) := by
  rw [(shear_original _ _ _ _ shear_equations u).1.2.2]
  simp [PiLp.inner_apply,Fin.sum_univ_two] at ho
  change Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3)
    (inverseMatrix u) (triple a c) = _
  ext i
  fin_cases i <;> simp [triple,inverseMatrix]
  · linarith
  · linarith [congrArg (fun r ↦ u 0 * r) ho]
  · linarith [congrArg (fun r ↦ u 1 * r) ho]

#print axioms shear_inverse_orthogonal

end DefinableGradient.Examples
