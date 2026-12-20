module

public import DefinableGradient.HolderOriginalScale
public import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Proposition 9.4 (nri:holderexample), the quadratic potential -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples
open Shear

local notation "rot" => Matrix.toEuclideanLin Shear.J

/-- Proposition 9.4(iii) (nri:holderexample).
Compute the differential in the three coordinates and identify its
Riesz representative with the diagonal linear map applied to w. -/
theorem power_gradient {k : ℝ} {F : Point 3 → ℝ}
    (hF : ∀ x y, F (triple x y) = (x ^ 2 + k * ‖y‖ ^ 2) / 2) :
    let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3) (diagonal ![1,k,k])
    gradient F = A ∧ ∀ x y, gradient F (triple x y) = triple x (k • y) := by
  intro A
  have ha (x) (y) : A (triple x y) = triple x (k • y) := by
    ext i
    fin_cases i <;>
      simp [A,triple,mulVec,dotProduct,diagonal_apply]
  have he : gradient F = A := by
    ext w : 1
    let p := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ)
    have hg : F = fun v ↦ ((2 : ℝ)⁻¹) * ((p 0 v)^2 + k * ((p 1 v)^2 + (p 2 v)^2)) := by
      funext v
      obtain ⟨x,y,rfl⟩ := triple_cases v
      rw [hF,sq2,div_eq_inv_mul]
      rfl
    have h := (((p 0).hasFDerivAt (x := w)).pow 2).add
      (((((p 1).hasFDerivAt (x := w)).pow 2).add
        (((p 2).hasFDerivAt (x := w)).pow 2)).const_mul k)
    apply HasGradientAt.gradient
    rw [hg,hasGradientAt_iff_hasFDerivAt]
    convert h.const_mul (2 : ℝ)⁻¹ using 1
    apply ContinuousLinearMap.ext
    intro u
    obtain ⟨x,y,rfl⟩ := triple_cases w
    rw [InnerProductSpace.toDual_apply_apply,ha]
    simp [p,triple,PiLp.inner_apply,Fin.sum_univ_three,smul_apply]
    ring
  exact ⟨he,fun x y ↦ (congrFun he _).trans (ha x y)⟩

#print axioms power_gradient

/-- Proposition 9.4(iii) (nri:holderexample).
The gradient is linear, so its derivative is the same diagonal map. -/
theorem power_hessian {k : ℝ} {F : Point 3 → ℝ}
    (hF : ∀ x y, F (triple x y) = (x ^ 2 + k * ‖y‖ ^ 2) / 2) (w : Point 3) :
    HasFDerivAt (gradient F)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3) (diagonal ![1,k,k])) w := by
  rw [(power_gradient hF).1]
  exact ContinuousLinearMap.hasFDerivAt _

#print axioms power_hessian

end DefinableGradient.Examples
