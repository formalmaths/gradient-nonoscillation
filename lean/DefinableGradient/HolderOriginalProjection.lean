module

public import DefinableGradient.HolderOriginalRational
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Proposition 9.4 (nri:holderexample), a projection instance of Tarski–Seidenberg -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples
open Shear

local notation "rot" => Matrix.toEuclideanLin Shear.J

open MvPolynomial

/-- Proposition 9.4(i) (nri:holderexample).
Tarski–Seidenberg for polynomially recoverable variables. For any finite
polynomial sign family, suppose the coordinates to be projected out
are given on its locus by polynomials in the remaining coordinates.
Substitution gives polynomial sign tests on the base. This proves only
the projection case used below, not unrestricted quantifier elimination. -/
theorem polynomial_projection {ι κ : Type} {r : ℕ+}
    (P : Fin r → MvPolynomial (ι ⊕ κ) ℝ) (S : Set (Fin r → SignType))
    (G : κ → MvPolynomial ι ℝ)
    (h : ∀ (w : ι → ℝ) (u : κ → ℝ),
      (fun i ↦ SignType.sign (eval (Sum.elim w u) (P i))) ∈ S →
      ∀ j, u j = eval w (G j)) :
    ∃ (n : ℕ+) (A : Set (Fin n → SignType)) (Q : Fin n → MvPolynomial ι ℝ),
      ∀ w : ι → ℝ,
      (∃ u : κ → ℝ, (fun i ↦ SignType.sign (eval (Sum.elim w u) (P i))) ∈ S) ↔
        (fun i ↦ SignType.sign (eval w (Q i))) ∈ A := by
  let g := Sum.elim (X : ι → MvPolynomial ι ℝ) G
  refine ⟨r,S,fun i ↦ eval₂ C g (P i),?_⟩
  intro w
  let u := fun j ↦ eval w (G j)
  have he (i) : eval w (eval₂ C g (P i)) = eval (Sum.elim w u) (P i) := by
    rw [eval_eval₂,show (eval w).comp C = RingHom.id ℝ by ext; simp,eval₂_id]
    congr 2
    funext j
    cases j <;> simp [g,u]
  simp only [he]
  constructor
  · rintro ⟨v,hv⟩
    have hvu : v = u := funext (h w v hv)
    rwa [← hvu]
  · exact fun hu ↦ ⟨u,hu⟩

#print axioms polynomial_projection

end DefinableGradient.Examples
