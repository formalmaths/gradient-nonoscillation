module

public import DefinableGradient.ProjectionOriginalSigns
import Mathlib.Algebra.Order.Star.Real

/-! # Tarski–Seidenberg for lifts with linear constraints, rectangular systems of full column rank

Used in Lemma 2.11(i) (lem:weight) and Proposition 9.4(i) (nri:holderexample).
-/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp Matrix MvPolynomial
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Projection

/-- Lemma 2.11(i) (lem:weight) and Proposition 9.4(i)
(nri:holderexample). Tarski–Seidenberg projection for an
arbitrary finite family of polynomial sign conditions implying a
nondegenerate system of linear equations in the projected variables.
Coefficients and right hand sides can depend polynomially on the retained
variables. The number of equations can exceed the number of unknowns.
Full column rank is required only on the accepted locus. -/
theorem linear_projection {ι κ μ : Type} [Fintype κ] [Finite μ] {r : ℕ+}
    (P : Fin r → MvPolynomial (ι ⊕ κ) ℝ) (S : Set (Fin r → SignType))
    (A : Matrix μ κ (MvPolynomial ι ℝ)) (b : μ → MvPolynomial ι ℝ)
    (linear : ∀ (x : ι → ℝ) (y : κ → ℝ),
      (fun i ↦ SignType.sign (eval (Sum.elim x y) (P i))) ∈ S →
        Function.Injective (A.map (eval x)).mulVec ∧
        (A.map (eval x)) *ᵥ y = (eval x) ∘ b) :
    ∃ (n : ℕ+) (T : Set (Fin n → SignType)) (Q : Fin n → MvPolynomial ι ℝ),
      ∀ x : ι → ℝ,
      (∃ y : κ → ℝ, (fun i ↦ SignType.sign (eval (Sum.elim x y) (P i))) ∈ S) ↔
        (fun i ↦ SignType.sign (eval x (Q i))) ∈ T := by
  classical
  let inst := Fintype.ofFinite μ
  let G := Aᵀ * A
  let N := G.adjugate *ᵥ (Aᵀ *ᵥ b)
  apply project_denominator P S G.det N
  intro x y h
  obtain ⟨hinj,he⟩ := linear x y h
  let M := A.map (eval x)
  have hG : (eval x).mapMatrix G = Mᵀ * M := by
    rw [RingHom.mapMatrix_apply]
    unfold G
    rw [Matrix.map_mul,Matrix.transpose_map]
  rw [RingHom.map_det,hG]
  constructor
  · have hp := Matrix.PosDef.conjTranspose_mul_self M hinj
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hp
    exact hp.det_pos
  · have hR : (eval x) ∘ (Aᵀ *ᵥ b) = (Mᵀ * M) *ᵥ y := by
      funext i
      rw [Function.comp_apply,RingHom.map_mulVec,Matrix.transpose_map,← he,
        Matrix.mulVec_mulVec]
    intro j
    unfold N
    rw [RingHom.map_mulVec,← RingHom.mapMatrix_apply,RingHom.map_adjugate,hG,hR,
      Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
    rfl

#print axioms linear_projection

end DefinableGradient.Projection
