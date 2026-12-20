module

public import DefinableGradient.Weight
import Mathlib.Tactic.Linarith

/-! # Tarski–Seidenberg for lifts with linear constraints, pseudo-remainders and signs

Used in Lemma 2.11(i) (lem:weight) and Proposition 9.4(i) (nri:holderexample).
-/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp Matrix MvPolynomial
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Projection

variable {ι κ : Type}

/-- Lemma 2.11(i) (lem:weight) and Proposition 9.4(i)
(nri:holderexample). Pseudo-reduce any polynomial by the
linear equations D(X)Yⱼ = Nⱼ(X). In the quotient the result is the
original polynomial times a power of D, without rational coefficients. -/
theorem pseudo_remainder (D : MvPolynomial ι ℝ) (N : κ → MvPolynomial ι ℝ)
    (p : MvPolynomial (ι ⊕ κ) ℝ) :
    ∃ (n : ℕ) (q : MvPolynomial ι ℝ), ∀ (x : ι → ℝ) (y : κ → ℝ),
      (∀ j, eval x D * y j = eval x (N j)) →
      eval x q = eval x D ^ n * eval (Sum.elim x y) p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0,C a,by simp⟩
  | add p q hp hq =>
    obtain ⟨m,P,hP⟩ := hp
    obtain ⟨n,Q,hQ⟩ := hq
    refine ⟨m+n,D^n * P + D^m * Q,?_⟩
    intro x y h
    rw [map_add,map_mul,map_mul,map_pow,map_pow,hP x y h,hQ x y h,map_add,pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨m,P,hP⟩ := hp
    cases i with
    | inl i =>
      refine ⟨m,P * X i,?_⟩
      intro x y h
      rw [map_mul,eval_X,hP x y h,map_mul,eval_X,Sum.elim_inl,mul_assoc]
    | inr j =>
      refine ⟨m+1,P * N j,?_⟩
      intro x y h
      rw [map_mul,hP x y h,← h j,map_mul,eval_X,Sum.elim_inr,pow_succ]
      ring

#print axioms pseudo_remainder

/-- Lemma 2.11(i) (lem:weight) and Proposition 9.4(i)
(nri:holderexample). Project an arbitrary polynomial sign
system with a common positive denominator on the accepted locus.
The new first sign tests positivity of D. All remaining signs are
preserved by pseudo-division. -/
theorem project_denominator {r : ℕ+}
    (P : Fin r → MvPolynomial (ι ⊕ κ) ℝ) (S : Set (Fin r → SignType))
    (D : MvPolynomial ι ℝ) (N : κ → MvPolynomial ι ℝ)
    (h : ∀ (x : ι → ℝ) (y : κ → ℝ),
      (fun i ↦ SignType.sign (eval (Sum.elim x y) (P i))) ∈ S →
        0 < eval x D ∧ ∀ j, eval x D * y j = eval x (N j)) :
    ∃ (n : ℕ+) (A : Set (Fin n → SignType)) (Q : Fin n → MvPolynomial ι ℝ),
      ∀ x : ι → ℝ,
      (∃ y : κ → ℝ, (fun i ↦ SignType.sign (eval (Sum.elim x y) (P i))) ∈ S) ↔
        (fun i ↦ SignType.sign (eval x (Q i))) ∈ A := by
  choose n Q hQ using fun i ↦ pseudo_remainder D N (P i)
  let A := {σ : Fin (r.val + 1) → SignType | σ 0 = 1 ∧ (fun i : Fin r ↦ σ i.succ) ∈ S}
  refine ⟨⟨r.val+1,Nat.succ_pos _⟩,A,Fin.cons D Q,?_⟩
  intro x
  have he (y) (hD : 0 < eval x D) (hy : ∀ j, eval x D * y j = eval x (N j)) (i) :
      SignType.sign (eval x (Q i)) = SignType.sign (eval (Sum.elim x y) (P i)) := by
    rw [hQ i x y hy,sign_mul,sign_eq_one_iff.mpr (pow_pos hD _),one_mul]
  change _ ↔ (fun i : Fin (r.val+1) ↦ SignType.sign (eval x (Fin.cons
    (α := fun _ ↦ MvPolynomial ι ℝ) D Q i))) ∈ A
  simp only [A,mem_ofPred_eq,Fin.cons_zero,Fin.cons_succ,sign_eq_one_iff]
  constructor
  · rintro ⟨y,hs⟩
    obtain ⟨hD,hy⟩ := h x y hs
    refine ⟨hD,?_⟩
    simpa only [he y hD hy] using! hs
  · rintro ⟨hD,hs⟩
    let y := fun j ↦ eval x (N j) / eval x D
    have hy (j) : eval x D * y j = eval x (N j) := mul_div_cancel₀ _ hD.ne'
    refine ⟨y,?_⟩
    simpa only [he y hD hy] using! hs

#print axioms project_denominator

end DefinableGradient.Projection
