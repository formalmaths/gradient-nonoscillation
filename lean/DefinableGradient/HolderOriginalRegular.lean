module

public import DefinableGradient.HolderOriginalGraph
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Proposition 9.4 (nri:holderexample), semialgebraicity by projection -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples
open Shear

local notation "rot" => Matrix.toEuclideanLin Shear.J

open MvPolynomial

variable {k : ℕ} {v : Point 3 → Point 2}

/-- Proposition 9.4(i) (nri:holderexample).
Project the intermediate vector out of the sign system. For the
projection theorem used here, recover the two shear coordinates
as the negatives of matrix entries (0,1) and (0,2). -/
theorem power_semialgebraic (hk : 2 ≤ k) (hv0 : v 0 = 0) (hv :
    ∀ x y, triple x y ≠ 0 →
      v (triple x y) = (2 * x ^ (2 * k - 1) * (x ^ (2 * k) + ‖y‖ ^ 2)⁻¹) • rot y) :
    Weight.Semialgebraic (m := 3) (n := 9) (E := univ)
      (fun w ↦ matrixCoords ((B ∘ v) w.val)) := by
  obtain ⟨P,S,hP⟩ := power_graph_signs hk hv0 hv
  let ij := finProdFinEquiv (m := 3) (n := 3)
  let G : Fin 2 → MvPolynomial (Fin 3 ⊕ Fin 9) ℝ :=
    fun j ↦ -X (.inr (ij (0,j.succ)))
  have hrec (w : Fin 3 ⊕ Fin 9 → ℝ) (u : Fin 2 → ℝ)
      (hs : (fun i ↦ SignType.sign (eval (Sum.elim w u) (P i))) ∈ S) :
      ∀ j, u j = eval w (G j) := by
    let x : Point 3 := toLp 2 (fun i ↦ w (.inl i))
    let z : Point 9 := toLp 2 (fun i ↦ w (.inr i))
    let y : Point 2 := toLp 2 u
    have h : Sum.elim x.ofLp z.ofLp = w := by
      funext i
      cases i <;> rfl
    have hz := ((hP x z y).mp (by rw [h]; exact hs)).2
    intro j
    have hcoord : u j = -matrixCoords (B y) (ij (0,j.succ)) := by
      simp only [matrixCoords,ij,WithLp.ofLp_toLp,Equiv.symm_apply_apply]
      fin_cases j <;> simp [B,y]
    rw [hcoord,hz]
    simp [z,G]
  obtain ⟨r,A,Q,hQ⟩ := polynomial_projection (r := 14) P S G hrec
  refine ⟨r,A,Q,?_⟩
  intro w z
  refine Iff.trans ?_ (hQ (Sum.elim w.ofLp z.ofLp))
  constructor
  · rintro ⟨_,he⟩
    exact ⟨(v w).ofLp,(hP w z (v w)).mpr ⟨rfl,he⟩⟩
  · rintro ⟨u,hu⟩
    obtain ⟨hy,he⟩ := (hP w z (toLp 2 u)).mp hu
    exact ⟨mem_univ _,(congrArg (fun y ↦ matrixCoords (B y)) hy.symm).trans he⟩

#print axioms power_semialgebraic

end DefinableGradient.Examples
