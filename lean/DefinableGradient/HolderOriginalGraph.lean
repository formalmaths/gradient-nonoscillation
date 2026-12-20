module

public import DefinableGradient.HolderOriginalProjection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Proposition 9.4 (nri:holderexample), the polynomial sign system before projection -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples
open Shear

local notation "rot" => Matrix.toEuclideanLin Shear.J

open MvPolynomial
local notation "Poly" => MvPolynomial ((Fin 3 ⊕ Fin 9) ⊕ Fin 2) ℝ

variable {k : ℕ} {v : Point 3 → Point 2}

/-- Proposition 9.4(i) (nri:holderexample).
Combine the graph of the intermediate shear vector and the graph of B.
There are five tests on the denominator, the exceptional value and the
two cleared equations, followed by the nine matrix equations. -/
theorem power_graph_signs (hk : 2 ≤ k) (hv0 : v 0 = 0) (hv :
    ∀ x y, triple x y ≠ 0 →
      v (triple x y) = (2 * x ^ (2 * k - 1) * (x ^ (2 * k) + ‖y‖ ^ 2)⁻¹) • rot y) :
    ∃ (P : Fin (5 + 9) → Poly) (S : Set (Fin (5 + 9) → SignType)),
      ∀ (w : Point 3) (z : Point 9) (u : Point 2),
        (fun i ↦ SignType.sign
          (eval (Sum.elim (Sum.elim w.ofLp z.ofLp) u.ofLp) (P i))) ∈ S ↔
            u = v w ∧ matrixCoords (B u) = z := by
  let W : Fin 3 → Poly := fun i ↦ X (.inl (.inl i))
  let Z : Fin 9 → Poly := fun i ↦ X (.inl (.inr i))
  let U : Fin 2 → Poly := fun i ↦ X (.inr i)
  let D := W 0 ^ (2*k) + (W 1 ^ 2 + W 2 ^ 2)
  let N := 2 * W 0 ^ (2*k-1)
  let A : Matrix (Fin 3) (Fin 3) Poly :=
    !![1 + (U 0 ^ 2 + U 1 ^ 2), -U 0, -U 1; -U 0, 1, 0; -U 1, 0, 1]
  let p := (finProdFinEquiv (m := 3) (n := 3)).symm
  let P := Fin.append ![D,U 0,U 1,D * U 0 + N * W 2,D * U 1 - N * W 1]
    (fun i ↦ A (p i).1 (p i).2 - Z i)
  let S : Set (Fin (5 + 9) → SignType) :=
    {σ | ((σ (Fin.castAdd 9 (0 : Fin 5)) = 0 ∧
      σ (Fin.castAdd 9 (1 : Fin 5)) = 0 ∧ σ (Fin.castAdd 9 (2 : Fin 5)) = 0) ∨
      (σ (Fin.castAdd 9 (0 : Fin 5)) = 1 ∧
      σ (Fin.castAdd 9 (3 : Fin 5)) = 0 ∧ σ (Fin.castAdd 9 (4 : Fin 5)) = 0)) ∧
      ∀ i : Fin 9, σ (Fin.natAdd 5 i) = 0}
  refine ⟨P,S,?_⟩
  intro w z u
  let f := Sum.elim (Sum.elim w.ofLp z.ofLp) u.ofLp
  have hA (i j : Fin 3) : eval f (A i j) = B u i j := by
    fin_cases i <;> fin_cases j <;> simp [A,B,sq2,U,f]
  simp only [S,mem_ofPred_eq,P,Fin.append_left,Fin.append_right,sign_eq_zero_iff,
    sign_eq_one_iff]
  apply and_congr
  · simpa [D,N,W,U] using power_vector_graph hk hv0 hv w u
  · change (∀ i, eval f (A (p i).1 (p i).2 - Z i) = 0) ↔ _
    simp only [map_sub,hA,sub_eq_zero]
    have hZ (i) : eval f (Z i) = z i := by simp [f,Z]
    simp only [hZ]
    exact ⟨fun h ↦ PiLp.ext h,fun he i ↦ congrArg (fun q : Point 9 ↦ q i) he⟩

#print axioms power_graph_signs

end DefinableGradient.Examples
