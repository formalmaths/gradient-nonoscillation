module

public import DefinableGradient.RowsGram
public import DefinableGradient.FrameMatrixDef

/-! # Polynomial tests for the Gram selection -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Rows
open OMinimal Formula Minimum

open Matrix FrameCalc WithLp
variable {k r m : ℕ}

/-- Lemma 3.10 (lem:rows), products of entries in the determinant formula. -/
theorem product_term {ι : Type} [Fintype ι] {p : ι → Point k → ℝ}
    (h : ∀ i, Term (p i)) : Term (fun x ↦ ∏ i, p i x) := by
  choose q hq using h
  exact ⟨∏ i, q i,fun x ↦ by rw [map_prod]; exact Finset.prod_congr rfl (fun i _ ↦ hq i x)⟩

/-- Lemma 3.10 (lem:rows, eq:row-volume), the squared volume is a
polynomial in the entries of the variable tuple. -/
theorem gram_term {A : Point k → Matrix (Fin r) (Fin m) ℝ} (ha : Terms A) :
    Term (fun x ↦ (A x * (A x)ᵀ).det) := by
  simp only [Matrix.det_apply']
  apply Term.sum
  intro σ
  apply Term.mul (Formula.const _)
  apply product_term
  exact fun i ↦ (ha.mul ha.tr) (σ i) i

/-- Lemma 3.10 (lem:rows), positive Gram volume as a polynomial test. -/
theorem positive_test {A : Point k → Matrix (Fin r) (Fin m) ℝ} (ha : Terms A) (S : OMinimal) :
    Test S (fun x ↦ 0 < volume (A x)) :=
  iff_test ((Formula.const 0).lt (gram_term ha) S) (fun _ ↦ Real.sqrt_pos.symm)

/-- Lemma 3.10 (lem:rows, eq:row-volume), comparing a candidate with
every tuple by squaring the nonnegative quantities. -/
theorem comparison_test {A B : Point k → Matrix (Fin r) (Fin m) ℝ}
    (ha : Terms A) (hb : Terms B) (S : OMinimal) :
    Test S (fun x ↦ volume (B x) ≤ 2 * volume (A x)) := by
  apply iff_test ((gram_term hb).le (((Formula.const 2).sq).mul (gram_term ha)) S)
  intro x
  unfold volume
  rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity),mul_pow,Real.sq_sqrt (gram_nonneg _),
    Real.sq_sqrt (gram_nonneg _)]

#print axioms product_term
#print axioms gram_term
#print axioms positive_test
#print axioms comparison_test

end DefinableGradient.NormalChart.Rows
