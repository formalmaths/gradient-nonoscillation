module

public import DefinableGradient.RowsGram

/-! # Laplace expansion and bounded row coefficients -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Rows
open OMinimal Formula Minimum

open Matrix WithLp
variable {m r : ℕ}

/-- Lemma 3.10 (lem:rows, eq:row-replacement), T is the identity with
its l-th row replaced by the coefficient vector. -/
def replace (l : Fin r) (c : Fin r → ℝ) : Mat r := (1 : Mat r).updateRow l c

/-- Lemma 3.10 (lem:rows), the displayed indicator formula for T. -/
theorem replace_entry (l : Fin r) (c : Fin r → ℝ) (i j : Fin r) :
    replace l c i j = (if i = j then 1 else 0) +
      (if i = l then 1 else 0) * (c j - (if i = j then 1 else 0)) := by
  by_cases h : i = l
  · subst i
    simp [replace]
  simp [replace,h,Matrix.one_apply]

/-- Lemma 3.10 (lem:rows, eq:row-replacement), Laplace expansion along
the replaced row. Its cofactors are those of the identity. -/
theorem replace_det (l : Fin r) (c : Fin r → ℝ) : (replace l c).det = c l := by
  have h (j : Fin r) : (replace l c).adjugate j l = (1 : Mat r).adjugate j l := by
    rw [adjugate_apply,adjugate_apply,replace]
    congr 1
    ext i k
    by_cases he : i = l
    · subst i
      rw [updateRow_self,updateRow_self]
    rw [updateRow_ne he,updateRow_ne he,updateRow_ne he]
  rw [det_eq_sum_mul_adjugate_row _ l]
  simp only [h,adjugate_one]
  simp [replace,Matrix.one_apply]

/-- Lemma 3.10 (lem:rows), determinant multiplicativity for the transformed
Gram matrix, with the nonnegative square root. -/
theorem volume_mul (T : Mat r) (A : Matrix (Fin r) (Fin m) ℝ) :
    volume (T * A) = |T.det| * volume A := by
  have he : T * A * (T * A)ᵀ = T * (A * Aᵀ) * Tᵀ := by
    rw [transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [volume,he,det_mul,det_mul,det_transpose,mul_right_comm,← sq,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,volume]

/-- Lemma 3.10 (lem:rows, eq:row-replacement), membership and all three
comparisons for any row combination belonging to L. -/
theorem replacement {L : Set (Point m)} {A : Matrix (Fin r) (Fin m) ℝ}
    (ha : A ∈ tuples L r) (hmax : ∀ B ∈ tuples L r, volume B ≤ 2 * volume A)
    (c : Fin r → ℝ) (hc : (∑ i, c i • (toLp 2 (A i) : Point m)) ∈ L) (l : Fin r) :
    replace l c * A ∈ tuples L r ∧ |c l| * volume A = |(replace l c).det| * volume A ∧
    |(replace l c).det| * volume A = volume (replace l c * A) ∧
    volume (replace l c * A) ≤ 2 * volume A := by
  have hmem : replace l c * A ∈ tuples L r := by
    rw [replace,updateRow_mul,Matrix.one_mul]
    intro i
    by_cases h : i = l
    · subst i
      rw [updateRow_self]
      have he : (toLp 2 (c ᵥ* A) : Point m) = ∑ i, c i • (toLp 2 (A i) : Point m) := by
        apply ofLp_injective
        rw [vecMul_eq_sum]
        exact (map_sum (WithLp.linearEquiv 2 ℝ (Fin m → ℝ))
          (fun i ↦ c i • (toLp 2 (A i) : Point m)) Finset.univ).symm
      rwa [he]
    rw [updateRow_ne h]
    exact ha i
  exact ⟨hmem,by rw [replace_det],(volume_mul _ _).symm,hmax _ hmem⟩

/-- Lemma 3.10 (lem:rows), all coefficients lie in the closed cube
of radius two, including the vacuous coefficient condition at rank zero. -/
theorem coefficients {L : Set (Point m)} {A : Matrix (Fin r) (Fin m) ℝ}
    (hr : Module.finrank ℝ (Submodule.span ℝ L) = r) (ha : A ∈ tuples L r)
    (hp : 0 < volume A) (hmax : ∀ B ∈ tuples L r, volume B ≤ 2 * volume A)
    {ρ : Point m} (hρ : ρ ∈ L) :
    ∃ c : Fin r → ℝ, (∀ l, |c l| ≤ 2) ∧ (∑ i, c i • (toLp 2 (A i) : Point m)) = ρ := by
  obtain ⟨c,he⟩ := row_span hr ha hp hρ
  refine ⟨c,fun l ↦ ?_,he⟩
  obtain ⟨_,h₁,h₂,h₃⟩ := replacement ha hmax c (he.symm ▸ hρ) l
  exact (mul_le_mul_iff_left₀ hp).mp (h₁.trans_le (h₂.trans_le h₃))

#print axioms replace
#print axioms replace_entry
#print axioms replace_det
#print axioms volume_mul
#print axioms replacement
#print axioms coefficients

end DefinableGradient.NormalChart.Rows
