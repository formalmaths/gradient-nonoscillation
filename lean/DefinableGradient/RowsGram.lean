module

public import DefinableGradient.RowsBounded
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! # The row span and Gram volume -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Rows
open OMinimal Formula Minimum

open Matrix WithLp Module
variable {m n q r : ℕ}

/-- Lemma 3.10 (lem:rows), L_y in the dual orthonormal basis. -/
def vectors (f : Point m × Point n → Point q) (θ : Point m × Point n → ℝ)
    (Z : Set (Point n)) (y : Point m) :=
  (InnerProductSpace.toDual ℝ (Point m)).symm '' family f θ Z y

/-- Lemma 3.10 (lem:rows), each coordinate is evaluation at a unit basis vector. -/
theorem coordinates (g : Point m →L[ℝ] ℝ) (j : Fin m) :
    (InnerProductSpace.toDual ℝ (Point m)).symm g j =
      g (EuclideanSpace.basisFun (Fin m) ℝ j) := by
  rw [← EuclideanSpace.inner_basisFun_real,← InnerProductSpace.toDual_apply_apply,
    LinearIsometryEquiv.apply_symm_apply]

/-- Lemma 3.10 (lem:rows), ordered r-tuples drawn from the given row set. -/
def tuples (L : Set (Point m)) (r : ℕ) :=
  {A : Matrix (Fin r) (Fin m) ℝ | ∀ i, (toLp 2 (A i) : Point m) ∈ L}

/-- Lemma 3.10 (lem:rows, eq:row-volume), Gram volume including r = 0. -/
def volume (A : Matrix (Fin r) (Fin m) ℝ) := Real.sqrt (A * Aᵀ).det

/-- Lemma 3.10 (lem:rows), the row Gram matrix in standard coordinates. -/
theorem gram_rows (A : Matrix (Fin r) (Fin m) ℝ) :
    gram ℝ (fun i ↦ (toLp 2 (A i) : Point m)) = A * Aᵀ := by
  rw [gram_eq_conjTranspose_mul (EuclideanSpace.basisFun (Fin m) ℝ),
    conjTranspose_eq_transpose_of_trivial]
  rfl

/-- Lemma 3.10 (lem:rows), the Gram determinant is nonnegative. -/
theorem gram_nonneg (A : Matrix (Fin r) (Fin m) ℝ) : 0 ≤ (A * Aᵀ).det := by
  rw [← gram_rows]
  exact (posSemidef_gram ℝ _).det_nonneg

/-- Lemma 3.10 (lem:rows), the Gram determinant criterion. -/
theorem positive_iff (A : Matrix (Fin r) (Fin m) ℝ) :
    0 < volume A ↔ LinearIndependent ℝ (fun i ↦ (toLp 2 (A i) : Point m)) := by
  rw [volume,Real.sqrt_pos,lt_iff_le_and_ne,ne_comm,and_iff_right (gram_nonneg A),
    ← gram_rows,det_gram_ne_zero_iff_linearIndependent]

/-- Lemma 3.10 (lem:rows), rank at least r is existence of a tuple with
positive Gram determinant, with the empty determinant equal to one. -/
theorem rank_iff (L : Set (Point m)) (r : ℕ) :
    r ≤ Module.finrank ℝ (Submodule.span ℝ L) ↔ ∃ A ∈ tuples L r, 0 < volume A := by
  constructor
  · intro h
    obtain ⟨v,hv,_,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ L
    let e := Fin.castLEEmb h
    let A := Matrix.of (fun i j ↦ v (e i) j)
    exact ⟨A,fun i ↦ hv (e i),(positive_iff A).mpr (hi.comp e e.injective)⟩
  · rintro ⟨A,ha,h⟩
    have he := finrank_span_eq_card ((positive_iff A).mp h)
    rw [Fintype.card_fin] at he
    have hr : Set.range (fun i ↦ (toLp 2 (A i) : Point m)) ⊆ L := range_subset_iff.mpr ha
    exact he.symm.trans_le (Submodule.finrank_mono (Submodule.span_mono hr))

/-- Lemma 3.10 (lem:rows), a positive tuple of full row rank spans L. -/
theorem row_span {L : Set (Point m)} {A : Matrix (Fin r) (Fin m) ℝ}
    (hr : Module.finrank ℝ (Submodule.span ℝ L) = r) (ha : A ∈ tuples L r)
    (hp : 0 < volume A) {ρ : Point m} (hρ : ρ ∈ L) :
    ∃ c : Fin r → ℝ, (∑ i, c i • (toLp 2 (A i) : Point m)) = ρ := by
  have hs : Set.range (fun i ↦ (toLp 2 (A i) : Point m)) ⊆ L := range_subset_iff.mpr ha
  have he := Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (R := ℝ) hs)
    (by rw [finrank_span_eq_card ((positive_iff A).mp hp),Fintype.card_fin,hr])
  rw [← Submodule.mem_span_range_iff_exists_fun,he]
  exact Submodule.subset_span hρ

#print axioms vectors
#print axioms coordinates
#print axioms tuples
#print axioms volume
#print axioms gram_rows
#print axioms gram_nonneg
#print axioms positive_iff
#print axioms rank_iff
#print axioms row_span

end DefinableGradient.NormalChart.Rows
