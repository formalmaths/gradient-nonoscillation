module

public import DefinableGradient.GraphChart
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # The derivative of squaring at a real positive definite matrix -/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator

namespace DefinableGradient.NormalChart
variable {a : ℕ}

/-- Lemma 2.46 (nri:s2:frame), the linear map Z ↦ AZ + ZA. -/
def sylvester (A : Mat a) : Mat a →ₗ[ℝ] Mat a :=
  LinearMap.mulLeft ℝ A + LinearMap.mulRight ℝ A

/-- Lemma 2.46 (nri:s2:frame), unitary diagonalization turns the equation
into entrywise multiplication by the positive sums of two eigenvalues. -/
theorem sylvester_injective (A : Mat a) (hA : A.PosDef) :
    Function.Injective (fun Z : Mat a ↦ A * Z + Z * A) := by
  let e := Unitary.conjStarAlgAut ℝ _ (star hA.1.eigenvectorUnitary)
  have hd : e A = diagonal hA.1.eigenvalues := hA.1.conjStarAlgAut_star_eigenvectorUnitary
  intro X Y h
  apply e.injective
  have he := congrArg e h
  simp only [map_add, map_mul, hd] at he
  ext i j
  have hxy := congrArg (fun B : Mat a ↦ B i j) he
  simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at hxy
  apply mul_left_cancel₀ (add_pos (hA.eigenvalues_pos i) (hA.eigenvalues_pos j)).ne'
  have aux (p q x y : ℝ) (h : p * x + x * q = p * y + y * q) :
      (p + q) * x = (p + q) * y := by
    rw [add_mul, add_mul, mul_comm q x, mul_comm q y, h]
  exact aux _ _ _ _ hxy

/-- Lemma 2.46 (nri:s2:frame), finite dimensionality gives surjectivity. -/
theorem sylvester_surjective (A : Mat a) (hA : A.PosDef) :
    Function.Surjective (fun Z : Mat a ↦ A * Z + Z * A) :=
  LinearMap.surjective_of_injective (f := sylvester A) (sylvester_injective A hA)

/-- Lemma 2.46 (nri:s2:frame), continuous linear isomorphism on the full matrix space. -/
def sylvesterEquiv (A : Mat a) (hA : A.PosDef) : Mat a ≃L[ℝ] Mat a :=
  (LinearEquiv.ofBijective (sylvester A)
    ⟨sylvester_injective A hA, sylvester_surjective A hA⟩).toContinuousLinearEquiv

/-- Lemma 2.46 (nri:s2:frame), expression of the derivative used for the inverse theorem. -/
theorem sylvester_apply (A : Mat a) (hA : A.PosDef) (Z : Mat a) :
    sylvesterEquiv A hA Z = A * Z + Z * A := rfl

/-- Lemma 2.46 (nri:s2:frame), product rule for the matrix square. -/
theorem square_hasFDerivAt (A : Mat a) (hA : A.PosDef) :
    HasFDerivAt (fun B : Mat a ↦ B * B) (sylvesterEquiv A hA).toContinuousLinearMap A := by
  have hid := hasFDerivAt_id (𝕜 := ℝ) A
  exact hid.mul' hid

/-- Lemma 2.46 (nri:s2:frame), the real symmetric subspace is preserved. -/
theorem sylvester_symmetric (A : Mat a) (hA : A.PosDef) :
    ∀ Z ∈ selfAdjoint.submodule ℝ (Mat a), sylvester A Z ∈ selfAdjoint.submodule ℝ (Mat a) := by
  intro Z hZ
  change star Z = Z at hZ
  have h : star A = A := hA.1
  change star (A * Z + Z * A) = A * Z + Z * A
  rw [star_add, star_mul, star_mul, hZ, h, add_comm]

/-- Lemma 2.46 (nri:s2:frame), the paper's isomorphism on the real symmetric subspace. -/
def symmetricSylvesterEquiv (A : Mat a) (hA : A.PosDef) :
    selfAdjoint.submodule ℝ (Mat a) ≃L[ℝ] selfAdjoint.submodule ℝ (Mat a) := by
  let L := (sylvester A).restrict (sylvester_symmetric A hA)
  have hi : Function.Injective L := fun _ _ h ↦
    Subtype.ext (sylvester_injective A hA (congrArg Subtype.val h))
  exact (LinearEquiv.ofInjectiveOfFinrankEq L hi rfl).toContinuousLinearEquiv

/-- Lemma 2.46 (nri:s2:frame), entries of the restriction. -/
theorem symmetricSylvester_apply (A : Mat a) (hA : A.PosDef)
    (Z : selfAdjoint.submodule ℝ (Mat a)) :
    (symmetricSylvesterEquiv A hA Z).val = A * Z.val + Z.val * A := rfl

#print axioms sylvester
#print axioms sylvester_injective
#print axioms sylvester_surjective
#print axioms sylvesterEquiv
#print axioms sylvester_apply
#print axioms square_hasFDerivAt
#print axioms sylvester_symmetric
#print axioms symmetricSylvesterEquiv
#print axioms symmetricSylvester_apply

end DefinableGradient.NormalChart
