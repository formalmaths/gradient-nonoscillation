module

public import DefinableGradient.LiftRowsCramer

/-! # The Cholesky factor of a nonsingular Gram matrix -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Cholesky
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace FrameCalc
variable {m p : ℕ} {A B : Mat p} {S : OMinimal} {U : Set (Point m)}
    {Y : Point m → Mat p}

/-- Lemma 4.11 (nri:pk:lift, eq:lift-factor). The columns of Y,
viewed in the Euclidean space with its usual inner product. -/
def columns (A : Mat p) (j : Fin p) : Point p := toLp 2 (A.col j)

/-- Lemma 4.11 (nri:pk:lift, eq:lift-factor). Independence of the
columns ensures that every Gram-Schmidt normalization is defined. -/
theorem independent (ha : A.det ≠ 0) : LinearIndependent ℝ (columns A) :=
  (linearIndependent_cols_of_det_ne_zero ha).map'
    (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm.toLinearMap
    (LinearMap.ker_eq_bot.mpr (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm.injective)

/-- Lemma 4.11 (nri:pk:lift, eq:lift-factor). Cholesky factor of the
Gram matrix. Its columns are those of Y in their successive orthonormal basis. -/
def factor (A : Mat p) : Mat p :=
  fun i j ↦ ⟪gramSchmidtNormed ℝ (columns A) i,columns A j⟫

/-- Lemma 4.11 (nri:pk:lift, eq:lift-factor). Parseval's identity in
this basis recovers every entry of the original Gram matrix. -/
theorem gram (ha : A.det ≠ 0) : (factor A)ᵀ * factor A = Aᵀ * A := by
  have hd : Module.finrank ℝ (Point p) = Fintype.card (Fin p) := by simp [Point]
  let e := gramSchmidtOrthonormalBasis hd (columns A)
  have he (i) : e i = gramSchmidtNormed ℝ (columns A) i :=
    gramSchmidtOrthonormalBasis_apply hd
      (norm_ne_zero_iff.mp ((gramSchmidtNormed_unit_length i (independent ha)).trans_ne
        one_ne_zero))
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  calc
    _ = ∑ l, ⟪columns A i,e l⟫ * ⟪e l,columns A j⟫ := by
      apply Finset.sum_congr rfl
      intro l _
      rw [he,real_inner_comm _ (columns A i)]
      rfl
    _ = ⟪columns A i,columns A j⟫ := e.sum_inner_mul_inner _ _
    _ = _ := by
      simp only [PiLp.inner_apply,Real.inner_apply]
      rfl

/-- Lemma 4.11 (nri:pk:lift, eq:lift-factor). Earlier columns are
orthogonal to the new residual. Each diagonal entry is positive. -/
theorem triangular (ha : A.det ≠ 0) :
    (factor A).IsUpperTriangular ∧ ∀ i, 0 < factor A i i := by
  constructor
  · intro i j hij
    change j < i at hij
    rw [factor,gramSchmidtNormed,real_inner_smul_left,gramSchmidt_inv_triangular ℝ _ hij,mul_zero]
  intro i
  have hn := norm_pos_iff.mpr (gramSchmidt_ne_zero i (independent ha))
  have h : ⟪gramSchmidt ℝ (columns A) i,columns A i⟫ =
      ‖gramSchmidt ℝ (columns A) i‖^2 := by
    conv_lhs => rhs; rw [gramSchmidt_def'' ℝ (columns A) i]
    rw [inner_add_right,real_inner_self_eq_norm_sq,inner_sum]
    apply add_eq_left.mpr
    apply Finset.sum_eq_zero
    intro j hj
    have hji := Finset.mem_Iio.mp hj
    rw [real_inner_smul_right,gramSchmidt_orthogonal ℝ _ hji.ne',mul_zero]
  rw [factor,gramSchmidtNormed,real_inner_smul_left,h]
  positivity

#print axioms columns
#print axioms independent
#print axioms factor
#print axioms gram
#print axioms triangular

end DefinableGradient.Lift.Cholesky
