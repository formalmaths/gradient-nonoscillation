module

public import DefinableGradient.LiftCholeskyGram

/-! # Uniqueness and triangular inverses for the Cholesky factor -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Cholesky
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace FrameCalc
variable {m p : ℕ} {A B : Mat p} {S : OMinimal} {U : Set (Point m)}
    {Y : Point m → Mat p}

/-- Lemma 4.11 (nri:pk:lift, eq:lift-factor). The determinant of
an upper triangular factor with positive diagonal is positive. -/
theorem det_positive (ha : A.IsUpperTriangular) (hp : ∀ i, 0 < A i i) : 0 < A.det := by
  rw [det_of_isUpperTriangular ha]
  exact Finset.prod_pos (fun i _ ↦ hp i)

/-- Lemma 4.11 (nri:pk:lift, eq:lift-triangular). Inversion preserves
upper triangularity and reciprocates each diagonal entry. -/
theorem inverse (ha : A.IsUpperTriangular) (hp : ∀ i, 0 < A i i) :
    (A⁻¹).IsUpperTriangular ∧ ∀ i, A⁻¹ i i = (A i i)⁻¹ := by
  have hu := isUnit_iff_ne_zero.mpr (det_positive ha hp).ne'
  let _ := invertibleOfIsUnitDet A hu
  have h : (A⁻¹).IsUpperTriangular := blockTriangular_inv_of_blockTriangular ha
  refine ⟨h,fun i ↦ eq_inv_of_mul_eq_one_left ?_⟩
  have he := congrFun (IsUpperTriangular.diag_mul h ha) i
  rw [nonsing_inv_mul _ hu,diag_apply,one_apply_eq] at he
  exact he.symm

/-- Lemma 4.11 (nri:pk:lift, eq:lift-factor). Uniqueness for the
definable graph. The quotient of two such factors is orthogonal and
upper triangular with positive diagonal, hence is the identity. -/
theorem unique (ha : A.IsUpperTriangular) (hp : ∀ i, 0 < A i i)
    (hb : B.IsUpperTriangular) (hq : ∀ i, 0 < B i i) (he : Aᵀ * A = Bᵀ * B) :
    A = B := by
  let T := A * B⁻¹
  have hu := isUnit_iff_ne_zero.mpr (det_positive hb hq).ne'
  have hv := mul_nonsing_inv B hu
  have ho : Tᵀ * T = 1 := by
    unfold T
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᵀ,he,Matrix.mul_assoc Bᵀ,
      hv,Matrix.mul_one,← transpose_mul,hv,transpose_one]
  obtain ⟨hi,hii⟩ := inverse hb hq
  have ht : T.IsUpperTriangular := BlockTriangular.mul ha hi
  have hd (i) : 0 < T i i := by
    have hh := congrFun (IsUpperTriangular.diag_mul ha hi) i
    change T i i = A i i * B⁻¹ i i at hh
    rw [hh,hii]
    exact mul_pos (hp i) (inv_pos.mpr (hq i))
  have hit : (Tᵀ).IsUpperTriangular := (inv_eq_left_inv ho) ▸ (inverse ht hd).1
  have hT : T = 1 := by
    ext i j
    rcases lt_trichotomy i j with hij|rfl|hij
    · exact (hit hij).trans (one_apply_ne hij.ne).symm
    · have hh := congrFun (IsUpperTriangular.diag_mul hit ht) i
      rw [ho,diag_apply,one_apply_eq] at hh
      change 1 = T i i * T i i at hh
      rw [one_apply_eq]
      nlinarith [hd i]
    · exact (ht hij).trans (one_apply_ne hij.ne').symm
  have h := congrArg (fun M : Mat p ↦ M * B) hT
  change A * B⁻¹ * B = 1 * B at h
  rwa [Matrix.mul_assoc,nonsing_inv_mul _ hu,Matrix.mul_one,Matrix.one_mul] at h

#print axioms det_positive
#print axioms inverse
#print axioms unique

end DefinableGradient.Lift.Cholesky
