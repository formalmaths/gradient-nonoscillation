module

public import DefinableGradient.FramePoint
public import DefinableGradient.FrameProjection

/-! # The projected inclusion and normalization in dimension zero -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
namespace DefinableGradient.NormalChart
open Time Formula Minimum OMinimal

open FrameCalc
/-- Lemma 2.46 (nri:s2:frame), eq:chart:project and it:chart:point.
The zero-column correction vanishes. Under the canonical indexing
of the vertical coordinates, conjugation by E preserves the positive
inverse square root. -/
theorem point_normalization {k : ℕ} (E : Matrix (Fin (0 + k)) (Fin k) ℝ)
    (hv : ∀ v, toEuclideanLin E v = concatenate (0 : Point 0) v)
    (G : Mat (0 + k)) (hG : G.PosDef) (A : Matrix (Fin (0 + k)) (Fin 0) ℝ) :
    let R := projected A G E
    R = E ∧ normalized R G = CFC.sqrt G⁻¹ * E := by
  intro R
  have hR : R = E := by
    unfold R projected
    rw [show A = 0 from Subsingleton.elim _ _, Matrix.zero_mul, sub_zero]
  have he := frame_vertical_entry E hv
  have hee : Eᵀ * E = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_add, transpose_apply, he, Matrix.one_apply]
    simp [eq_comm]
  have hee' : E * Eᵀ = 1 := by
    ext i j
    cases i using Fin.addCases with
    | left i => exact Fin.elim0 i
    | right i =>
      cases j using Fin.addCases with
      | left j => exact Fin.elim0 j
      | right j =>
        simp only [Matrix.mul_apply, transpose_apply, he, Matrix.one_apply]
        simp
  have hInv : (Eᵀ * G * E)⁻¹ = Eᵀ * G⁻¹ * E := by
    apply Matrix.inv_eq_left_inv
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc E Eᵀ, hee', Matrix.one_mul, ← Matrix.mul_assoc G⁻¹ G,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hG.det_pos.ne'), Matrix.one_mul, hee]
  let B := CFC.sqrt G⁻¹
  have hB : B * B = G⁻¹ := CFC.sqrt_mul_sqrt_self _ hG.inv.posSemidef.nonneg
  have hBp : 0 ≤ Eᵀ * B * E := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      ((CFC.sqrt_nonneg G⁻¹).posSemidef.conjTranspose_mul_mul_same E).nonneg
  have hK : CFC.sqrt (Eᵀ * G * E)⁻¹ = Eᵀ * B * E := by
    refine CFC.sqrt_unique ?_ hBp
    rw [hInv]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc E Eᵀ, hee', Matrix.one_mul, ← Matrix.mul_assoc B B, hB]
  refine ⟨hR, ?_⟩
  rw [hR, normalized, hK, ← Matrix.mul_assoc E, ← Matrix.mul_assoc E, hee', Matrix.one_mul]
#print axioms point_normalization

end DefinableGradient.NormalChart
