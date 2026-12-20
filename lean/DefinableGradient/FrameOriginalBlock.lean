module

public import DefinableGradient.FrameProjection
public import DefinableGradient.FrameUniform

public import Mathlib.LinearAlgebra.Matrix.Block

/-! # The full matrix identity in the original column order -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
namespace DefinableGradient.NormalChart
open Time Formula Minimum OMinimal

/-- Lemma 2.46 (nri:s2:frame), eq:chart:block. Write the Gram
matrix with the first m and last k coordinates separated. -/
theorem frame_split {m k : ℕ} (A : Matrix (Fin (m + k)) (Fin m) ℝ)
    (M : Mat (m + k)) (N : Matrix (Fin (m + k)) (Fin k) ℝ) :
    let S := columns A N
    Sᵀ * M * S = fun i j ↦ Matrix.fromBlocks (Aᵀ * M * A) (Aᵀ * M * N)
      (Nᵀ * M * A) (Nᵀ * M * N) (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := by
  intro S
  ext i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd,
      fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
      Matrix.mul_apply,transpose_apply,S,columns,Fin.append_left,Fin.append_right]

#print axioms frame_split

/-- Lemma 2.46 (nri:s2:frame), eq:chart:block. Orthogonal projection
and normalization are precisely the two nontrivial block conditions. -/
theorem frame_block_original {m k : ℕ} (A : Matrix (Fin (m + k)) (Fin m) ℝ)
    (M : Mat (m + k)) (N : Matrix (Fin (m + k)) (Fin k) ℝ) (hs : Mᵀ = M) :
    let S := columns A N
    let g := Aᵀ * M * A
    (Sᵀ * M * S = fun i j ↦ Matrix.fromBlocks g 0 0 (1 : Mat k)
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)) ↔
      Aᵀ * M * N = 0 ∧ Nᵀ * M * N = 1 := by
  intro S g
  unfold S
  rw [frame_split]
  constructor
  · intro he
    constructor
    · ext i j
      simpa only [finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd,
        fromBlocks_apply₁₂] using congrFun (congrFun he (i.castAdd k)) (j.natAdd m)
    · ext i j
      simpa only [finSumFinEquiv_symm_apply_natAdd,fromBlocks_apply₂₂] using
        congrFun (congrFun he (i.natAdd m)) (j.natAdd m)
  · rintro ⟨ho,hn⟩
    have ho' : Nᵀ * M * A = 0 := by
      have h := congrArg Matrix.transpose ho
      rwa [transpose_mul, transpose_mul, transpose_transpose, hs,
        ← Matrix.mul_assoc, transpose_zero] at h
    rw [ho,ho',hn]

#print axioms frame_block_original

end DefinableGradient.NormalChart
