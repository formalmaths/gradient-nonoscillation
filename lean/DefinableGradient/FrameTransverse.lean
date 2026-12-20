module

public import DefinableGradient.FrameProjected
public import DefinableGradient.TransferBlock

/-! # The horizontal and vertical parts of the frame -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
namespace DefinableGradient.NormalChart
open Time Formula Minimum OMinimal

namespace FrameRows
variable {a d k : ℕ}

def rows (i : Fin a → Fin d) :
    Matrix (Fin d) (Fin k) ℝ →L[ℝ] Matrix (Fin a) (Fin k) ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun N ↦ N.submatrix i id
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

def upper (m k : ℕ) :
    Matrix (Fin (m + k)) (Fin k) ℝ →L[ℝ] Matrix (Fin m) (Fin k) ℝ :=
  rows (Fin.castAdd k)

def lower (m k : ℕ) :
    Matrix (Fin (m + k)) (Fin k) ℝ →L[ℝ] Mat k :=
  rows (Fin.natAdd m)

/-- Lemma 2.46 (nri:s2:frame), clause (i). -/
theorem halves (N : Matrix (Fin (a + k)) (Fin k) ℝ) :
    N = (columns (upper a k N)ᵀ (lower a k N)ᵀ)ᵀ := by
  ext i j
  cases i using Fin.addCases <;>
    simp only [columns, transpose_apply, Fin.append_left, Fin.append_right] <;> rfl

theorem split_action (N : Matrix (Fin (a + k)) (Fin k) ℝ) (v : Point k) :
    toEuclideanLin N v = concatenate (toEuclideanLin (upper a k N) v)
      (toEuclideanLin (lower a k N) v) := (split_coords (toEuclideanLin N v)).symm

#print axioms rows
#print axioms upper
#print axioms lower
#print axioms halves
#print axioms split_action
end FrameRows

open FrameRows
variable {𝓢 : OMinimal} {m : ℕ} {k : ℕ+} {L ε : ℝ} {β : ℚ}
    {𝔹 : Set (Point (m + k.val))} {M : Point (m + k.val) → Mat (m + k.val)}
    {J : Set ℝ} {𝓓 : Set (Set ℝ)} {b : ℝ → Point m} {h : Point m → Point k}
    {P : Point m → Point (m + k.val)} {𝓤 : Set (Point m)}
    {M₀ : Point m → Mat (m + k.val)} {E : Matrix (Fin (m + k.val)) (Fin k) ℝ}
    (f : FrameData 𝓢 m k L ε β 𝔹 M J 𝓓 b h P 𝓤 M₀ E)

include f

/-- Lemma 2.46 (nri:s2:frame), the decomposition just after eq:chart:block. -/
theorem FrameData.normal_difference {W : Set (Point m)} (ho : IsOpen W)
    (hp : ContDiffOn ℝ 1 P W) (hh : ContDiffOn ℝ 1 h W) (u) (hu : u ∈ W)
    (N : Matrix (Fin (m + k.val)) (Fin k) ℝ) :
    N - jacobian P u * upper m k.val N =
      E * (lower m k.val N - jacobian h u * upper m k.val N) := by
  apply Matrix.toEuclideanLin.injective
  ext1 v
  rw [map_sub, LinearMap.sub_apply, rectangular_action, rectangular_action, f.vertical,
    f.tangent ho hp hh u hu, map_sub, LinearMap.sub_apply, rectangular_action,
    split_action N v, Fourth.cat_sub, sub_self]

/-- Lemma 2.46 (nri:s2:frame), clause (xi). -/
theorem FrameData.transverse {W : Set (Point m)} (ho : IsOpen W)
    (hp : ContDiffOn ℝ 1 P W) (hh : ContDiffOn ℝ 1 h W) (hs : W ⊆ 𝓤)
    (u) (hu : u ∈ W) (N : Matrix (Fin (m + k.val)) (Fin k) ℝ)
    (hor : (jacobian P u)ᵀ * M₀ u * N = 0) (hn : Nᵀ * M₀ u * N = 1) :
    Nᵀ * M₀ u * E * (lower m k.val N - jacobian h u * upper m k.val N) = 1 := by
  have hm : (M₀ u)ᵀ = M₀ u := by
    rw [f.pullback u (hs hu)]
    exact (f.metric (P u) (by have := hs hu; rwa [f.base] at this)).1.symm
  have he := congrArg Matrix.transpose hor
  rw [transpose_mul, transpose_mul, transpose_transpose, hm, transpose_zero,
    ← Matrix.mul_assoc] at he
  rw [Matrix.mul_assoc _ E, ← f.normal_difference ho hp hh u hu N, Matrix.mul_sub,
    ← Matrix.mul_assoc, he, Matrix.zero_mul, sub_zero, hn]

#print axioms FrameData.normal_difference
#print axioms FrameData.transverse

end DefinableGradient.NormalChart
