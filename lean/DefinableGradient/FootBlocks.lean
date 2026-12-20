module

public import DefinableGradient.FootInjective
public import DefinableGradient.ChartInverseOriginal

/-! # Block triangular determinants for the change of base -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

open LinearMap in
/-- Lemma 3.13 (nri:glorder:dual, eq:disk:jacobian). Determinant
formula for the two triangular factors on the product of point spaces. -/
theorem block_det {m k : ℕ} (F : Point m × Point k →L[ℝ] Point m × Point k)
    (A : Point m →L[ℝ] Point m) (D : Point k →L[ℝ] Point k)
    (ha : ∀ u, (F (u, 0)).1 = A u) (hd : ∀ v, (F (0, v)).2 = D v)
    (ht : (∀ u, (F (u, 0)).2 = 0) ∨ (∀ v, (F (0, v)).1 = 0)) :
    LinearMap.det F.toLinearMap = LinearMap.det A.toLinearMap * LinearMap.det D.toLinearMap := by
  let b := Module.finBasis ℝ (Point m)
  let c := Module.finBasis ℝ (Point k)
  let L := F.toLinearMap
  let X := LinearMap.inl ℝ (Point m) (Point k)
  let Y := LinearMap.inr ℝ (Point m) (Point k)
  let P := LinearMap.fst ℝ (Point m) (Point k)
  let Q := LinearMap.snd ℝ (Point m) (Point k)
  have h₁ : P ∘ₗ L ∘ₗ X = A.toLinearMap := LinearMap.ext ha
  have h₂ : Q ∘ₗ L ∘ₗ Y = D.toLinearMap := LinearMap.ext hd
  rw [← LinearMap.det_toMatrix (b.prod c),LinearMap.toMatrix_prod_eq_fromBlocks]
  change (fromBlocks (LinearMap.toMatrix b b (P ∘ₗ L ∘ₗ X))
    (LinearMap.toMatrix c b (P ∘ₗ L ∘ₗ Y)) (LinearMap.toMatrix b c (Q ∘ₗ L ∘ₗ X))
    (LinearMap.toMatrix c c (Q ∘ₗ L ∘ₗ Y))).det = _
  rw [h₁,h₂]
  rcases ht with h|h
  · have hh : Q ∘ₗ L ∘ₗ X = 0 := LinearMap.ext h
    rw [hh,map_zero,det_fromBlocks_zero₂₁,LinearMap.det_toMatrix,LinearMap.det_toMatrix]
  · have hh : P ∘ₗ L ∘ₗ Y = 0 := LinearMap.ext h
    rw [hh,map_zero,det_fromBlocks_zero₁₂,LinearMap.det_toMatrix,LinearMap.det_toMatrix]

#print axioms block_det

end DefinableGradient.NormalChart.Foot
