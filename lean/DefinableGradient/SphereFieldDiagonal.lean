module

public import DefinableGradient.SphereFieldMetricDef

/-! # Positive definiteness and the sharp common chart bound -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Comparison
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C)
  {n : ℕ} {u : Point n → Point (C.m + 1)} {z : Point n → Point C.k}
  {p : Point (C.m + 1) × Point C.k}

variable {m : ℕ} {g : Mat m} {H : ℝ}

/-- Lemma 4.7 (lem:sphere-field, it:sphere-metric). Invert the two
diagonal blocks separately and check positive definiteness. -/
theorem diagonal_pos (hg : g.PosDef) :
    (diskDiag g (1 : Mat 1)).PosDef ∧
    (diskDiag g (1 : Mat 1))⁻¹ = diskDiag g⁻¹ (1 : Mat 1) := by
  have hi : diskDiag g⁻¹ (1 : Mat 1) * diskDiag g (1 : Mat 1) = 1 := by
    apply Matrix.toEuclideanLin.injective
    ext1 x
    obtain ⟨⟨w,s⟩,rfl⟩ := (splitHomeo m).surjective x
    change toEuclideanLin _ (concatenate w (singletonCoord s)) =
      toEuclideanLin _ (concatenate w (singletonCoord s))
    rw [Rotation.act_mul,DiskMetric.diagonal,DiskMetric.diagonal,
      ← Rotation.act_mul,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.det_pos.ne')]
    simp only [Rotation.act_one]
  have h₀ : (fromBlocks g 0 0 (1 : Mat 1)).PosSemidef := by
    let _ : Invertible (1 : Mat 1) := ⟨1,one_mul _,one_mul _⟩
    have h := PosDef.fromBlocks₂₂ g (0 : Matrix (Fin m) (Fin 1) ℝ) (D := (1 : Mat 1)) PosDef.one
    simpa using h.mpr (by simpa using hg.posSemidef)
  have h : (diskDiag g (1 : Mat 1)).PosSemidef := h₀.submatrix finSumFinEquiv.symm
  exact ⟨h.posDef_iff_det_ne_zero.mpr (det_ne_zero_of_left_inverse hi),inv_eq_left_inv hi⟩

/-- Lemma 4.7 (lem:sphere-field, it:sphere-metric). Orthogonality
of the blocks preserves the same bound H, including when m = 0. -/
theorem diagonal_norm (hg : ‖g‖ ≤ H) (hh : 1 ≤ H) :
    ‖diskDiag g (1 : Mat 1)‖ ≤ H := by
  have h₀ := zero_le_one.trans hh
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ h₀
  intro x
  obtain ⟨⟨b,r⟩,rfl⟩ := (splitHomeo m).surjective x
  let v := singletonCoord r
  change ‖toEuclideanLin (diskDiag g (1 : Mat 1)) (concatenate b v)‖ ≤ H * ‖concatenate b v‖
  have h : ‖toEuclideanLin g b‖ ≤ H * ‖b‖ :=
    (l2_opNorm_mulVec g b.ofLp).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg b))
  rw [DiskMetric.diagonal,Rotation.act_one,← sq_le_sq₀ (norm_nonneg _) (by positivity),
    Fourth.norm_cat,mul_pow,Fourth.norm_cat,mul_add,← mul_pow,← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h _)
    (pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) hh) _)

/-- Lemma 4.7 (lem:sphere-field, it:sphere-metric). Both metric
bounds with the same constant H as in Setting 4.1. -/
theorem metric_bounds :
    MetricValues C.polarDomain L.gbar ∧
      ∀ y ∈ C.polarDomain, max ‖L.gbar y‖ ‖(L.gbar y)⁻¹‖ ≤ C.H := by
  constructor
  · intro y hy
    rw [diagonal_eq C L hy]
    have hp := (diagonal_pos (Bands.graph_metric_pos C.toNormal hy.1)).1
    exact ⟨by rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hp.isHermitian.eq.symm,hp⟩
  intro y hy
  rw [diagonal_eq C L hy,(diagonal_pos (Bands.graph_metric_pos C.toNormal hy.1)).2]
  let b := fstCoord C.m 1 y
  have h := C.chartBound b hy.1
  have hδ := (C.distance b hy.1).1.1
  have he : 0 ≤ C.δ b * (‖iteratedFDeriv ℝ 2 C.P b‖ + ‖fderiv ℝ C.N b‖) := by positivity
  have hs : ‖C.g b‖ + ‖(C.g b)⁻¹‖ ≤ C.H := by
    linarith [norm_nonneg (C.N b),norm_nonneg (fderiv ℝ C.P b)]
  exact max_le (diagonal_norm ((le_add_of_nonneg_right (norm_nonneg _)).trans hs) C.bounds.1)
    (diagonal_norm ((le_add_of_nonneg_left (norm_nonneg _)).trans hs) C.bounds.1)

#print axioms diagonal_pos
#print axioms diagonal_norm
#print axioms metric_bounds

end DefinableGradient.Polar.Comparison
