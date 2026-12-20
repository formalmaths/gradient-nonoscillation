module

public import DefinableGradient.CapRecoveryDistance

/-! # Spectral coercivity of the full polar metric -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar
variable (B : Band) {y : Point (B.C.m + 1)} {r : ℝ}

/-- Lemma 5.6(ii) (lem:cap-limits, eq:cap-coercive). Apply the
spectral theorem to the polar metric of 4.7. Its inverse norm gives
1 ≤ Hλ separately for each eigenvalue λ of the full polar block. -/
theorem polar_spectral (hy : y ∈ B.C.polarDomain) (w : Point (B.C.m + 1)) :
    ‖w‖^2 ≤ B.C.H * ⟪w,toEuclideanLin (B.L.gbar y) w⟫ := by
  obtain ⟨hm,hb⟩ := Comparison.metric_bounds B.C B.L
  obtain ⟨ht,hg⟩ := hm y hy
  have hi := (max_le_iff.mp (hb y hy)).2
  let V := hg.1.eigenvectorBasis
  rw [← real_inner_self_eq_norm_sq,← V.sum_inner_mul_inner,
    ← V.sum_inner_mul_inner w (toEuclideanLin (B.L.gbar y) w),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let μ := hg.1.eigenvalues i
  have hp : 0 < μ := hg.eigenvalues_pos i
  have hv : toEuclideanLin (B.L.gbar y) (V i) = μ • V i :=
    congrArg (WithLp.toLp 2) (hg.1.mulVec_eigenvectorBasis i)
  have hd : IsUnit (B.L.gbar y).det := isUnit_iff_ne_zero.mpr hg.det_pos.ne'
  have hu : 1 ≤ B.C.H * μ := by
    have h : ‖toEuclideanLin (B.L.gbar y)⁻¹ (toEuclideanLin (B.L.gbar y) (V i))‖ ≤
        B.C.H * ‖toEuclideanLin (B.L.gbar y) (V i)‖ := Freezing.action hi _
    rw [← Rotation.act_mul,nonsing_inv_mul _ hd,Rotation.act_one,hv,norm_smul,
      Real.norm_of_nonneg hp.le,V.orthonormal.1 i,mul_one] at h
    exact h
  have he := DiskMetric.pair_transpose (B.L.gbar y) (V i) w
  rw [← ht,hv,real_inner_smul_left] at he
  rw [he,real_inner_comm w (V i)]
  linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg ⟪w,V i⟫)]

/-- Lemma 5.6(ii) (lem:cap-limits). The radial scale belongs to (0,1)
on O, so the second cost term dominates the angular norm squared. -/
theorem band_spectral (t) (ht : t ∈ B.O ×ˢ Ioo 0 B.radius) :
    ‖concatenate (B.V t) (B.P t)‖^2 ≤ B.C.H * B.M t := by
  have hy := B.base.2.2 ht.1
  have ha : B.L.a t.1 ∈ Ioo (0 : ℝ) 1 := by
    rw [B.L.radius _ hy.1]
    exact ⟨hy.1.2,hy.2⟩
  have hscale : 1 ≤ B.L.a t.1 ^ (-2 : ℤ) := by
    rw [_root_.zpow_neg,zpow_ofNat]
    exact (one_le_inv₀ (sq_pos_of_pos ha.1)).mpr (pow_le_one₀ ha.1.le ha.2.le)
  have hp := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le B.C.bounds.1 hscale)
    (sq_nonneg ‖B.P t‖)
  rw [one_mul,mul_assoc] at hp
  rw [Fourth.norm_cat,(B.selected t ht).2.1,CapData.cost,mul_add]
  exact add_le_add (polar_spectral B hy.1 _) hp

#print axioms polar_spectral
#print axioms band_spectral

end DefinableGradient.Bands
