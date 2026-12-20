module

public import DefinableGradient.FrameUniform
public import DefinableGradient.FrameProjection
public import DefinableGradient.FrameTransverse
public import DefinableGradient.FrameOriginalCramer

/-! # Spectral bounds for the metric block and the complete frame -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
namespace DefinableGradient.NormalChart
open Time Formula Minimum OMinimal

/-- Lemma 2.46 (nri:s2:frame), after eq:chart:block. Apply the
two pullback inequalities to the orthonormal eigenvectors of g,
then bound both operators in the same eigenbasis. -/
theorem frame_spectral {m : ℕ} {g : Mat m} {K : ℝ} (hk : 0 < K) (hg : g.PosDef)
    (hl : ∀ v, K⁻¹ * ‖v‖ ^ 2 ≤ ⟪v, toEuclideanLin g v⟫)
    (hu : ∀ v, ⟪v, toEuclideanLin g v⟫ ≤ K ^ 3 * ‖v‖ ^ 2) :
    ‖g‖ ≤ K ^ 3 ∧ ‖g⁻¹‖ ≤ K := by
  let V := hg.1.eigenvectorBasis
  let μ := hg.1.eigenvalues
  have hv (i) : toEuclideanLin g (V i) = μ i • V i :=
    congrArg (WithLp.toLp 2) (hg.1.mulVec_eigenvectorBasis i)
  have hb (i) : K⁻¹ ≤ μ i ∧ μ i ≤ K ^ 3 := by
    have he := And.intro (hl (V i)) (hu (V i))
    rwa [hv, real_inner_smul_right, real_inner_self_eq_norm_sq,
      V.orthonormal.1 i, one_pow, mul_one, mul_one, mul_one] at he
  have hn {G : Mat m} (hh : G.PosDef) {L : ℝ} (hp : 0 < L) (a : Fin m → ℝ)
      (ha : ∀ i, a i ∈ Ioc 0 L) (he : ∀ i, toEuclideanLin G (V i) = a i • V i) :
      ‖G‖ ≤ L := by
    rw [l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ hp.le
    intro w
    change ‖toEuclideanLin G w‖ ≤ _
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hp.le (norm_nonneg _)), mul_pow,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← V.sum_inner_mul_inner, ← V.sum_inner_mul_inner w, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi : ⟪V i, toEuclideanLin G w⟫ = a i * ⟪V i, w⟫ := by
      rw [← real_inner_smul_left, ← he, ← LinearMap.adjoint_inner_right,
        ← toEuclideanLin_conjTranspose_eq_adjoint, hh.isHermitian.eq]
    rw [real_inner_comm (V i) (toEuclideanLin G w), hi, real_inner_comm (V i) w,
      ← sq, mul_pow, ← sq]
    exact mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ (ha i).1.le hp.le).mpr (ha i).2) (sq_nonneg _)
  refine ⟨hn hg (pow_pos hk 3) μ (fun i ↦ ⟨hg.eigenvalues_pos i,(hb i).2⟩) hv,
    hn hg.inv hk (fun i ↦ (μ i)⁻¹) ?_ ?_⟩
  · intro i
    exact ⟨inv_pos.mpr (hg.eigenvalues_pos i), (inv_le_comm₀ (hg.eigenvalues_pos i) hk).mpr
      (hb i).1⟩
  intro i
  have hi : μ i ≠ 0 := (hg.eigenvalues_pos i).ne'
  apply (smul_right_inj hi).mp
  rw [smul_inv_smul₀ hi, ← map_smul, ← hv, ← Rotation.act_mul,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.det_pos.ne'), Rotation.act_one]

#print axioms frame_spectral

open FrameCalc
/-- Lemma 2.46 (nri:s2:frame), after eq:chart:block.
Evaluate the block identity on both components, use the pullback
spectral bounds, and recover the determinant and the four norms. -/
theorem frame_estimates_original {m k : ℕ} (A : Matrix (Fin (m + k)) (Fin m) ℝ)
    (M : Mat (m + k)) (N : Matrix (Fin (m + k)) (Fin k) ℝ) {L : ℝ} (h1 : 1 ≤ L)
    (hA : ‖A‖ ≤ L) (hl : ∀ v, ‖v‖ ≤ ‖toEuclideanLin A v‖) (hs : Mᵀ = M)
    (hM : ‖M‖ ≤ L) (hc : ∀ z, L⁻¹ * ‖z‖ ^ 2 ≤ ⟪z, toEuclideanLin M z⟫)
    (hpos : (Aᵀ * M * A).PosDef) (ho : Aᵀ * M * N = 0) (hn : Nᵀ * M * N = 1) :
    let S := columns A N
    let g := Aᵀ * M * A
    S.det * g.det ≠ 0 ∧ ‖S‖ ≤ L ^ 3 ∧ ‖S⁻¹‖ ≤ L ^ 3 ∧ ‖g‖ ≤ L ^ 3 ∧ ‖g⁻¹‖ ≤ L ^ 3 := by
  intro S g
  have hL := zero_lt_one.trans_le h1
  have hgu (v : Point m) : ⟪v,toEuclideanLin g v⟫ ≤ L ^ 3 * ‖v‖ ^ 2 := by
    unfold g
    rw [← frame_gram_form]
    refine (frame_energy_upper hM _).trans ?_
    have hh : ‖toEuclideanLin A v‖ ≤ L * ‖v‖ :=
      (chart_action_bound A v).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh 2) hL.le).trans_eq
      (by ring)
  have hglo := frame_pullback_lower (inv_pos.mpr hL) hl hc
  obtain ⟨hg, hgi⟩ := frame_spectral hL hpos hglo hgu
  have he := frame_energy_bounds A M N hs ho hn h1 hg hglo
  have hslow : ∀ z, ‖z‖ ≤ L * ‖toEuclideanLin S z‖ := by
    intro z
    have h := (he z).1.trans (frame_energy_upper hM _)
    rw [inv_mul_le_iff₀ hL] at h
    apply le_of_sq_le_sq _ (by positivity)
    unfold S
    nlinarith only [h]
  obtain ⟨hds, hsi⟩ := frame_inverse_bound S hL.le hslow
  have hsup : ∀ z, ‖toEuclideanLin S z‖ ≤ L ^ 2 * ‖z‖ := by
    intro z
    have h := (hc _).trans (he z).2
    rw [inv_mul_le_iff₀ hL] at h
    apply le_of_sq_le_sq _ (by positivity)
    unfold S
    nlinarith only [h]
  have hS : ‖S‖ ≤ L ^ 2 := by
    rw [l2_opNorm_def]
    exact ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg L) hsup
  have h₁₃ : L ≤ L ^ 3 := by simpa using pow_le_pow_right₀ h1 (show 1 ≤ 3 by decide)
  exact ⟨mul_ne_zero hds hpos.det_pos.ne', hS.trans (pow_le_pow_right₀ h1 (by decide)),
    hsi.trans h₁₃, hg, hgi.trans h₁₃⟩

#print axioms frame_estimates_original

end DefinableGradient.NormalChart
