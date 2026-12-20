module

public import DefinableGradient.LiftCholeskySmooth

/-! # The two comparison inequalities for the supremum of evaluations -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Sample
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace
variable (C : DataLift) {b c : Point C.m} {y z v : Point (C.m + 1)}
    {Y : Mat (C.m + 1)} {i : Fin C.q}

/-- Lemma 4.11 (nri:pk:lift, eq:lift-norm). The Gram equation gives
the exact norm equality for all vectors. -/
theorem gram_norm {p : ℕ} {A B : Mat p} (he : Aᵀ * A = Bᵀ * B) (v : Point p) :
    ‖toEuclideanLin A v‖ = ‖toEuclideanLin B v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq,← DiskMetric.pair_transpose,← DiskMetric.pair_transpose,
    ← Rotation.act_mul,← Rotation.act_mul,he]

/-- Lemma 4.11 (nri:pk:lift, eq:lift-norm). For b in U the supremum
over all scaled rows exists and is nonnegative. -/
theorem gauge_data (hb : b ∈ C.U) (v : Point (C.m + 1)) :
    (rows C b).Nonempty ∧ 0 ≤ gauge C b v ∧
      ∀ r ∈ rows C b, |⟪r,v⟫| ≤ gauge C b v := by
  obtain ⟨K,_,hK⟩ := rows_bound C hb
  have h : BddAbove ((fun r ↦ |⟪r,v⟫|) '' rows C b) := by
    refine ⟨K * ‖v‖,?_⟩
    rintro _ ⟨r,hr,rfl⟩
    exact (abs_real_inner_le_norm r v).trans
      (mul_le_mul_of_nonneg_right (hK r hr) (norm_nonneg _))
  have hs (r) (hr : r ∈ rows C b) : |⟪r,v⟫| ≤ gauge C b v :=
    le_csSup h (mem_image_of_mem (fun r ↦ |⟪r,v⟫|) hr)
  obtain ⟨z,hz⟩ := sample_exists C
  have hi : (rows C b).Nonempty := ⟨_,⟨⟨0,C.q.pos⟩,z,hz,rfl⟩⟩
  obtain ⟨r,hr⟩ := hi
  exact ⟨⟨r,hr⟩,(abs_nonneg _).trans (hs r hr),hs⟩

/-- Lemma 4.11 (nri:pk:lift, eq:lift-norm). Multiplying a row by
Y⁻¹ and then by Y recovers its value. Apply Cauchy-Schwarz using
the individual Cramer bounds from eq:lift-coefficients. -/
theorem gauge_comparison (hb : b ∈ C.U) (hy : Y ∈ matrices C b)
    (hh : maximumDet C b ≤ 2 * |Y.det|) {E : Mat (C.m + 1)} (he : Eᵀ * E = Yᵀ * Y)
    (v : Point (C.m + 1)) :
    let s := Real.sqrt (C.m + 1 : ℝ)
    (2*s)⁻¹ * gauge C b v ≤ ‖toEuclideanLin E v‖ ∧
    ‖toEuclideanLin E v‖ = ‖toEuclideanLin Y v‖ ∧
    ‖toEuclideanLin Y v‖ ≤ s * gauge C b v := by
  intro s
  have hs : 0 < s := by unfold s; positivity
  have hcast : Real.sqrt (↑(C.m + 1 : ℕ)) = s := by simp [s]
  obtain ⟨hn,hg,hg'⟩ := gauge_data C hb v
  rw [gram_norm he]
  refine ⟨(inv_mul_le_iff₀ (by positivity : 0 < 2*s)).mpr ?_,rfl,?_⟩
  · apply csSup_le (hn.image _)
    rintro _ ⟨r,hr,rfl⟩
    obtain ⟨_,he',hc⟩ := cramer C hb hy hh hr
    let c : Point (C.m + 1) := toLp 2 (r.ofLp ᵥ* Y⁻¹)
    have hcn : ‖c‖ ≤ 2*s := by
      rw [mul_comm,← hcast]
      exact FrameWeighted.column_bound c (by norm_num) (fun j ↦ (hc j).1.trans (hc j).2)
    have h : ⟪c,toEuclideanLin Y v⟫ = ⟪r,v⟫ := by
      simp only [PiLp.inner_apply,Real.inner_apply]
      change c.ofLp ⬝ᵥ (Y *ᵥ v.ofLp) = r.ofLp ⬝ᵥ v.ofLp
      rw [dotProduct_mulVec,show c.ofLp ᵥ* Y = r.ofLp from he']
    change |⟪r,v⟫| ≤ _
    rw [← h]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hcn (norm_nonneg _))
  rw [← hcast]
  apply FrameWeighted.column_bound _ hg
  intro j
  have h := hg' _ (hy j)
  simp only [PiLp.inner_apply,Real.inner_apply] at h
  exact h

#print axioms gram_norm
#print axioms gauge_data
#print axioms gauge_comparison

end DefinableGradient.Lift.Sample
