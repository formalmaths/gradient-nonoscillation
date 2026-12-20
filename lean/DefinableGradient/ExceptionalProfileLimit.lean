module

public import DefinableGradient.ExceptionalProfileDef

/-! # The invertible vertical limit in part (i) -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.ExceptionalProfile
open Matrix OMinimal Formula Minimum Time FrameRows

variable (C : Width) {O : Set (Point C.m)} {K H : ℝ} {A : Mat C.k}
  {R : Matrix (Fin C.k) (Fin C.m) ℝ}

/-- Lemma 3.35 (nri:r3:good, eq:s3-frame-limit). Take both matrix limits
on the same member of the base family. -/
theorem limits (hK : 1 ≤ K) (hO : O ∈ C.family) (h : ∀ y ∈ O,
      K * ‖C.N y‖ + ‖jacobian C.h y‖ + ‖vertical C y‖ + ‖(vertical C y)⁻¹‖ ≤ H) :
    ∃ (A : Mat C.k) (R : Matrix (Fin C.k) (Fin C.m) ℝ), ∀ δ : ℝ, 0 < δ →
      ∃ D ∈ C.family, D ⊆ O ∧ ∀ y ∈ D,
        ‖vertical C y - A‖ + ‖jacobian C.h y - R‖ < δ := by
  have h₁ (y) := mul_nonneg (zero_le_one.trans hK) (norm_nonneg (C.N y))
  obtain ⟨hf,hj⟩ := definable C
  obtain ⟨A,hA⟩ := matrix_limit C C.k.pos C.k.pos hO hf (H := H) (by
    intro y hy
    linarith [h y hy,h₁ y,norm_nonneg (jacobian C.h y),norm_nonneg ((vertical C y)⁻¹)])
  obtain ⟨R,hR⟩ := matrix_limit C C.k.pos C.positiveDim hO hj (H := H) (by
    intro y hy
    linarith [h y hy,h₁ y,norm_nonneg (vertical C y),norm_nonneg ((vertical C y)⁻¹)])
  refine ⟨A,R,?_⟩
  intro δ hδ
  obtain ⟨D,hD,hs,hd⟩ := hA _ (half_pos hδ)
  obtain ⟨F,hF,_,hf'⟩ := hR _ (half_pos hδ)
  exact ⟨_,C.complete_family.inter_mem hD hF,inter_subset_left.trans hs,
    fun y hy ↦ by linarith [hd _ hy.1,hf' _ hy.2]⟩

/-- Lemma 3.35 (nri:r3:good, eq:s3-frame-limit, eq:s3-vertical-limit).
Pull back the simultaneous estimate to the time filter, then retain its
first summand. -/
theorem time_limits (hl : ∀ δ : ℝ, 0 < δ → ∃ D ∈ C.family, D ⊆ O ∧ ∀ y ∈ D,
      ‖vertical C y - A‖ + ‖jacobian C.h y - R‖ < δ) :
    HasLimit C.𝓓 C.𝓙 (fun t ↦ ‖vertical C (C.B t) - A‖ + ‖jacobian C.h (C.B t) - R‖) 0 ∧
    HasLimit C.𝓓 C.𝓙 (fun t ↦ ‖vertical C (C.B t) - A‖) 0 := by
  constructor
  · intro δ hδ
    obtain ⟨D,hD,_,hd⟩ := hl _ hδ
    refine C.time.upward hD.2.2 ?_ (fun _ h ↦ C.time.domain C.visits.1 h.1)
    intro t ht
    exact ⟨ht.1,by rw [sub_zero,Real.norm_of_nonneg (by positivity)]; exact hd _ ht.2⟩
  · intro δ hδ
    obtain ⟨D,hD,_,hd⟩ := hl _ hδ
    refine C.time.upward hD.2.2 ?_ (fun _ h ↦ C.time.domain C.visits.1 h.1)
    intro t ht
    exact ⟨ht.1,by rw [sub_zero,norm_norm]; exact
      (le_add_of_nonneg_right (norm_nonneg _)).trans_lt (hd _ ht.2)⟩

/-- Lemma 3.35(i) (nri:r3:good, eq:s3-vertical-limit), pass the
uniform inverse inequality to the limit for each w, giving det A ≠ 0. -/
theorem nonsingular (hK : 1 ≤ K) (hH : 1 ≤ H) (hO : O ∈ C.family)
    (h : ∀ y ∈ O,
      K * ‖C.N y‖ + ‖jacobian C.h y‖ + ‖vertical C y‖ + ‖(vertical C y)⁻¹‖ ≤ H)
    (hl : ∀ δ : ℝ, 0 < δ → ∃ D ∈ C.family, D ⊆ O ∧ ∀ y ∈ D,
      ‖vertical C y - A‖ + ‖jacobian C.h y - R‖ < δ) :
    (∀ w : Point C.k, ‖w‖ ≤ H * ‖toEuclideanLin A w‖) ∧ A.det ≠ 0 := by
  have hcl : A ∈ closure (vertical C '' O) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨D,hD,hs,hd⟩ := hl _ hε
    obtain ⟨y,hy⟩ := C.complete_family.member_nonempty hD
    refine ⟨_,mem_image_of_mem _ (hs hy),?_⟩
    rw [dist_comm,dist_eq_norm]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans_lt (hd y hy)
  suffices hA : ∀ w : Point C.k, ‖w‖ ≤ H * ‖toEuclideanLin A w‖ from
    ⟨hA,(frame_inverse_bound A (zero_le_one.trans hH) hA).1⟩
  intro w
  have hc : Continuous (fun M : Mat C.k ↦ toEuclideanLin M w) := by
    let ev : Mat C.k →ₗ[ℝ] Point C.k :=
      (LinearMap.applyₗ (R := ℝ) (M₂ := Point C.k) w).comp toEuclideanLin.toLinearMap
    exact ev.continuous_of_finiteDimensional
  have hs : IsClosed {M : Mat C.k | ‖w‖ ≤ H * ‖toEuclideanLin M w‖} :=
    isClosed_le continuous_const (continuous_const.mul hc.norm)
  apply closure_minimal _ hs hcl
  rintro _ ⟨y,hy,rfl⟩
  have hi : ‖(vertical C y)⁻¹‖ ≤ H := by
    linarith [h y hy,mul_nonneg (zero_le_one.trans hK) (norm_nonneg (C.N y)),
      norm_nonneg (jacobian C.h y),norm_nonneg (vertical C y)]
  have he := (left_inverse C (hO.1 hy)).2
  have hh : ‖toEuclideanLin (vertical C y)⁻¹ (toEuclideanLin (vertical C y) w)‖ ≤
      H * ‖toEuclideanLin (vertical C y) w‖ :=
    (l2_opNorm_mulVec (vertical C y)⁻¹ (toEuclideanLin (vertical C y) w).ofLp).trans
      (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  rw [← Rotation.act_mul,Matrix.inv_eq_left_inv he,he,Rotation.act_one] at hh
  exact hh

#print axioms limits
#print axioms time_limits
#print axioms nonsingular

end DefinableGradient.NormalChart.ExceptionalProfile
