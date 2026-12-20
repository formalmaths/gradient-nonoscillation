module

public import DefinableGradient.ExceptionalProfileInverse

/-! # The uniform frame and inverse bounds -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.ExceptionalProfile
open Matrix OMinimal Formula Minimum Time FrameRows

variable (C : Width)

/-- Lemma 3.35 (nri:r3:good, eq:s3-frame-bound), E is isometric,
and each of the two row blocks contracts the frame norm. -/
theorem norm_inclusion : ‖inclusion C‖ = 1 := by
  have hh (w : Point C.k) : ‖toEuclideanLin (inclusion C) w‖ = ‖w‖ := by
    rw [inclusion_apply]
    change ‖concatenate (0 : Point C.m) w‖ = ‖w‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),Fourth.norm_cat,
      norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
  apply le_antisymm
  · rw [l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    rw [one_mul]
    exact (hh w).le
  · let w : Point C.k := EuclideanSpace.single (⟨0,C.k.pos⟩ : Fin C.k) 1
    have hw : ‖w‖ = 1 := by simp [w]
    have h : ‖toEuclideanLin (inclusion C) w‖ ≤ ‖inclusion C‖ * ‖w‖ :=
      l2_opNorm_mulVec (inclusion C) w.ofLp
    rwa [hh,hw,mul_one] at h

/-- Lemma 3.35 (nri:r3:good, eq:s3-frame-bound), the operator
bound on the two blocks of N. -/
theorem blocks {m k : ℕ} (N : Matrix (Fin (m + k)) (Fin k) ℝ) :
    ‖upper m k N‖ ≤ ‖N‖ ∧ ‖lower m k N‖ ≤ ‖N‖ := by
  have hh (v : Point k) : ‖toEuclideanLin (upper m k N) v‖ ≤ ‖N‖ * ‖v‖ ∧
      ‖toEuclideanLin (lower m k N) v‖ ≤ ‖N‖ * ‖v‖ := by
    have hn : ‖toEuclideanLin N v‖ ≤ ‖N‖ * ‖v‖ := l2_opNorm_mulVec N v.ofLp
    rw [split_action] at hn
    refine ⟨(Fourth.norm_first _ _).trans hn,le_trans ?_ hn⟩
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),Fourth.norm_cat]
    exact le_add_of_nonneg_left (sq_nonneg _)
  constructor
  · rw [l2_opNorm_def (upper m k N)]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg N) fun v ↦ (hh v).1
  · rw [l2_opNorm_def (lower m k N)]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg N) fun v ↦ (hh v).2

/-- Lemma 3.35 (nri:r3:good, eq:s3-frame-bound), uniform bounds
on a family member using the metric on the half-radius ball and the
Lipschitz constant of h. -/
theorem uniform {K : ℝ} (hK : 1 ≤ K) :
    ∃ H : ℝ, 1 ≤ H ∧ ∃ O ∈ C.family, ∀ y ∈ O,
      K * ‖C.N y‖ + ‖jacobian C.h y‖ + ‖vertical C y‖ + ‖(vertical C y)⁻¹‖ ≤ H := by
  have hp := half_pos C.flow.hε.1
  let O := C.U ∩ C.P ⁻¹' Metric.ball 0 (C.ε / 2)
  have hO : O ∈ C.family := by
    have hd := C.S.defSet_ball_preimage (Barrier.NoReturn.position C.toNormal).2 0 _ hp
    refine ⟨inter_subset_left,hd,C.time.upward (C.origin _ hp) ?_
      (fun _ h ↦ C.time.domain C.visits.1 h.1)⟩
    intro t ht
    refine ⟨ht.1,(C.tube.1 (C.coords _ ht.1).1).1,?_⟩
    change C.P (C.B t) ∈ Metric.ball 0 (C.ε / 2)
    rw [Metric.mem_ball,dist_eq_norm]
    exact ht.2
  obtain ⟨A,hA,hb⟩ := Freezing.frame_bound C.toNormal
  have ha : 0 ≤ A := by linarith
  obtain ⟨L,hL⟩ := C.graph.2.2
  refine ⟨max 1 (K * A + L + (A + L * A) + A * A),le_max_left _ _,O,hO,?_⟩
  intro y hy
  have hx : C.P y ∈ Metric.ball 0 (C.ε / 2) := hy.2
  rw [Metric.mem_ball,dist_zero_right] at hx
  have hg := hb _ hy.1 hx.le
  have hn : ‖C.N y‖ ≤ A := by
    linarith [norm_nonneg (fderiv ℝ C.P y),norm_nonneg (C.M (C.P y)),
      norm_nonneg ((C.M (C.P y))⁻¹)]
  have hm : ‖C.M (C.P y)‖ ≤ A := by
    linarith [norm_nonneg (fderiv ℝ C.P y),norm_nonneg (C.N y),norm_nonneg ((C.M (C.P y))⁻¹)]
  have hh : ‖jacobian C.h y‖ ≤ L := by
    rw [FrameSmooth.jac_norm]
    apply norm_fderiv_le_of_lip' ℝ (by positivity)
    filter_upwards [C.base.1.mem_nhds hy.1] with x hx'
    simpa only [dist_eq_norm] using hL.dist_le_mul x hx' y hy.1
  have hf : ‖vertical C y‖ ≤ A + L * A := by
    obtain ⟨hu,hl⟩ := blocks (m := C.m) (k := C.k.val) (C.N y)
    exact (norm_sub_le _ _).trans (add_le_add (hl.trans hn)
      ((l2_opNorm_mul _ _).trans (mul_le_mul hh (hu.trans hn) (norm_nonneg _) (by positivity))))
  have hi : ‖(vertical C y)⁻¹‖ ≤ A * A := by
    rw [Matrix.inv_eq_left_inv (left_inverse C hy.1).2]
    refine (l2_opNorm_mul _ _).trans ?_
    rw [norm_inclusion,mul_one]
    have hn' : ‖(C.N y)ᵀ‖ ≤ A := by
      rwa [← conjTranspose_eq_transpose_of_trivial,l2_opNorm_conjTranspose]
    exact (l2_opNorm_mul _ _).trans (mul_le_mul hn' hm (norm_nonneg _) ha)
  exact (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hn
    (zero_le_one.trans hK)) hh) hf) hi).trans (le_max_right _ _)

#print axioms norm_inclusion
#print axioms blocks
#print axioms uniform

end DefinableGradient.NormalChart.ExceptionalProfile
