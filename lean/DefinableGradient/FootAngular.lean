module

public import DefinableGradient.FootSolution

/-! # Smallness of the solution and angular symmetry -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ι : Point C.m × Point C.k × Point C.m → Jet C.m C.k)
variable {W : Set (Point C.m)} {ψ : Point C.m × Point C.k → Point C.m}

/-- Lemma 3.13 (nri:glorder:dual), the base coordinate φ on the enlarged disk. -/
def phi (ψ : Point C.m × Point C.k → Point C.m) (x : Point C.m × Point C.k) :=
  shift C x.1 (ψ x)

/-- Lemma 3.13 (nri:glorder:dual, it:disk:angular), the specified first unit vector. -/
theorem axis_norm : ‖C.e‖ = 1 := by
  let i : Fin C.k := ⟨0,C.k.pos⟩
  have he : C.e = EuclideanSpace.single i (1 : ℝ) := by
    ext j
    rw [C.axis,PiLp.single_apply]
    by_cases h : j.val = 0
    · rw [ite_eq_left h,ite_eq_left (show j = i from Fin.ext h)]
    · rw [ite_eq_right h,ite_eq_right (show j ≠ i from fun e ↦ h (congrArg Fin.val e))]
  simp [he]

/-- Lemma 3.13 (nri:glorder:dual), uniform smallness of ψ follows from
the pointwise estimate and the uniform bound at s = 0. -/
theorem psi_small
    (hi : ∀ y ∈ C.U, ∀ z, ∀ u ∈ C.U, ι (y, z, u) = (y, C.a y, gradient C.a y, z, u))
    (hw : W ∈ C.family) (hs : W ⊆ base C)
    {H : ℝ} (hH : 1 ≤ H) (hg : ∀ y ∈ W, ‖(C.g y)⁻¹‖ ≤ H)
    (hp : ∀ x ∈ W ×ˢ enlarged C,
      ‖ψ x‖ ≤ 2 * ‖chartAction (C.g x.1)⁻¹ (residual C ι (x, 0))‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ E ∈ C.family, E ⊆ W ∧ ∀ y ∈ E, ∀ z ∈ enlarged C, ‖ψ (y, z)‖ ≤ ε := by
  obtain ⟨E,he,hes,hc⟩ := center_small C ι hi hw hs hH hg (half_pos hε)
  refine ⟨E,he,hes,fun y hy z hz ↦ ?_⟩
  exact (hp (y,z) ⟨hes hy,hz⟩).trans
    ((mul_le_mul_of_nonneg_left (hc y hy z hz) zero_le_two).trans_eq
      (mul_div_cancel₀ _ two_ne_zero))

/-- Lemma 3.13 (nri:glorder:dual, it:disk:angular, eq:disk:sides), the
residual depends only on |z| and vanishes at s=0 on the unit sphere. -/
theorem angular
    (hi : ∀ y ∈ C.U, ∀ z, ∀ u ∈ C.U, ι (y, z, u) = (y, C.a y, gradient C.a y, z, u))
    (hs : W ⊆ base C)
    (he : ∀ x ∈ W ×ˢ enlarged C, ∀ t ∈ closedUnit C,
      residual C ι (x, t) = 0 ↔ t = ψ x)
    (hmem : ∀ x ∈ W ×ˢ enlarged C, ψ x ∈ closedUnit C)
    {y} (hy : y ∈ W) {z} (hz : z ∈ enlarged C) :
    phi C ψ (y, z) = phi C ψ (y, ‖z‖ • C.e) ∧ (‖z‖ = 1 → phi C ψ (y, z) = y) := by
  have hn : ‖‖z‖ • C.e‖ = ‖z‖ := by
    rw [norm_smul,axis_norm,Real.norm_of_nonneg (norm_nonneg _),mul_one]
  have hz' : ‖z‖ • C.e ∈ enlarged C := by
    simpa only [enlarged,Metric.mem_ball,dist_zero_right,hn] using
      (show ‖z‖ < C.K + 2 from by simpa only [enlarged,Metric.mem_ball,dist_zero_right] using hz)
  have hx : (y,z) ∈ W ×ˢ enlarged C := ⟨hy,hz⟩
  have hx' : (y,‖z‖ • C.e) ∈ W ×ˢ enlarged C := ⟨hy,hz'⟩
  have hm := hmem _ hx
  have hq : ψ (y,z) ∈ displacements C := Metric.closedBall_subset_ball one_lt_two hm
  constructor
  · have hr := (he _ hx _ hm).mpr rfl
    have h₁ := equations C ι hi (p := ((y,z),ψ (y,z))) ⟨⟨hs hy,hz⟩,hq⟩
    have h₂ := equations C ι hi (p := ((y,‖z‖ • C.e),ψ (y,z))) ⟨⟨hs hy,hz'⟩,hq⟩
    have ht : residual C ι ((y,‖z‖ • C.e),ψ (y,z)) = 0 := by
      dsimp only at h₁ h₂
      rw [← hr,h₁.2,h₂.2,h₁.1,h₂.1,hn]
    exact congrArg (shift C y) ((he _ hx' _ hm).mp ht)
  · intro hn'
    have ht : residual C ι ((y,z),0) = 0 := by
      rw [center C ι hi (hs hy) hz,hn']
      simp
    have hzero := (he _ hx 0 (Metric.mem_closedBall_self zero_le_one)).mp ht
    simp only [phi,shift,← hzero,smul_zero,add_zero]

#print axioms axis_norm
#print axioms psi_small
#print axioms angular

end DefinableGradient.NormalChart.Foot
