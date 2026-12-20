module

public import DefinableGradient.PolarHeightFlat
public import DefinableGradient.SliceLimit

/-! # Nondegeneracy of the limiting transverse action -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Height
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open FrameRows ExteriorOrder

variable (C : Excursions.Data) {t : ℝ} {y : Point C.m}

open FrameCalc FrameSmooth
variable {Ξ : Mat C.k} {S : Matrix (Fin C.k) (Fin C.m) ℝ}

/-- Theorem 4.8 (nri:polar). The vertical embedding ι is an isometry
on a nonempty orthonormal basis. -/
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


/-- Theorem 4.8 (nri:polar). Use the left inverse before passing
to the limit in the lower bound for Ξ. -/
theorem lower_at (hy : y ∈ C.U) (u : Point C.k) :
    ‖u‖ ≤ C.H * ‖C.M (C.P y)‖ * ‖toEuclideanLin (transverse C y) u‖ := by
  let A := (C.N y)ᵀ * C.M (C.P y) * inclusion C
  have hA : ‖A‖ ≤ C.H * ‖C.M (C.P y)‖ := by
    have hn : ‖(C.N y)ᵀ‖ ≤ C.H := by
      rw [← conjTranspose_eq_transpose_of_trivial,l2_opNorm_conjTranspose]
      exact frame_bound C hy
    refine (l2_opNorm_mul _ _).trans ?_
    rw [norm_inclusion,mul_one]
    exact (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  have he : toEuclideanLin A (toEuclideanLin (transverse C y) u) = u := by
    rw [← rectangular_action,show A * transverse C y = 1 from (left_inverse C hy).2,
      Rotation.act_one]
  calc
    _ = ‖toEuclideanLin A (toEuclideanLin (transverse C y) u)‖ := congrArg norm he.symm
    _ ≤ ‖A‖ * _ := l2_opNorm_mulVec A (toEuclideanLin (transverse C y) u).ofLp
    _ ≤ _ := mul_le_mul_of_nonneg_right hA (norm_nonneg _)

/-- Theorem 4.8 (nri:polar), following eq:polar-flat. Continuity of M
at zero and uniform flatness at B give the asserted lower bound. -/
theorem lower_limit (hf : ∀ τ : ℝ, 0 < τ → ∃ B ∈ C.exterior, B ⊆ C.positiveTimes ∧
      ∀ t ∈ B, ∀ y : Point C.m, ‖y - C.B t‖ ≤ C.H * C.ρ t →
        y ∈ C.U ∧ ‖transverse C y - Ξ‖ + ‖jacobian C.h y - S‖ < τ)
    (u : Point C.k) : ‖u‖ ≤ C.H * ‖C.M 0‖ * ‖toEuclideanLin Ξ u‖ := by
  have ht := (exterior_original C).1.1
  have hn : (SliceLimit.along ht).NeBot := by
    rw [Filter.neBot_iff]
    intro hbot
    have he : (∅ : Set ℝ) ∈ SliceLimit.along ht := by rw [hbot]; simp
    exact ht.proper (by simpa using (show C.J ∩ ∅ ∈ C.exterior from he))
  have hp := SliceLimit.limit ht (show HasLimit C.exterior C.𝓙 (C.P ∘ C.B) 0 from
    fun _ h ↦ C.inclusion (C.limit _ h))
  have hm := (C.flow.continuousM.continuousAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self C.flow.hε.1))).tendsto.comp hp
  have hv : Tendsto (fun b ↦ transverse C (C.B b)) (SliceLimit.along ht) (𝓝 Ξ) := by
    apply Metric.tendsto_nhds.mpr
    intro τ hτ
    obtain ⟨B,hB,hs,h⟩ := hf τ hτ
    filter_upwards [SliceLimit.late ht hB] with t ht'
    have hr : 0 < C.ρ t := (hs ht').2
    have hle := (h t ht' (C.B t) (by rw [sub_self,norm_zero]
                                     exact mul_nonneg (zero_le_one.trans C.bounds.1) hr.le)).2
    rw [dist_eq_norm]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans_lt hle
  have hc : Continuous (fun A : Mat C.k ↦ toEuclideanLin A u) :=
    (LinearMap.continuous_of_finiteDimensional
      ((LinearMap.applyₗ (R := ℝ) u).comp toEuclideanLin.toLinearMap))
  apply ge_of_tendsto (((tendsto_const_nhds (x := C.H)).mul hm.norm).mul
    ((hc.tendsto Ξ).comp hv).norm)
  filter_upwards [SliceLimit.late ht (exterior_original C).1.2.2.1] with b hb
  exact lower_at C (C.tube.1 (C.coords b hb.1).1).1 u

#print axioms norm_inclusion
#print axioms lower_at
#print axioms lower_limit

end DefinableGradient.Polar.Height
