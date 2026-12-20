module

public import DefinableGradient.DiskMetricRemainder

/-! # Orthogonality on the anchored branch -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored) {y : Point C.m} {z : Point C.k}

/-- Lemma 3.16 (lem:disk-metric, eq:disk:orthogonal), residual and
energy equations on the prescribed branch. -/
theorem branch (hy : y ∈ C.W) (hz : z ∈ C.D) :
    toEuclideanLin (jacobian C.P y)ᵀ (toEuclideanLin (C.M (C.P y)) (w C (y,z))) =
        gamma C (y,z) • gradient C.a y ∧
    gamma C (y,z) = (2 : ℝ)⁻¹ * (1 - ‖z‖ ^ 2 -
      ⟪w C (y,z),toEuclideanLin (C.M (C.P y)) (w C (y,z))⟫) := by
  have hx : (y,z) ∈ C.W ×ˢ C.D := ⟨hy,hz⟩
  have hv := C.lift.1 hx
  have hr := (ProfileJet.lift_data C hx).2.1
  have he := (C.lift.2.2 y hy z hz).1
  rw [he] at hv hr
  obtain ⟨_,hg,h⟩ := C.jet _ _ _ _ _ hv
  rw [C.frozen (C.baseW.1.1 hy)] at hg h
  rw [hr,rectangular_action] at h
  simp only [w,gamma,Function.comp_apply,he]
  exact ⟨sub_eq_zero.mp h.symm,hg⟩

/-- Lemma 3.16 (lem:disk-metric, eq:disk:orthogonal), vᵀ𝒜v. -/
theorem energy (hy : y ∈ C.W) (hz : z ∈ C.D) :
    ⟪v C (y,z),toEuclideanLin (A C y) (v C (y,z))⟫ = 1 - 2 * gamma C (y,z) := by
  rw [v,A,diagonal,Rotation.act_one,Barrier.inner_concat,real_inner_self_eq_norm_sq,
    (branch C hy hz).2]
  ring

/-- Lemma 3.16 (lem:disk-metric, eq:disk:orthogonal), 𝒬 acts by
the padded graph derivative plus v times the width derivative. -/
theorem Q_apply (c : Point C.m) :
    toEuclideanLin (Q C y z) c = concatenate (toEuclideanLin (jacobian C.P y) c)
      (0 : Point C.k) + ⟪gradient C.a y,c⟫ • v C (y,z) := by
  rw [Q,map_add,LinearMap.add_apply,pad]
  exact congrArg (_ + ·) (Foot.tensor_action _ _ _)

/-- Lemma 3.16 (lem:disk-metric, eq:disk:orthogonal), the mixed term
with the padded graph derivative. -/
theorem cross (hy : y ∈ C.W) (hz : z ∈ C.D) (c : Point C.m) :
    ⟪toEuclideanLin (jacobian C.P y) c,toEuclideanLin (C.M (C.P y)) (w C (y,z))⟫ =
      gamma C (y,z) * ⟪gradient C.a y,c⟫ := by
  rw [← pair_transpose,(branch C hy hz).1,real_inner_smul_right,real_inner_comm]

#print axioms branch
#print axioms energy
#print axioms Q_apply
#print axioms cross

end DefinableGradient.NormalChart.DiskMetric
