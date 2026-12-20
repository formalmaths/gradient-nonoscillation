module

public import DefinableGradient.FootReserve

/-! # Uniqueness and nonsingularity of the physical foot -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ι : Point C.m × Point C.k × Point C.m → Jet C.m C.k)

variable {ψ : Point C.m × Point C.k → Point C.m} {y : Point C.m} {z : Point C.k}

/-- Lemma 3.13 (nri:glorder:dual). Undo the displacement
rescaling and transfer nonsingularity through eq:disk:jac. -/
theorem unique_foot
    (hi : ∀ y ∈ C.U, ∀ z, ∀ u ∈ C.U, ι (y, z, u) = (y, C.a y, gradient C.a y, z, u))
    (hy : y ∈ base C) (hz : z ∈ C.D)
    (he : ∀ s ∈ closedUnit C, residual C ι ((y, z), s) = 0 ↔ s = ψ (y, z))
    (hp : ‖ψ (y, z)‖ ≤ 1 / 2)
    (hd : (jacobian (fun s ↦ residual C ι ((y, z), s)) (ψ (y, z))).det ≠ 0) :
    {u ∈ C.U | ‖u - y‖ < C.a y ∧ C.𝓡 (ι (y, z, u)) = 0} = {phi C ψ (y, z)} ∧
      (C.Du (ι (y, z, phi C ψ (y, z)))).det ≠ 0 := by
  have ha := C.width.2.1 _ hy.1
  have hs : ψ (y,z) ∈ closedUnit C := by
    rw [closedUnit,Metric.mem_closedBall,dist_zero_right]
    exact hp.trans (by norm_num)
  have hs' : ψ (y,z) ∈ displacements C := Metric.closedBall_subset_ball one_lt_two hs
  constructor
  · ext u
    rw [mem_ofPred_eq,mem_singleton_iff]
    constructor
    · rintro ⟨_,hu,h⟩
      let s := (C.a y)⁻¹ • (u - y)
      have h₀ : s ∈ closedUnit C := by
        rw [closedUnit,Metric.mem_closedBall,dist_zero_right]
        unfold s
        rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha).le,inv_mul_le_iff₀ ha,mul_one]
        exact hu.le
      have h₁ : shift C y s = u := by
        unfold s
        rw [shift,smul_inv_smul₀ ha.ne',add_sub_cancel]
      have h₂ : residual C ι ((y,z),s) = 0 := by
        change C.𝓡 (ι (y,z,shift C y s)) = 0
        rwa [h₁]
      change u = shift C y (ψ (y,z))
      rw [← (he s h₀).mp h₂,h₁]
    · rintro rfl
      refine ⟨(domain C).2.2 _ hy _ hs',?_,(he _ hs).mpr rfl⟩
      simp only [phi,shift,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ha.le]
      exact mul_lt_of_lt_one_right ha (hp.trans_lt (by norm_num))
  · have hJ := (jac C ι hi hy (disk_subset C hz) hs).1
    rw [hJ,Matrix.det_smul] at hd
    exact (mul_ne_zero_iff.mp hd).2

#print axioms unique_foot

end DefinableGradient.NormalChart.Foot
