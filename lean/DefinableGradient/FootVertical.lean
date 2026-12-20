module

public import DefinableGradient.FootJacobian

/-! # The derivative with respect to the disk variable -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ι : Point C.m × Point C.k × Point C.m → Jet C.m C.k)
variable {y s : Point C.m} {z : Point C.k}

/-- Lemma 3.13 (nri:glorder:dual), the z derivative in the step directly
after eq:disk:partial. The chord is constant in z. -/
theorem partial_disk
    (hi : ∀ y ∈ C.U, ∀ z, ∀ u ∈ C.U, ι (y, z, u) = (y, C.a y, gradient C.a y, z, u))
    (hy : y ∈ base C) (hz : z ∈ enlarged C) (hs : s ∈ closedUnit C) :
    HasFDerivAt (fun r ↦ residual C ι ((y, r), s))
      (chartAction (vecMulVec (gradient C.a y).ofLp z.ofLp)) z := by
  have hs' : s ∈ displacements C := Metric.closedBall_subset_ball one_lt_two hs
  let w := (C.a y)⁻¹ • (C.P (shift C y s) - C.P y)
  let v := chartAction (C.M (C.P y)) w
  let p := chartAction (jacobian C.P y)ᵀ v
  have hn := ((hasFDerivAt_id (𝕜 := ℝ) z).norm_sq.const_sub 1).sub_const ⟪w, v⟫
  have hh := (((hn.const_mul (2 : ℝ)⁻¹).smul_const (gradient C.a y)).const_sub p)
  refine (hh.congr_of_eventuallyEq (f₁ := fun r ↦ residual C ι ((y, r), s)) ?_).congr_fderiv ?_
  · filter_upwards [Metric.isOpen_ball.mem_nhds hz] with r hr
    have h := equations C ι hi (p := ((y,r),s)) ⟨⟨hy,hr⟩,hs'⟩
    dsimp only at h
    rw [h.2,h.1]
    rfl
  · ext1 b
    rw [tensor_action]
    change -(((2 : ℝ)⁻¹ * -(2 • ⟪z, b⟫)) • gradient C.a y) = _
    rw [← neg_smul,two_smul,show ∀ t : ℝ, -((2 : ℝ)⁻¹ * -(t + t)) = t from fun t ↦ by ring]

#print axioms partial_disk

end DefinableGradient.NormalChart.Foot
