module

public import DefinableGradient.JetLiftDerivative

/-! # Implicit differentiation of the parameter branch -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.ProfileJet
open Matrix OMinimal Formula Minimum WithLp

variable (C : Anchored)
variable {w : Point C.m × Point C.k}

/-- Lemma 3.15(iv) (lem:disk-jet). Differentiate
𝓡 ∘ ξ = 0 and separate the last block from the four parameter directions. -/
theorem implicit_identity (hw : w ∈ C.W ×ˢ C.D)
    {S : Mat C.m} (hS : S = jacobian (gradient C.a) w.1) (c : Point C.m) (Z : Point C.k) :
    let ν := C.ξ w
    toEuclideanLin (C.Du ν) (fderiv ℝ C.b w (c, Z)) =
      -fderiv ℝ C.𝓡 ν (c, ⟪ν.2.2.1,c⟫, toEuclideanLin S c, Z, 0) := by
  intro ν
  have hn := (lift_regular C).1.mem_nhds hw
  have hv := C.lift.1 hw
  have hr := ((regular C.toDisk).1.contDiffAt
    ((open_parameters C.toDisk).mem_nhds hv)).differentiableAt (by norm_num)
  have hx := ((lift_regular C).2.contDiffAt hn).differentiableAt (by norm_num)
  have h₁ : C.𝓡 ∘ C.ξ =ᶠ[𝓝 w] fun _ ↦ 0 := by
    filter_upwards [hn] with x h using (lift_data C h).2.1
  have h₂ := (hr.hasFDerivAt.comp w hx.hasFDerivAt).unique
    ((hasFDerivAt_const (𝕜 := ℝ) (0 : Point C.m) w).congr_of_eventuallyEq h₁)
  have h₃ : fderiv ℝ C.𝓡 ν (fderiv ℝ C.ξ w (c,Z)) = 0 := DFunLike.congr_fun h₂ (c,Z)
  rw [lift_derivative C hw hS c Z] at h₃
  rw [last_apply C.toDisk hv,eq_neg_iff_add_eq_zero,← map_add]
  simpa only [Prod.mk_add_mk,zero_add,add_zero] using h₃

/-- Lemma 3.15(iv) (lem:disk-jet, eq:disk:parameter-row).
Multiply by the inverse to identify Dξ with Q on all directions. -/
theorem row_identity (hw : w ∈ C.W ×ˢ C.D)
    {S : Mat C.m} (hS : S = jacobian (gradient C.a) w.1) (c : Point C.m) (Z : Point C.k) :
    fderiv ℝ C.ξ w (c, Z) = C.row (C.ξ w) S c Z := by
  have hd := (C.branch _ hw.1 _ hw.2).1
  have he := implicit_identity C hw hS c Z
  dsimp only at he
  rw [lift_derivative C hw hS c Z,Disk.row]
  dsimp only
  rw [← map_neg,← he,← rectangular_action,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
    Rotation.act_one]

#print axioms implicit_identity
#print axioms row_identity

end DefinableGradient.NormalChart.ProfileJet
