module

public import DefinableGradient.FootBlocks

/-! # Jacobian of the two triangular maps -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ψ : Point C.m × Point C.k → Point C.m)

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:jacobian). The chain rule
for the two triangular maps (y,z) ↦ (y,a(y)z) ↦ (l(y,a(y)z),a(y)z). -/
theorem factors {y} (hy : y ∈ C.U) {z : Point C.k}
    (hl : DifferentiableAt ℝ (ell C ψ) (y, C.a y • z)) :
    LinearMap.det (fderiv ℝ (theta C ψ) (y, z)).toLinearMap =
      C.a y ^ C.k.val * LinearMap.det
        (fderiv ℝ (fun x ↦ ell C ψ (x, C.a y • z)) y).toLinearMap := by
  let X := ContinuousLinearMap.fst ℝ (Point C.m) (Point C.k)
  let Z := ContinuousLinearMap.snd ℝ (Point C.m) (Point C.k)
  let v := C.a y • z
  let A := fderiv ℝ (fun x ↦ ell C ψ (x,v)) y
  let B := fderiv ℝ (ell C ψ) (y,v)
  let D := fderiv ℝ C.a y
  let L := X.prod (C.a y • Z + (D.comp X).smulRight z)
  let U := B.prod Z
  have ha := (C.width.1.contDiffAt (C.base.1.mem_nhds hy)).differentiableAt (by norm_num)
  have h₁ : HasFDerivAt (fun p ↦ (p.1,C.a p.1 • p.2)) L (y,z) :=
    X.hasFDerivAt.prodMk ((ha.hasFDerivAt.comp (y,z) X.hasFDerivAt).smul Z.hasFDerivAt)
  have h₂ : HasFDerivAt (fun p ↦ (ell C ψ p,p.2)) U (y,v) :=
    hl.hasFDerivAt.prodMk Z.hasFDerivAt
  have h₃ : HasFDerivAt (theta C ψ) (U.comp L) (y,z) := by
    refine (h₂.comp (y,z) h₁).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst (p := (y,z)) (C.base.1.mem_nhds hy)] with p hp
    exact Prod.ext (ell_scale C ψ hp p.2).symm rfl
  have hL : LinearMap.det L.toLinearMap = C.a y ^ C.k.val := by
    rw [block_det L (ContinuousLinearMap.id ℝ _)
      (C.a y • ContinuousLinearMap.id ℝ _) (fun _ ↦ rfl) ?_ (Or.inr fun _ ↦ rfl)]
    · change LinearMap.det (LinearMap.id : Point C.m →ₗ[ℝ] Point C.m) *
        LinearMap.det (C.a y • (LinearMap.id : Point C.k →ₗ[ℝ] Point C.k)) = _
      rw [LinearMap.det_smul,LinearMap.det_id,LinearMap.det_id,one_mul,mul_one]
      simp [Point]
    · intro b
      change C.a y • b + D 0 • z = C.a y • b
      rw [map_zero,zero_smul,add_zero]
  have hU : LinearMap.det U.toLinearMap = LinearMap.det A.toLinearMap := by
    have he := hl.hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk (hasFDerivAt_const v y))
    have hu (u : Point C.m) : (U (u,0)).1 = A u := (DFunLike.congr_fun he.fderiv u).symm
    rw [block_det U A (ContinuousLinearMap.id ℝ _) hu (fun _ ↦ rfl) (Or.inl fun _ ↦ rfl)]
    change LinearMap.det A.toLinearMap *
      LinearMap.det (LinearMap.id : Point C.k →ₗ[ℝ] Point C.k) = _
    rw [LinearMap.det_id,mul_one]
  rw [h₃.fderiv]
  change LinearMap.det (U.toLinearMap.comp L.toLinearMap) = _
  rw [LinearMap.det_comp,hL,hU,mul_comm]

#print axioms factors

end DefinableGradient.NormalChart.Foot
