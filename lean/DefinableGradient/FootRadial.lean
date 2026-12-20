module

public import DefinableGradient.FootFixedWidth

/-! # The derivative of the radial ratio -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ψ : Point C.m × Point C.k → Point C.m)

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:ratio), the radial ratio
appearing in the comparison with the unit boundary. -/
def radial (y : Point C.m) (R : ℝ) := C.a y * R * (C.a (phi C ψ (y, R • C.e)))⁻¹

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:ratio). The closed radial
interval is inside the open enlarged disk. -/
theorem axis_mem {R} (hR : R ∈ Icc (0 : ℝ) (C.K + 1)) : R • C.e ∈ enlarged C := by
  rw [enlarged,Metric.mem_ball,dist_zero_right,norm_smul,axis_norm,Real.norm_of_nonneg hR.1,mul_one]
  linarith [hR.2]

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:ratio), the exact chain
and quotient rules along the radial ray, including both endpoints. -/
theorem radial_derivative {y : Point C.m} {R : ℝ} {u} (hu : u ∈ C.U)
    (he : u = phi C ψ (y, R • C.e))
    (hp : DifferentiableAt ℝ (phi C ψ) (y, R • C.e)) :
    HasDerivAt (radial C ψ y)
      (C.a y * (C.a u)⁻¹ - C.a y * R * (C.a u ^ 2)⁻¹ *
        fderiv ℝ C.a u (fderiv ℝ (fun z ↦ phi C ψ (y, z)) (R • C.e) C.e)) R := by
  subst u
  have hr : HasDerivAt (fun r : ℝ ↦ r • C.e) C.e R := by
    simpa only [one_smul] using (hasDerivAt_id' R).smul_const C.e
  have hd : DifferentiableAt ℝ (fun z ↦ phi C ψ (y,z)) (R • C.e) :=
    hp.comp (f := fun z ↦ (y,z)) _ ((differentiableAt_const y).prodMk differentiableAt_id)
  have h₁ := hd.hasFDerivAt.comp_hasDerivAt R hr
  have ha := (C.width.1.contDiffAt (C.base.1.mem_nhds hu)).differentiableAt (by norm_num)
  have h₂ := ha.hasFDerivAt.comp_hasDerivAt R h₁
  have h₃ := ((hasDerivAt_id' R).const_mul (C.a y)).mul (h₂.inv (C.width.2.1 _ hu).ne')
  refine h₃.congr_deriv ?_
  simp only [Pi.inv_apply,Function.comp_apply,div_eq_mul_inv]
  ring

#print axioms axis_mem
#print axioms radial_derivative

end DefinableGradient.NormalChart.Foot
