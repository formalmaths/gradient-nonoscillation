module

public import DefinableGradient.JetSmooth

/-! # Last argument of the jet equation -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.ProfileJet
open Matrix OMinimal Formula Minimum WithLp

variable (C : Disk)

/-- Lemma 3.15 (lem:disk-jet, eq:disk:parameter-row). Dᵤ𝓡 is the
last block of the derivative on the full open domain. -/
theorem last_apply {ν} (hν : ν ∈ C.𝓥) (v : Point C.m) :
    toEuclideanLin (C.Du ν) v = fderiv ℝ C.𝓡 ν (0, 0, 0, 0, v) := by
  rcases ν with ⟨y,r,p,z,u⟩
  have h := ((regular C).1.contDiffAt ((open_parameters C).mem_nhds hν)).differentiableAt
    (by norm_num)
  have he := h.hasFDerivAt.comp u ((hasFDerivAt_const (𝕜 := ℝ) y u).prodMk
    ((hasFDerivAt_const (𝕜 := ℝ) r u).prodMk
      ((hasFDerivAt_const (𝕜 := ℝ) p u).prodMk
      ((hasFDerivAt_const (𝕜 := ℝ) z u).prodMk (hasFDerivAt_id (𝕜 := ℝ) u)))))
  rw [Disk.Du,jacobian,LinearEquiv.apply_symm_apply]
  exact DFunLike.congr_fun he.fderiv v

#print axioms last_apply

end DefinableGradient.NormalChart.ProfileJet
