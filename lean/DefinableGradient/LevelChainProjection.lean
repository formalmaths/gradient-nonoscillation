module

public import DefinableGradient.LevelChainDiff

/-! # Tangency of the chosen approximants -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.ChainRule
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Profile) {p : ℕ} {z : Point p} {u : Point p → Point C.k}

/-- Lemma 3.23 (lem:level-chain, eq:full-projection), on the sphere
differentiate the constant squared norm before applying Π. -/
theorem projected (hu : DifferentiableAt ℝ u z) (hk : ∀ᶠ x in 𝓝 z, u x ∈ C.K)
    (d : Point p) :
    (C.proj (u z))ᵀ = C.proj (u z) ∧
    toEuclideanLin (C.proj (u z)) (fderiv ℝ u z d) = fderiv ℝ u z d := by
  rcases C.projection with h | h
  · rw [h _ hk.self_of_nhds,transpose_one,Rotation.act_one]
    exact ⟨rfl,rfl⟩
  · have hconst : (fun x ↦ ‖u x‖ ^ 2) =ᶠ[𝓝 z] (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [hk] with x hx
      rw [(h _ hx).1,one_pow]
    have he := (hu.hasFDerivAt.norm_sq.congr_of_eventuallyEq hconst.symm).unique
      (hasFDerivAt_const (1 : ℝ) z)
    have hzero : ⟪u z,fderiv ℝ u z d⟫ = 0 := by
      have hh := DFunLike.congr_fun he d
      rw [two_smul] at hh
      change ⟪u z,fderiv ℝ u z d⟫ + ⟪u z,fderiv ℝ u z d⟫ = 0 at hh
      linarith
    rw [(h _ hk.self_of_nhds).2]
    constructor
    · rw [transpose_sub,transpose_one]
      congr 1
      ext i j
      exact mul_comm _ _
    · rw [map_sub,LinearMap.sub_apply,Rotation.act_one]
      change fderiv ℝ u z d - chartAction _ (fderiv ℝ u z d) = _
      rw [Foot.tensor_action,hzero,zero_smul,sub_zero]

/-- Lemma 3.23 (lem:level-chain, eq:level-approx-chain), the vertical
part of the derivative after inserting the tangent projection. -/
theorem vertical {y : Point C.m} (hd : (y, u z) ∈ C.DK) (hu : DifferentiableAt ℝ u z)
    (hk : ∀ᶠ x in 𝓝 z, u x ∈ C.K) (d : Point p) :
    ⟪gradient (fun v ↦ C.H (y, v)) (u z),fderiv ℝ u z d⟫ =
      C.a y * ⟪C.A (y, u z),fderiv ℝ u z d⟫ := by
  have h := (C.derivatives _ hd).2
  rw [C.restricted] at hd
  have ha := C.width.2.1 y hd.2.1
  obtain ⟨hs,hp⟩ := projected C hu hk d
  dsimp only at h
  rw [h,← real_inner_smul_left,smul_inv_smul₀ ha.ne',← DiskMetric.pair_transpose,hs,hp]

#print axioms projected
#print axioms vertical

end DefinableGradient.Levels.ChainRule
