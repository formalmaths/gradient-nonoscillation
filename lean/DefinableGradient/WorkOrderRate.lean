module

public import DefinableGradient.WorkOrderActive

/-! # Derivative of the energy label on an active band -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Reserve) {V W : Set (Point C.m)} {r : ℕ} {M : ℝ}
    {e f v : Fin r → Point C.m × ℝ → ℝ} {d : Fin r → ℝ → ℝ}
variable {s t x : ℝ} {γ : ℝ → Point C.m × Point C.k}
variable {α β : Point C.m → ℝ} {u : Point C.m × ℝ → ℝ}

/-- Theorem 3.32 (nri:tilted:order, eq:work-active).
Differentiate E=e(y,ξ) at an active time and use the band
chain identities and the symmetric projection fixing Z. -/
theorem active_identity {ξ : ℝ → ℝ} {σ : Point C.m × ℝ → Point C.k}
    (hγ : ProfileTrajectory C.DK C.Y C.Z W s t γ) (hx : x ∈ Ioo s t)
    (hz : γ x ∈ C.visits C.V)
    (hu : ContDiffOn ℝ 2 u (C.V ×ˢ Ioo 0 1)) (hξ : DifferentiableAt ℝ ξ x)
    (hi : ξ x ∈ Ioo 0 1) (he : ∀ᶠ z in 𝓝 x, C.H (γ z) = u ((γ z).1, ξ z))
    (hc : Chain C.toProfile u σ (γ x).1 (ξ x) (u ((γ x).1, ξ x))) :
    deriv (fun v ↦ u ((γ x).1, v)) (ξ x) * deriv ξ x =
      -C.Q (γ x) - C.a (γ x).1 * ⟪C.Astar ((γ x).1, C.H (γ x)),
        fderiv ℝ (fun y ↦ σ (y, ξ x)) (γ x).1 (C.Y (γ x))⟫ := by
  obtain ⟨hy,_,hH⟩ := velocities C hγ hx
  have hs := (WorkSquare.actual C hz rfl).2.1
  have hd := (hu.contDiffAt ((C.mem.2.prod isOpen_Ioo).mem_nhds
    (show ((γ x).1,ξ x) ∈ _ from ⟨hs,hi⟩))).differentiableAt (by norm_num)
  have hcomp := hd.hasFDerivAt.comp_hasDerivAt x (hy.prodMk hξ.hasDerivAt)
  have hdh := hH.unique (hcomp.congr_of_eventuallyEq he)
  have hdir : (C.Y (γ x), deriv ξ x) =
      (C.Y (γ x), (0 : ℝ)) + deriv ξ x • ((0 : Point C.m), (1 : ℝ)) := by
    simp
  rw [hdir,map_add,map_smul,EnergyBands.at_fixed hd,EnergyBands.vertical hd,
    smul_eq_mul,mul_comm (deriv ξ x)] at hdh
  have h₀ := he.self_of_nhds
  rw [h₀,← StrictBarrier.identity C hz h₀ hc]
  exact eq_sub_of_add_eq' hdh.symm

#print axioms active_identity

end DefinableGradient.Levels.WorkOrder
