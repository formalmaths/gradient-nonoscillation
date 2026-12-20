module

public import DefinableGradient.FootNeumann

/-! # Implicit regularity from uniqueness on the unit ball -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:solution), the local implicit
function has values in the open unit ball near the chosen point. Uniqueness
on the closed ball identifies it with ψ without assuming continuity of ψ. -/
theorem implicit_at {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {m : ℕ} {U : Set X} {f : X × Point m → Point m} {ψ : X → Point m} {x : X}
    (hx : U ∈ 𝓝 x) (hc : ContDiffAt ℝ 2 f (x, ψ x))
    (he : ∀ y ∈ U, ∀ t ∈ Metric.closedBall (0 : Point m) 1, f (y, t) = 0 ↔ t = ψ y)
    (hp : ‖ψ x‖ ≤ 1 / 2) (hd : (jacobian (fun t ↦ f (x, t)) (ψ x)).det ≠ 0) :
    ContDiffAt ℝ 2 ψ x := by
  have h₂ : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hj : HasFDerivAt (fun t ↦ (x,t)) (ContinuousLinearMap.inr ℝ X (Point m)) (ψ x) :=
    (hasFDerivAt_const x (ψ x)).prodMk (hasFDerivAt_id (ψ x))
  have hv : ((fderiv ℝ f (x, ψ x)).comp (ContinuousLinearMap.inr ℝ X (Point m))).IsInvertible := by
    rw [← ((hc.differentiableAt h₂).hasFDerivAt.comp (ψ x) hj).fderiv]
    exact invertible hd
  let ϕ := hc.implicitFunction h₂ hv
  have hϕ : ContDiffAt ℝ 2 ϕ x := hc.contDiffAt_implicitFunction h₂ hv
  have h₀ : ϕ x = ψ x := hc.implicitFunction_apply_self h₂ hv
  have hb : ϕ x ∈ Metric.ball (0 : Point m) 1 := by
    rw [h₀,Metric.mem_ball,dist_zero_right]
    linarith
  have hfx : f (x, ψ x) = 0 := (he x (mem_of_mem_nhds hx) (ψ x)
    (h₀ ▸ Metric.ball_subset_closedBall hb)).mpr rfl
  have h₁ : ∀ᶠ y in 𝓝 x, f (y, ϕ y) = f (x, ψ x) :=
    hc.eventually_apply_implicitFunction h₂ hv
  refine hϕ.congr_of_eventuallyEq ?_
  filter_upwards [hx,h₁,hϕ.continuousAt (Metric.isOpen_ball.mem_nhds hb)] with y hy hy' hy''
  exact ((he y hy _ (Metric.ball_subset_closedBall hy'')).mp (hy'.trans hfx)).symm

#print axioms implicit_at

end DefinableGradient.NormalChart.Foot
