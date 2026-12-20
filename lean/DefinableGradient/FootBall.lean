module

public import DefinableGradient.FootContraction

/-! # The contraction on the closed displacement ball -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable {m : ℕ} {f : Point m → Point m} {g : Mat m}

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:contract-ball), the map
𝔗 in the displacement variable for fixed base and disk coordinates. -/
def iterate (g : Mat m) (f : Point m → Point m) (s : Point m) :=
  s - chartAction g⁻¹ (f s)

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:contract-ball), the matrix
estimate is the operator norm estimate on the derivative of 𝔗. -/
theorem iterate_deriv {s} (hf : DifferentiableAt ℝ f s) :
    HasFDerivAt (iterate g f) (chartAction (1 - g⁻¹ * jacobian f s)) s := by
  have hd := (hasFDerivAt_id s).sub ((chartAction g⁻¹).hasFDerivAt.comp s hf.hasFDerivAt)
  refine hd.congr_fderiv ?_
  ext1 x
  change x - toEuclideanLin g⁻¹ (fderiv ℝ f s x) = toEuclideanLin (1 - g⁻¹ * jacobian f s) x
  rw [map_sub,LinearMap.sub_apply,Rotation.act_one,rectangular_action,
    jacobian,LinearEquiv.apply_symm_apply]
  rfl

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:contract-ball), apply the
mean value theorem on the closed displacement ball. -/
theorem contract_ball
    (hf : ∀ s ∈ Metric.closedBall (0 : Point m) 1, DifferentiableAt ℝ f s)
    (h₀ : ‖chartAction g⁻¹ (f 0)‖ ≤ 1 / 4)
    (hJ : ∀ s ∈ Metric.closedBall (0 : Point m) 1, ‖1 - g⁻¹ * jacobian f s‖ ≤ 1 / 2) :
    (∀ s ∈ Metric.closedBall (0 : Point m) 1, ∀ t ∈ Metric.closedBall (0 : Point m) 1,
       ‖iterate g f s - iterate g f t‖ ≤ ‖s - t‖ / 2) ∧
    ∀ s ∈ Metric.closedBall (0 : Point m) 1,
       ‖iterate g f s‖ ≤ 1 / 4 + ‖s‖ / 2 ∧ 1 / 4 + ‖s‖ / 2 < 1 := by
  have hd (s) (hs : s ∈ Metric.closedBall (0 : Point m) 1) :=
    iterate_deriv (g := g) (hf s hs)
  have hb (s) (hs : s ∈ Metric.closedBall (0 : Point m) 1) :
      ‖fderiv ℝ (iterate g f) s‖ ≤ 1 / 2 := by
    rw [(hd s hs).fderiv]
    have h := hJ s hs
    rw [l2_opNorm_def] at h
    exact h
  have hl (s) (hs : s ∈ Metric.closedBall (0 : Point m) 1)
      (t) (ht : t ∈ Metric.closedBall (0 : Point m) 1) :
      ‖iterate g f s - iterate g f t‖ ≤ ‖s - t‖ / 2 := by
    exact ((convex_closedBall (0 : Point m) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx ↦ (hd x hx).differentiableAt) hb ht hs).trans_eq (by ring)
  refine ⟨hl,?_⟩
  intro s hs
  have he := hl s hs 0 (Metric.mem_closedBall_self zero_le_one)
  rw [sub_zero] at he
  have h₁ : ‖iterate g f 0‖ ≤ 1 / 4 := by rwa [iterate,zero_sub,norm_neg]
  rw [Metric.mem_closedBall,dist_zero_right] at hs
  exact ⟨by linarith [norm_le_norm_sub_add (iterate g f s) (iterate g f 0)],by linarith⟩

#print axioms iterate_deriv
#print axioms contract_ball

end DefinableGradient.NormalChart.Foot
