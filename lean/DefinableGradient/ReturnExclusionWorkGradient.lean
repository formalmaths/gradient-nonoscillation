module

public import DefinableGradient.ReturnExclusionWorkCoordinates

/-! # The radial derivative and the base gradient of the work test -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Return

variable {m : ℕ} {z : Point m × ℝ} {F : Point (m + 1) × ℝ → ℝ}
    {f : Point (m + 1) → ℝ} {s : ℝ}

/-- Proposition 6.8 (prop:return, eq:return-pay and eq:return-work-rows).
The evaluation of a derivative in the ordered base and scalar slots. -/
theorem work_fderiv (hd : DifferentiableAt ℝ f (Cap.pair z)) (v : Point m × ℝ) :
    fderiv ℝ (f ∘ Cap.pair) z v = fderiv ℝ f (Cap.pair z) (Cap.pair v) := by
  let e := (Cover.patchSplit m).symm
  exact DFunLike.congr_fun (hd.hasFDerivAt.comp z e.hasFDerivAt).fderiv v

/-- Proposition 6.8 (prop:return, eq:return-rows). Identify the gradient
of Lemma 6.5 with the Euclidean gradient of the band in packed
coordinates by evaluating both on an arbitrary vector. -/
theorem work_gradient (hd : DifferentiableAt ℝ (fun y ↦ F (y, s)) (Cap.pair z)) :
    heightGradient (fun x ↦ F (Cap.pair x.1,x.2)) z s =
      gradient (fun y ↦ F (y, s)) (Cap.pair z) := by
  let e := (Cover.patchSplit m).symm
  let f := fun y ↦ F (y, s)
  have h : DifferentiableAt ℝ (f ∘ Cap.pair) z := hd.comp z e.differentiableAt
  apply ext_inner_left ℝ
  intro v
  obtain ⟨x,rfl⟩ := e.surjective v
  have he := (DiskRows.split_derivative h x).symm.trans (work_fderiv hd x)
  change ⟪Cap.pair x,heightGradient _ z s⟫ = ⟪Cap.pair x,gradient f (Cap.pair z)⟫
  rw [real_inner_comm (gradient _ _) _,inner_gradient_left,← he]
  unfold Cap.pair heightGradient
  rw [Barrier.inner_concat]
  congr 1
  simp [PiLp.inner_apply,singletonCoord,f,mul_comm]

/-- Proposition 6.8 (prop:return, eq:return-work-rows). The chain
rule identifies the tested radial derivative on the same ζ curve. -/
theorem work_radial {k : ℝ → Point m × ℝ} {R : ℝ}
    (hd : DifferentiableAt ℝ f (Cap.pair z)) (hk : DifferentiableAt ℝ k R) :
    fderiv ℝ (f ∘ Cap.pair) z (deriv k R) =
      fderiv ℝ f (Cap.pair z) (deriv (Cap.pair ∘ k) R) := by
  let e := (Cover.patchSplit m).symm
  have h : deriv (Cap.pair ∘ k) R = Cap.pair (deriv k R) :=
    (e.hasFDerivAt.comp_hasDerivAt R hk.hasDerivAt).deriv
  rw [h,work_fderiv hd]

#print axioms work_fderiv
#print axioms work_gradient
#print axioms work_radial


end DefinableGradient.Polar.Exclusion
