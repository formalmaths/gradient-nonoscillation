module

public import DefinableGradient.DiskRowsBoth

/-! # Restriction of the lift to the radial axis -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskRows
open Matrix OMinimal Formula Minimum DiskMetric

variable (C : Anchored) {y : Point C.m} {R : ℝ}

/-- Lemma 3.17 (lem:disk-rows, eq:disk:radial-pull), the transpose of
i in product coordinates, given by the Euclidean scalar product. -/
def projectAxis : Point C.m × Point C.k →L[ℝ] Point C.m × ℝ :=
  (ContinuousLinearMap.fst ℝ _ _).prod ((innerSL ℝ C.e).comp (ContinuousLinearMap.snd ℝ _ _))

/-- Lemma 3.17 (lem:disk-rows, eq:disk:radial-pull), iᵀ i = Id. -/
theorem project_include (x : Point C.m × ℝ) : projectAxis C (includeAxis C x) = x := by
  refine Prod.ext rfl ?_
  change ⟪C.e,x.2 • C.e⟫ = x.2
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,Foot.axis_norm C.toDisk]
  ring

/-- Lemma 3.17 (lem:disk-rows, eq:disk:radial-pull), both signs
of the radius are allowed. -/
theorem in_disk (hR : R ∈ C.I) : R • C.e ∈ C.D := by
  rw [C.interval,mem_Ioo] at hR
  rw [C.disk,Metric.mem_ball,dist_zero_right,norm_smul,Foot.axis_norm C.toDisk,
    mul_one,Real.norm_eq_abs,abs_lt]
  exact ⟨by linarith [hR.1],hR.2⟩

/-- Lemma 3.17 (lem:disk-rows, eq:disk:radial-pull), differentiate
θ ∘ i = i ∘ ζ, first recovering ζ as iᵀ ∘ θ ∘ i. -/
theorem radial_lift (hy : y ∈ C.W) (hR : R ∈ C.I) :
    DifferentiableAt ℝ C.ζ (y, R) ∧ ∀ x : Point C.m × ℝ,
    fderiv ℝ C.θ (y, R • C.e) (includeAxis C x) =
      includeAxis C (fderiv ℝ C.ζ (y, R) x) := by
  have hi : IsOpen C.I := C.interval.symm ▸ isOpen_Ioo
  have hn : C.W ×ˢ C.I ∈ 𝓝 (y,R) := (C.baseW.2.prod hi).mem_nhds ⟨hy,hR⟩
  have he : (includeAxis C ∘ C.ζ) =ᶠ[𝓝 (y,R)] (C.θ ∘ includeAxis C) := by
    filter_upwards [hn] with ⟨u,r⟩ hu
    change includeAxis C (C.ζ (u,r)) = C.θ (u,r • C.e)
    rw [C.radial.2 u hu.1 r hu.2,(C.lift.2.2 u hu.1 _ (in_disk C hu.2)).2]
    exact Prod.ext rfl (mul_smul _ _ _)
  have ht := (theta_derivative C hy (in_disk C hR)).1
  have h := ht.hasFDerivAt.comp (y,R) (includeAxis C).hasFDerivAt
  have hz := ((projectAxis C).hasFDerivAt.comp (y,R) h).congr_of_eventuallyEq (f₁ := C.ζ) (by
    filter_upwards [he] with x hx
    rw [Function.comp_apply,← hx]
    exact (project_include C (C.ζ x)).symm)
  have hd := (h.congr_of_eventuallyEq he).unique
    ((includeAxis C).hasFDerivAt.comp _ hz.differentiableAt.hasFDerivAt)
  exact ⟨hz.differentiableAt,fun x ↦ DFunLike.congr_fun hd x⟩

#print axioms projectAxis
#print axioms project_include
#print axioms in_disk
#print axioms radial_lift

end DefinableGradient.NormalChart.DiskRows
