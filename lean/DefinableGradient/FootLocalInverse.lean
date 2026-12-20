module

public import DefinableGradient.FootSmooth

/-! # Inverse function theorem on the open product -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

/-- Lemma 3.13 (nri:glorder:dual). The inverse
function theorem gives local C² inverses. Injectivity identifies them
with the same inverse on the open image. -/
theorem inverse_on {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {f : X → Y} {U : Set X}
    (hd : Module.finrank ℝ X = Module.finrank ℝ Y) (ho : IsOpen U) (hi : InjOn f U)
    (hc : ContDiffOn ℝ 2 f U) (hj : ∀ x ∈ U, Function.Injective (fderiv ℝ f x)) :
    IsOpen (f '' U) ∧ ∃ g, LeftInvOn g f U ∧ ContDiffOn ℝ 2 g (f '' U) := by
  let g := Function.invFunOn f U
  have hg : LeftInvOn g f U := hi.leftInvOn_invFunOn
  have h (x) (hx : x ∈ U) : f '' U ∈ 𝓝 (f x) ∧ ContDiffAt ℝ 2 g (f x) := by
    let e := (LinearEquiv.ofInjectiveOfFinrankEq
      (fderiv ℝ f x).toLinearMap (hj x hx) hd).toContinuousLinearEquiv
    have h₀ := hc.contDiffAt (ho.mem_nhds hx)
    have h₂ : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
    have hf : HasFDerivAt f e.toContinuousLinearMap x :=
      (h₀.differentiableAt h₂).hasFDerivAt
    let l := h₀.localInverse hf h₂
    have hl : ContDiffAt ℝ 2 l (f x) := h₀.to_localInverse hf h₂
    have hx' : l (f x) = x := h₀.localInverse_apply_image hf h₂
    have hmem : ∀ᶠ y in 𝓝 (f x), l y ∈ U :=
      hl.continuousAt (ho.mem_nhds (hx'.symm ▸ hx))
    have hr : ∀ᶠ y in 𝓝 (f x), f (l y) = y :=
      (h₀.hasStrictFDerivAt hf h₂).eventually_right_inverse
    constructor
    · filter_upwards [hmem,hr] with y hy he using ⟨l y,hy,he⟩
    · apply hl.congr_of_eventuallyEq
      filter_upwards [hmem,hr] with y hy he
      exact (congrArg g he.symm).trans (hg hy)
  refine ⟨isOpen_iff_mem_nhds.mpr ?_,g,hg,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (h x hx).1
  · rintro _ ⟨x,hx,rfl⟩
    exact (h x hx).2.contDiffWithinAt

#print axioms inverse_on

end DefinableGradient.NormalChart.Foot
