module

public import DefinableGradient.LevelChainProjection

/-! # The chain rule before the limit -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.ChainRule
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Profile) {p : ℕ+} {O : Set (Point p)}
  {Y : Point p → Point C.m} {f : Point p → ℝ} {b : Point p → Point C.m × ℝ}
  {v : Point (p.val + 1) → Point C.k}

/-- Lemma 3.23 (lem:level-chain, eq:level-approx-chain), differentiate
the exact energy identity in the base directions with s fixed. -/
theorem local_chain {z} {u : Point p → Point C.k}
    (hY : DifferentiableAt ℝ Y z) (hu : DifferentiableAt ℝ u z)
    (hh : ∀ᶠ x in 𝓝 z, (Y x, u x) ∈ C.DK ∧ C.H (Y x, u x) = f x) (d : Point p) :
    fderiv ℝ f z d = ⟪C.q (Y z, u z),fderiv ℝ Y z d⟫ +
      C.a (Y z) * ⟪C.A (Y z, u z),fderiv ℝ u z d⟫ := by
  have hd := hh.self_of_nhds.1
  have hk : ∀ᶠ x in 𝓝 z, u x ∈ C.K := by
    filter_upwards [hh] with x hx
    rw [C.restricted] at hx
    exact hx.1.2.2
  have hD : (Y z,u z) ∈ C.D := by
    rw [C.restricted] at hd
    exact hd.1
  have hH := (C.energy.1.contDiffAt (C.domain.2.1.mem_nhds hD)).differentiableAt one_ne_zero
  have he := (hH.hasFDerivAt.comp z (hY.hasFDerivAt.prodMk hu.hasFDerivAt)
    ).congr_of_eventuallyEq (f₁ := f) (hh.mono fun _ hx ↦ hx.2.symm)
  have hq := (C.derivatives _ hd).1
  dsimp only at hq
  rw [he.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    DiskMetric.direction hH,hq,← vertical C hd hu hk d,inner_gradient_left,inner_gradient_left]

/-- Lemma 3.23 (lem:level-chain, eq:level-approx-chain), openness
of W supplies the local identity at each of its points. -/
theorem on_open (hY : ContDiffOn ℝ 1 Y O) (ho : IsOpen O)
    (he : ∀ z ∈ O, b z = (Y z, f z)) (ha : ∀ z ∈ O, ∀ s : ℝ, 0 < s →
      approximates C (b z) s (v (concatenate z (singletonCoord s))))
    {W : Set (Point (p.val + 1))} (hw : W ⊆ over O) (hwo : IsOpen W)
    (hc : ContDiffOn ℝ 1 v W)
    {z : Point p} {s : ℝ} (hz : concatenate z (singletonCoord s) ∈ W) (d : Point p) :
    let u := fun x ↦ v (concatenate x (singletonCoord s))
    fderiv ℝ f z d = ⟪C.q (Y z, u z),fderiv ℝ Y z d⟫ +
      C.a (Y z) * ⟪C.A (Y z, u z),fderiv ℝ u z d⟫ := by
  have h := hw hz
  rw [over,mem_ofPred_eq,fstCoord_concat,last_concat] at h
  have hs : 0 < s := h.2
  have hl := Unary.horizontal_smooth (m := p.val) s
  have hu := ((hc.contDiffAt (hwo.mem_nhds hz)).differentiableAt one_ne_zero).comp z
    (hl.differentiable one_ne_zero z)
  apply local_chain C ((hY.contDiffAt (ho.mem_nhds h.1)).differentiableAt one_ne_zero) hu
  filter_upwards [ho.mem_nhds h.1] with x hx
  have hx' := (ha x hx s hs).1
  rw [he x hx] at hx'
  exact hx'

#print axioms local_chain
#print axioms on_open

end DefinableGradient.Levels.ChainRule
