module

public import DefinableGradient.FootTube

/-! # The mean value bound at fixed displacement -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ψ : Point C.m × Point C.k → Point C.m)

/-- Lemma 3.13 (nri:glorder:dual), the map θ on W × D. -/
def theta (x : Point C.m × Point C.k) := (phi C ψ x, C.a x.1 • x.2)

/-- Lemma 3.13 (nri:glorder:dual).
Mean value estimate at fixed v, used on both closed balls. -/
theorem half_displacement
    {W : Set (Point C.m)} (hw : W ⊆ C.U) (ho : IsOpen W)
    (hc : ContDiffOn ℝ 2 ψ (W ×ˢ enlarged C))
    {Y} (hs : Y ⊆ W)
    (hf : ∀ y ∈ Y, ∀ z ∈ enlarged C,
      ‖phi C ψ (y, z) - y‖ < C.a y / 16 ∧
      ‖fderiv ℝ (fun x ↦ ell C ψ (x, C.a y • z)) y - ContinuousLinearMap.id ℝ _‖ < 1 / 2 ∧
      |1 - C.a y * (C.a (phi C ψ (y, z)))⁻¹| < 1 / 4)
    {A : Set (Point C.m)} (ha : Convex ℝ A)
    {v : Point C.k} (ht : ∀ y ∈ A, y ∈ Y ∧ ‖v‖ < (C.K + 2) * C.a y)
    {y y'} (hy : y ∈ A) (hy' : y' ∈ A) :
    ‖(y - ell C ψ (y, v)) - (y' - ell C ψ (y', v))‖ ≤ ‖y - y'‖ / 2 := by
  let f := fun x ↦ ell C ψ (x,v)
  have h (x) (hx : x ∈ A) :=
    (ell_bounds C ψ hw ho hc hs hf (ht _ hx).1 (ht _ hx).2).2
  have hd (x) (hx : x ∈ A) : HasFDerivAt (id - f)
      (ContinuousLinearMap.id ℝ _ - fderiv ℝ f x) x :=
    (hasFDerivAt_id x).sub (h _ hx).1.hasFDerivAt
  have hb (x) (hx : x ∈ A) : ‖fderiv ℝ (id - f) x‖ ≤ 1/2 := by
    rw [(hd x hx).fderiv]
    exact (h _ hx).2
  exact (ha.norm_image_sub_le_of_norm_fderiv_le
    (fun x hx ↦ (hd x hx).differentiableAt) hb hy' hy).trans_eq (by ring)

/-- Lemma 3.13 (nri:glorder:dual), at v = a(y)z, the fixed
physical coordinate agrees with the rescaled base coordinate. -/
theorem ell_scale {y} (hy : y ∈ C.U) (z : Point C.k) :
    ell C ψ (y, C.a y • z) = phi C ψ (y, z) := by
  simp only [ell,inv_smul_smul₀ (C.width.2.1 y hy).ne']

#print axioms theta
#print axioms half_displacement
#print axioms ell_scale

end DefinableGradient.NormalChart.Foot
