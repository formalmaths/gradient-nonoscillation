module

public import DefinableGradient.DiskRowsScale
public import DefinableGradient.DiskRowsInverse

/-! # The auxiliary field estimate -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskRows
open Matrix OMinimal Formula Minimum DiskMetric

variable (C : Anchored) {y : Point C.m} {R : ℝ}

/-- Lemma 3.17(iii) (lem:disk-rows, it:disk:aux, eq:disk:aux-end, nri:aux),
apply the simultaneous bound to 𝔅 with Z = se. Bound the maximum
before restoring the two powers of λ. -/
theorem auxiliary_bound (hy : y ∈ C.W) (hR : R ∈ C.I) (c : Point C.m) (s : ℝ)
    {P : Set (Point C.m × ℝ)} (ho : IsOpen P) {f : Point C.m × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f P) (hw : C.ζ (y, R) ∈ P)
    (he : let d := fderiv ℝ C.ζ (y, R) (c, s)
          let w := C.ζ (y, R)
          (toEuclideanLin (C.g (C.b (y, R • C.e))) d.1, d.2) =
            (-gradient (fun u ↦ f (u, w.2)) w.1, -deriv (fun r ↦ f (w.1, r)) w.2))
    {α σ ε J : ℝ} (hα : 1 ≤ α) (hj : 0 ≤ J) (hσ : 0 < σ)
    (heps : 2 * tau C * σ = ε)
    (hs : ‖toEuclideanLin (scale C y * (B C y (R • C.e) - baseline C y))
      (concatenate c (s • C.e))‖ ≤ α * J + σ * ‖s • C.e‖) :
    ‖c + toEuclideanLin (C.G y)⁻¹ (gradient (fun u ↦ f (C.ζ (u, R))) y)‖ ≤
      C.a y * (2 * tau C * α * J + ε * |s|) ∧
    |(C.a y)^2 * s + deriv (fun r ↦ f (C.ζ (y, r))) R| ≤
      (C.a y)^2 * (2 * tau C * α * J + ε * |s|) := by
  have ha := C.width.2.1 y (C.baseW.1.1 hy)
  have ht := (tau_bound C).1
  have hτ : 0 < tau C := by linarith
  have hp : 0 < α := by linarith
  rw [norm_smul,Foot.axis_norm C.toDisk,mul_one,Real.norm_eq_abs] at hs
  have hh := proj_norm C (toEuclideanLin (scale C y * (B C y (R • C.e) - baseline C y))
    (concatenate c (s • C.e)))
  rw [product_source C hy hR c s ho hf hw he] at hh
  let p := gradient (fun u ↦ f (C.ζ (u,R))) y
  let t := deriv (fun r ↦ f (C.ζ (y,r))) R
  have h₁ : (C.a y)⁻¹ * ‖toEuclideanLin (C.G y) c + p‖ ≤ α * J + σ * |s| := by
    simpa only [norm_neg,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
      using hh.1.trans hs
  have h₂ : |s + ((C.a y)^2)⁻¹ * t| ≤ α * J + σ * |s| := by
    simpa only [abs_neg] using hh.2.trans hs
  have bound : tau C * (α * J + σ * |s|) ≤ 2 * tau C * α * J + ε * |s| := by
    rw [← heps]
    linarith only [show 0 ≤ tau C * (α * J + σ * |s|) by positivity]
  have hmax : max ((C.a y)⁻¹ * ‖c + toEuclideanLin (C.G y)⁻¹ p‖)
      |s + ((C.a y)^2)⁻¹ * t| ≤ 2 * tau C * α * J + ε * |s| := by
    apply max_le
    · refine (mul_le_mul_of_nonneg_left (first_bound C hy c p) (by positivity)).trans ?_
      rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left h₁ hτ.le).trans bound
    · exact h₂.trans ((le_mul_of_one_le_left (by positivity) ht).trans bound)
  have h₃ := mul_le_mul_of_nonneg_left (max_le_iff.mp hmax).2 (sq_nonneg (C.a y))
  rw [← abs_of_nonneg (sq_nonneg (C.a y))] at h₃
  rw [← abs_mul,abs_of_nonneg (sq_nonneg (C.a y)),mul_add,mul_inv_cancel_left₀
    (pow_ne_zero 2 ha.ne')] at h₃
  exact ⟨(inv_mul_le_iff₀ ha).mp (max_le_iff.mp hmax).1,h₃⟩

#print axioms auxiliary_bound

end DefinableGradient.NormalChart.DiskRows
