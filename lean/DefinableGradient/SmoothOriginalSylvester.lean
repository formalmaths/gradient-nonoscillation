module

public import DefinableGradient.SmoothOriginalData
public import DefinableGradient.FrameRootSmooth
public import DefinableGradient.FrameSmooth
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-! # Positive definiteness on a common interval -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples.Smooth
open Real Polynomial
open scoped ContDiff

open Matrix

/-- Proposition 9.1(iii) (prop:smooth-crossings, eq:flat-inverse).
The two by two case of Sylvester's criterion.
Multiplication by the first leading minor completes the square. -/
theorem sylvester {A : Mat 2} (hs : A = Aᵀ) (h : 0 < A 0 0) (hd : 0 < A.det) :
    A.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, ← hs]
  intro v hv
  have ha : A 1 0 = A 0 1 := congrArg (fun M : Mat 2 ↦ M 1 0) hs
  have he : A 0 0 * (star v ⬝ᵥ A.mulVec v) =
      (A 0 0 * v 0 + A 0 1 * v 1) ^ 2 + A.det * v 1 ^ 2 := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial,
      det_fin_two, ha]
    ring
  apply pos_of_mul_pos_right _ h.le
  rw [he]
  by_cases hx : v 1 = 0
  · have hy : v 0 ≠ 0 := by
      intro hz
      apply hv
      funext i
      fin_cases i
      · exact hz
      · exact hx
    simp only [hx, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    exact sq_pos_of_ne_zero (mul_ne_zero h.ne' hy)
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero hx))

/-- Proposition 9.1(iii) (prop:smooth-crossings). Both leading minors
of B equal one at the origin and remain positive on one open interval. -/
theorem minors {b c : ℝ → ℝ} (hb : b 0 = 0) (hc : c 0 = 0)
    (h₁ : Continuous b) (h₂ : Continuous c)
    {B : ℝ → Mat 2} (hB : ∀ x, B x = !![1 - b x * c x, b x; b x, 1]) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ioo (-δ) δ, (B x).PosDef := by
  have zero : B 0 = 1 := by
    rw [hB, hb, hc]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hlead : Continuous (fun x ↦ B x 0 0) := by
    simp only [hB]
    exact continuous_const.sub (h₁.mul h₂)
  have hdet : Continuous (fun x ↦ (B x).det) := by
    simp only [hB, det_fin_two]
    exact ((continuous_const.sub (h₁.mul h₂)).mul continuous_const).sub (h₁.mul h₁)
  have h : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < B x 0 0 ∧ 0 < (B x).det :=
    (hlead.continuousAt.eventually (lt_mem_nhds (by simp [zero]))).and
      (hdet.continuousAt.eventually (lt_mem_nhds (by simp [zero])))
  obtain ⟨r, hr, he⟩ := Metric.eventually_nhds_iff.mp h
  let δ := min r (1 / 2)
  refine ⟨δ, ⟨lt_min hr (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩, ?_⟩
  intro x hx
  obtain ⟨ha, hd⟩ := he (y := x) (by
    rw [Real.dist_eq, sub_zero]
    exact (abs_lt.mpr hx).trans_le (min_le_left _ _))
  apply sylvester _ ha hd
  rw [hB]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

#print axioms sylvester
#print axioms minors

end DefinableGradient.Examples.Smooth
