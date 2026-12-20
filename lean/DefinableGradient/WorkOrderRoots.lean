module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import DefinableGradient.WorkOrderLimit

/-! # Regularity and differentiation of the square-root coordinates -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable {m : ℕ} {p : ℕ+} {ρ : Point m → Point p} {ζ : Point p}
    {S : OMinimal} {Y : Set (Point m)}

/-- Theorem 3.32 (nri:tilted:order, eq:root-row).
Regularity of the second block, separating the constant coordinates. -/
theorem roots_data (hρ : Bornology.IsBounded (ρ '' Y) ∧ S.DefMap Y ρ ∧ ContDiffOn ℝ 2 ρ Y)
    (hz : ∀ i, ((fun y ↦ ρ y i) '' Y = {ζ i}) ∨ ζ i ∉ (fun y ↦ ρ y i) '' Y) :
    let g := roots ζ ∘ ρ
    Bornology.IsBounded (g '' Y) ∧ S.DefMap Y g ∧ ContDiffOn ℝ 2 g Y := by
  refine ⟨?_,RankAux.compose_def p.pos hρ.2.1 (roots_def S ζ) (fun _ _ ↦ mem_univ _),?_⟩
  · have hc : Continuous (roots ζ) := by
      apply (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).comp
      exact continuous_pi fun i ↦
        (((EuclideanSpace.proj i : Point p →L[ℝ] ℝ).continuous.sub continuous_const).abs.sqrt)
    rw [Set.image_comp]
    exact (hρ.1.isCompact_closure.image hc).isBounded.subset (image_mono subset_closure)
  · apply contDiffOn_euclidean.mpr
    intro i
    change ContDiffOn ℝ 2 (fun x ↦ Real.sqrt |ρ x i - ζ i|) Y
    rcases hz i with he|hne
    · apply (contDiffOn_const (c := (0 : ℝ))).congr
      intro y hy
      have h : ρ y i = ζ i := by
        have hx := mem_image_of_mem (fun x ↦ ρ x i) hy
        rw [he] at hx
        exact hx
      simp [h]
    · have h : ∀ y ∈ Y, ρ y i - ζ i ≠ 0 := fun y hy ↦ sub_ne_zero.mpr
        (fun he ↦ hne ⟨y,hy,he⟩)
      have hc : ContDiffOn ℝ 2 (fun y ↦ ρ y i - ζ i) Y :=
        (contDiffOn_euclidean.mp hρ.2.2 i).sub contDiffOn_const
      exact (ContDiffOn.abs (n := 2) hc h).sqrt (fun y hy ↦ abs_ne_zero.mpr (h y hy))

/-- Theorem 3.32 (nri:tilted:order, eq:root-row).
Differentiate the identity g² = |f−z| and take absolute values. -/
theorem root_chain {f : Point m → ℝ} {z : ℝ} {y : Point m}
    (hf : DifferentiableAt ℝ f y) (hne : f y ≠ z)
    (hg : DifferentiableAt ℝ (fun x ↦ Real.sqrt |f x - z|) y) (c : Point m) :
    |fderiv ℝ f y c| = 2 * Real.sqrt |f y - z| *
      |fderiv ℝ (fun x ↦ Real.sqrt |f x - z|) y c| := by
  have h := (hf.hasFDerivAt.sub_const z).abs (sub_ne_zero.mpr hne)
  have hd := hg.hasFDerivAt.pow 2
  simp only [Real.sq_sqrt (abs_nonneg _)] at hd
  have he := congrArg (fun L : Point m →L[ℝ] ℝ ↦ |L c|) (h.unique hd)
  have hs : |(↑(SignType.sign (f y - z)) : ℝ)| = 1 := by
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr hne) with hl|hr
    · simp [sign_eq_neg_one_iff.mpr hl]
    · simp [sign_eq_one_iff.mpr hr]
  change |(↑(SignType.sign (f y - z)) : ℝ) * fderiv ℝ f y c| =
    |((2 : ℕ) • Real.sqrt |f y - z| ^ (2 - 1 : ℕ)) *
      fderiv ℝ (fun x ↦ Real.sqrt |f x - z|) y c| at he
  rw [abs_mul,hs,one_mul,abs_mul] at he
  simpa [two_smul,← two_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_mul] using he

#print axioms roots_data
#print axioms root_chain

end DefinableGradient.Levels.WorkOrder
