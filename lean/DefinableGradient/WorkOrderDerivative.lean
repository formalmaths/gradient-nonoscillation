module

public import DefinableGradient.WorkOrderRoots

/-! # The chain rule for the two blocks and the small derivative estimate -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable {m : ℕ} {p : ℕ+} {ρ : Point m → Point p} {ζ : Point p}
    {S : OMinimal} {Y : Set (Point m)}

/-- Theorem 3.32 (nri:tilted:order, eq:root-row). Projection of
the Fréchet derivative, with the locally constant case included. -/
theorem root_row (ho : IsOpen Y) {y} (hy : y ∈ Y)
    (hf : DifferentiableAt ℝ ρ y) (hg : DifferentiableAt ℝ (roots ζ ∘ ρ) y)
    (i : Fin p) (hz : ((fun x ↦ ρ x i) '' Y = {ζ i}) ∨ ζ i ∉ (fun x ↦ ρ x i) '' Y)
    (c : Point m) :
    |fderiv ℝ ρ y c i| = 2 * Real.sqrt |ρ y i - ζ i| *
      |fderiv ℝ (roots ζ ∘ ρ) y c i| := by
  let P : Point p →L[ℝ] ℝ := EuclideanSpace.proj i
  let f := P ∘ ρ
  let g := P ∘ (roots ζ ∘ ρ)
  have ef : fderiv ℝ f y c = fderiv ℝ ρ y c i :=
    DFunLike.congr_fun (P.fderiv_comp_left hf) c
  have eg : fderiv ℝ g y c = fderiv ℝ (roots ζ ∘ ρ) y c i :=
    DFunLike.congr_fun (P.fderiv_comp_left hg) c
  rw [← ef,← eg]
  rcases hz with he|hne
  · have h : f =ᶠ[𝓝 y] fun _ ↦ ζ i := by
      filter_upwards [ho.mem_nhds hy] with x hx
      have h' := mem_image_of_mem (fun x ↦ ρ x i) hx
      rw [he] at h'
      exact h'
    rw [h.fderiv_eq,show ρ y i = ζ i from h.self_of_nhds]
    simp
  · exact root_chain (P.differentiableAt.comp y hf) (z := ζ i)
      (fun he ↦ hne ⟨y,hy,he⟩) (P.differentiableAt.comp y hg) c

/-- Theorem 3.32 (nri:tilted:order, eq:root-row). The two blocks
of Dj are exactly Dρ and the derivative of its square-root block. -/
theorem root_blocks {y} (hf : DifferentiableAt ℝ ρ y)
    (hg : DifferentiableAt ℝ (roots ζ ∘ ρ) y) (c : Point m) :
    fderiv ℝ (fun x ↦ concatenate (ρ x) (roots ζ (ρ x))) y c =
      concatenate (fderiv ℝ ρ y c) (fderiv ℝ (roots ζ ∘ ρ) y c) :=
  DFunLike.congr_fun ((unpack p p).symm.toContinuousLinearMap.hasFDerivAt.comp y
    (hf.hasFDerivAt.prodMk hg.hasFDerivAt)).fderiv c

/-- Theorem 3.32 (nri:tilted:order, eq:work-second-packet).
On a member where the position error is at most (ε/2)², sum
the coordinate estimates in the Euclidean norm. -/
theorem root_small (ho : IsOpen Y) {y} (hy : y ∈ Y)
    (hf : DifferentiableAt ℝ ρ y) (hg : DifferentiableAt ℝ (roots ζ ∘ ρ) y)
    (hz : ∀ i, ((fun x ↦ ρ x i) '' Y = {ζ i}) ∨ ζ i ∉ (fun x ↦ ρ x i) '' Y)
    {ε : ℝ} (he : 0 < ε) (h : ‖ρ y - ζ‖ ≤ (ε / 2) ^ 2) (c : Point m) :
    ‖fderiv ℝ ρ y c‖ ≤ ε * ‖fderiv ℝ (fun x ↦ concatenate (ρ x) (roots ζ (ρ x))) y c‖ := by
  rw [root_blocks hf hg]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (chart_second_bound _ _) he.le)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hi : |ρ y i - ζ i| ≤ (ε / 2) ^ 2 := (PiLp.norm_apply_le (ρ y - ζ) i).trans h
  have hh : 2 * Real.sqrt |ρ y i - ζ i| ≤ ε := by
    have h' := Real.sqrt_le_sqrt hi
    rw [Real.sqrt_sq (by positivity)] at h'
    linarith
  rw [Real.norm_eq_abs,Real.norm_eq_abs,← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((root_row ho hy hf hg i (hz i) c).le.trans
    (mul_le_mul_of_nonneg_right hh (abs_nonneg _))) _

#print axioms root_row
#print axioms root_blocks
#print axioms root_small

end DefinableGradient.Levels.WorkOrder
