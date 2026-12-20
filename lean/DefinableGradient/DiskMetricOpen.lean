module

public import DefinableGradient.DiskMetricSmall

/-! # Open restriction for the differential row selection -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored)

/-- Lemma 3.16 (lem:disk-metric), the common open restriction before
the frame columns are stacked. Use the family property after taking
the intersection of the three estimates. -/
theorem open_bounds :
    ∃ O ∈ C.family, IsOpen O ∧ O ⊆ C.W ∧ ∃ B : ℝ, 1 ≤ B ∧ ∀ y ∈ O, ∀ z ∈ C.D,
      ‖w C (y, z)‖ + ‖C.N (C.b (y, z))‖ ≤ B ∧ ‖gradient C.a y‖ ≤ 1 ∧
      ‖fderiv ℝ (fun r ↦ w C (y, r)) z‖ + ‖fderiv ℝ (fun r ↦ C.N (C.b (y, r))) z‖ ≤ 1 := by
  obtain ⟨A,hA,_,h₁⟩ := small_w C zero_lt_one
  obtain ⟨H,hH,V,hV,hs,h₂⟩ := late_bounded C
  obtain ⟨D,hD,h₃⟩ := C.toWidth.small_derivative 1 zero_lt_one
  have hf := C.toWidth.complete_family
  refine ⟨_,hf.interior_mem (hf.inter_mem hV (hf.inter_mem hA hD)),isOpen_interior,
    interior_subset.trans (inter_subset_left.trans hs),1 + H,by linarith,?_⟩
  intro y hy z hz
  obtain ⟨hy₁,hy₂,hy₃⟩ := interior_subset hy
  have ha := C.width.2.1 _ (hV.1 hy₁)
  have hw := h₁ _ hy₂ z hz
  have hn := h₂ _ hy₁ z hz
  have h : ‖w C (y,z)‖ ≤ 1 :=
    (le_add_of_nonneg_right (by positivity)).trans ((le_add_of_nonneg_right
      (norm_nonneg _)).trans ((le_add_of_nonneg_right (norm_nonneg _)).trans hw))
  have h' : ‖C.N (C.b (y,z))‖ ≤ H :=
    (le_add_of_nonneg_left (by positivity)).trans ((le_add_of_nonneg_right
      (norm_nonneg _)).trans ((le_add_of_nonneg_right (norm_nonneg _)).trans hn))
  refine ⟨add_le_add h h',?_,?_⟩
  · rw [gradient,LinearIsometryEquiv.norm_map]
    exact (h₃ y (hV.1 hy₁) hy₃).trans_eq (mul_one _)
  · rw [add_assoc] at hw
    exact (le_add_of_nonneg_left (by positivity)).trans hw

#print axioms open_bounds

end DefinableGradient.NormalChart.DiskMetric
