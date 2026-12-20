module

public import DefinableGradient.DiskMetricCoefficients

/-! # Uniform late estimates in the anchored chart -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored)

/-- Lemma 3.16 (lem:disk-metric, eq:disk:late), first estimate. The
six small terms obey one uniform bound on the same member. -/
theorem late_small {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ E ∈ C.family, E ⊆ C.W ∧ ∀ y ∈ E, ∀ z ∈ C.D,
      ‖fderiv ℝ (fun u ↦ C.b (u, z)) y - 1‖ +
      (C.a y)⁻¹ * ‖fderiv ℝ (fun v ↦ C.b (y, v)) z‖ + (C.a y)⁻¹ * ‖C.b (y, z) - y‖ +
      ‖gradient C.a y‖ + C.a y * ‖fderiv ℝ C.N (C.b (y, z))‖ +
      C.a y * ‖y‖ ^ ((C.β : ℝ) - 1) ≤ ε := by
  have ht : ε / 4 ∈ Ioo (0 : ℝ) 1 := by
    constructor <;> linarith [hε.1,hε.2]
  obtain ⟨A,hA,ha,hb⟩ := foot_bound C ht
  obtain ⟨B,hB,hg⟩ := C.toWidth.small_derivative (ε / 4) ht.1
  obtain ⟨D,hD,_,hd⟩ := frame_small C ht.1
  obtain ⟨E,hE,he⟩ := weight_small C ht.1
  have hf := C.toWidth.complete_family
  refine ⟨_,hf.inter_mem hA (hf.inter_mem hB (hf.inter_mem hD hE)),
    inter_subset_left.trans ha,?_⟩
  rintro y ⟨hy,hy₁,hy₂,hy₃⟩ z hz
  have h := hb _ hy _ hz
  rw [mul_add] at h
  rw [gradient,LinearIsometryEquiv.norm_map]
  linarith only [h,hg _ (hA.1 hy) hy₁,hd y hy₂ z hz,he y hy₃]

/-- Lemma 3.16 (lem:disk-metric), control of DP on the full ball and
its variation, from the mean value theorem and the observation bound. -/
theorem tangent_ball :
    ∃ H : ℝ, 2 ≤ H ∧ ∀ ε : ℝ, 0 < ε → ∃ E ∈ C.family, ∀ y ∈ E,
      ∀ u ∈ Metric.closedBall y (C.a y),
        u ∈ C.U ∧ ‖fderiv ℝ C.P u‖ ≤ H ∧ ‖fderiv ℝ C.P u - fderiv ℝ C.P y‖ ≤ ε := by
  obtain ⟨H,hH,V,hV,ho,hv⟩ := coefficients C
  have hb (y) (hy : y ∈ V) : ‖fderiv ℝ C.P y‖ ≤ H :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans
      ((le_add_of_nonneg_right (norm_nonneg _)).trans (hv _ hy))
  refine ⟨H,hH,fun ε hε ↦ ?_⟩
  obtain ⟨E,hE,he⟩ := Foot.second_observe C.toDisk hV ho hb hε
  refine ⟨_,C.toWidth.complete_family.inter_mem hV hE,?_⟩
  rintro y ⟨hy,hy'⟩ u hu
  have h := (he y hy' u hu).1
  exact ⟨hV.1 h,hb u h,Foot.derivative_variation C.toDisk hV hy hε (he y hy') hu⟩

#print axioms late_small
#print axioms tangent_ball

end DefinableGradient.NormalChart.DiskMetric
