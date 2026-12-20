module

public import DefinableGradient.DiskMetricBase

/-! # Control of the coefficients at both base points -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored)

/-- Lemma 3.16 (lem:disk-metric, eq:disk:late), the frame estimate on
the open restriction selected by P ∘ B → 0. -/
theorem coefficients :
    ∃ A : ℝ, 2 ≤ A ∧ ∃ V ∈ C.family, IsOpen V ∧
      ∀ y ∈ V, ‖fderiv ℝ C.P y‖ + ‖C.M (C.P y)‖ + ‖C.N y‖ ≤ A := by
  obtain ⟨V,hV,ho,_,hb⟩ := Foot.coefficient_base C.toDisk
  obtain ⟨A,hA,hf⟩ := Freezing.frame_bound C.toNormal
  refine ⟨A,hA,V,hV,ho,fun y hy ↦ ?_⟩
  exact (add_le_add_left (le_add_of_nonneg_right (norm_nonneg _)) _).trans
    (hf y (hV.1 hy) (hb y hy).1)

/-- Lemma 3.16 (lem:disk-metric, eq:disk:late), the five bounded
coefficients on one member, uniformly for all z in D. -/
theorem late_bounded :
    ∃ H : ℝ, 1 ≤ H ∧ ∃ E ∈ C.family, E ⊆ C.W ∧ ∀ y ∈ E, ∀ z ∈ C.D,
      ‖C.M (C.P y)‖ + ‖C.M (C.P (C.b (y, z)))‖ + ‖C.N (C.b (y, z))‖ +
        ‖fderiv ℝ C.P (C.b (y, z))‖ + ‖fderiv ℝ C.P y‖ ≤ H := by
  obtain ⟨A,hA,V,hV,_,hv⟩ := coefficients C
  obtain ⟨D,hD,hb⟩ := C.toWidth.persistence_original 1 zero_lt_one V hV
  have hf := C.toWidth.complete_family
  refine ⟨2 * A,by linarith,_,hf.inter_mem C.baseW.1 (hf.inter_mem hV hD),inter_subset_left,?_⟩
  rintro y ⟨hy,hy₁,hy₂⟩ z hz
  have hu : C.b (y,z) ∈ V := by
    apply hb y hy₂
    rw [Metric.mem_closedBall,dist_eq_norm,one_mul]
    exact (root_ball C hy hz).2.le
  linarith only [hv y hy₁,hv _ hu,norm_nonneg (C.N y)]

/-- Lemma 3.16 (lem:disk-metric, eq:disk:late), apply the clearance
observation to the bounded normal frame on the one-width ball. -/
theorem frame_small {ε : ℝ} (hε : 0 < ε) :
    ∃ E ∈ C.family, E ⊆ C.W ∧ ∀ y ∈ E, ∀ z ∈ C.D,
      C.a y * ‖fderiv ℝ C.N (C.b (y, z))‖ ≤ ε := by
  obtain ⟨A,_,V,hV,ho,hv⟩ := coefficients C
  have hn (u) (hu : u ∈ V) : ‖C.N u‖ ≤ A :=
    (le_add_of_nonneg_left (by positivity)).trans (hv u hu)
  obtain ⟨E,hE,he⟩ := Foot.matrix_observe C.toDisk (dim C.m C.k).pos C.k.pos hV ho
    C.frame.1 C.frame.2 hn hε
  refine ⟨_,C.toWidth.complete_family.inter_mem C.baseW.1 hE,inter_subset_left,?_⟩
  rintro y ⟨hy,hy'⟩ z hz
  refine (he y hy' _ ?_).2
  rw [Metric.mem_closedBall,dist_eq_norm]
  exact (root_ball C hy hz).2.le

#print axioms coefficients
#print axioms late_bounded
#print axioms frame_small

end DefinableGradient.NormalChart.DiskMetric
