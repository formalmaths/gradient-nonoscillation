module

public import DefinableGradient.DiskMetricOpen
public import DefinableGradient.RowsOriginal
public import DefinableGradient.FrameRead

/-! # Operator norms and the list of frame columns -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable {k d : ℕ}

/-- Lemma 3.16 (lem:disk-metric, eq:disk:stacked). The columns, in
order, are the images of the standard unit vectors. -/
theorem columns (A : Matrix (Fin d) (Fin k) ℝ) :
    ‖flatten Aᵀ‖ ^ 2 = ∑ i : Fin k, ‖chartAction A (EuclideanSpace.single i 1)‖ ^ 2 := by
  rw [Rows.blocks_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he : Rows.block (flatten Aᵀ) i = chartAction A (EuclideanSpace.single i 1) := by
    rw [Rows.block,unflat_flatten]
    ext j
    change A j i = (A *ᵥ Pi.single i 1) j
    rw [mulVec_single_one]
    rfl
  rw [he]

/-- Lemma 3.16 (lem:disk-metric, eq:disk:stacked). Both bounds on
the squared length of the list of columns. -/
theorem column_norm (A : Matrix (Fin d) (Fin k) ℝ) :
    ‖A‖ ≤ ‖flatten Aᵀ‖ ∧ ‖flatten Aᵀ‖ ^ 2 ≤ k * ‖A‖ ^ 2 := by
  constructor
  · have h := (FrameSmooth.readMatrix k d).le_opNorm (flatten Aᵀ)
    have h' := h.trans (mul_le_mul_of_nonneg_right (FrameSmooth.read_norm k d) (norm_nonneg _))
    change ‖unflat k d (flatten Aᵀ)‖ ≤ _ at h'
    rwa [unflat_flatten,← conjTranspose_eq_transpose_of_trivial,l2_opNorm_conjTranspose,
      one_mul] at h'
  · rw [columns]
    refine le_trans (b := ∑ _ : Fin k, ‖A‖ ^ 2) (Finset.sum_le_sum ?_) (by simp)
    intro i _
    apply pow_le_pow_left₀ (norm_nonneg _)
    have hi : ‖(EuclideanSpace.single i (1 : ℝ) : Point k)‖ = 1 := by
      simp
    exact (chart_action_bound A _).trans_eq (by rw [hi,mul_one])

#print axioms columns
#print axioms column_norm

end DefinableGradient.NormalChart.DiskMetric
