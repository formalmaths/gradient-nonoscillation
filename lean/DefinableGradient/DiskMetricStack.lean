module

public import DefinableGradient.DiskMetricColumns

/-! # Stacking the chord and frame as one Euclidean vector -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable {d k : ℕ}

/-- Lemma 3.16 (lem:disk-metric, eq:disk:stacked), append the columns
of the matrix to the given vector as a single Euclidean tuple. -/
def appendColumns (d k : ℕ) :
    Point d × Matrix (Fin d) (Fin k) ℝ →L[ℝ] Point (d + k * d) :=
  (unpack d (k*d)).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℝ (Point d)).prodMap
      ((FrameSmooth.pack k d).comp
        (transposeLinearEquiv (Fin d) (Fin k) ℝ ℝ).toContinuousLinearEquiv.toContinuousLinearMap))

/-- Lemma 3.16 (lem:disk-metric, eq:disk:stacked), upper bound with
the factor used in the disk derivative. -/
theorem append_upper (u : Point d) (A : Matrix (Fin d) (Fin k) ℝ)
    {R : ℝ} (h : ‖u‖ + ‖A‖ ≤ R) :
    ‖appendColumns d k (u,A)‖ ≤ Real.sqrt (k + 1) * R := by
  have hu := (le_add_of_nonneg_right (norm_nonneg _)).trans h
  have ha := (le_add_of_nonneg_left (norm_nonneg _)).trans h
  have hr := (norm_nonneg _).trans hu
  change ‖concatenate u (flatten Aᵀ)‖ ≤ _
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),Fourth.norm_cat,mul_pow,
    Real.sq_sqrt (by positivity),add_mul,one_mul,add_comm ((k : ℝ) * _)]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hu _)
    ((column_norm A).2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ha _) (by positivity)))

/-- Lemma 3.16 (lem:disk-metric, eq:disk:stacked), bound both components
by the norm of the full stack. -/
theorem append_lower (u : Point d) (A : Matrix (Fin d) (Fin k) ℝ) :
    ‖u‖ + ‖A‖ ≤ 2 * ‖appendColumns d k (u,A)‖ := by
  rw [two_mul]
  exact add_le_add (Fourth.norm_first u (flatten Aᵀ))
    ((column_norm A).1.trans (chart_second_bound u _))

variable (C : Anchored)

/-- Lemma 3.16 (lem:disk-metric), dimension d(k+1) in concatenation order. -/
def count : ℕ+ := ⟨(dim C.m C.k).val + C.k.val * (dim C.m C.k).val,
  Nat.add_pos_left (dim C.m C.k).pos _⟩

/-- Lemma 3.16 (lem:disk-metric, eq:disk:stacked), the map F. -/
def stack (x : Point C.m × Point C.k) : Point (count C) :=
  appendColumns (dim C.m C.k) C.k (w C x,C.N (C.b x))

/-- Lemma 3.16 (lem:disk-metric, eq:disk:stacked), regularity of F. -/
theorem stack_regular : ContDiffOn ℝ 1 (stack C) (C.W ×ˢ C.D) := by
  exact ((appendColumns (dim C.m C.k) C.k).contDiff.comp_contDiffOn
    ((smooth C).1.prodMk (smooth C).2)).of_le (by norm_num)

#print axioms appendColumns
#print axioms append_upper
#print axioms append_lower
#print axioms count
#print axioms stack
#print axioms stack_regular

end DefinableGradient.NormalChart.DiskMetric
