module

public import DefinableGradient.AnnularData
public import DefinableGradient.ExteriorDifferential
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The two charts of Proposition 7.3

The translation chart includes the origin. In the inversion chart we use
the punctured formula and the product rule from Lemma 7.4.
-/

@[expose] public section
noncomputable section
open Set Filter Topology InnerProductSpace
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.AnnularEnd
variable {S : OMinimal} {n : ℕ+} {U : Set (Point n)} {M : Point n → Mat n}
  {J : Set ℝ} {θ : ℝ → Point n} {z : ℝ} (d : AnnularEnd S (n := n) U M J θ z)

/-- Proposition 7.3 (nri:annular), the chart domain is open for both signs. -/
theorem open_W : IsOpen d.W := by
  by_cases hv : d.v = 1
  · simp [W, hv]
  · simpa [W, hv, Set.compl_def] using
      (isOpen_compl_singleton (x := (0 : Point n)))

/-- Proposition 7.3 (nri:annular), eq:end-chart in the inversion case. -/
theorem neg_chart (hv : d.v = -1) (y : Point n) (hy : y ∈ d.W) :
    y ≠ 0 ∧ d.φ y = ‖y‖ ^ (-2 : ℝ) • y ∧
    d.Q y = 1 - (2 * ‖y‖ ^ (-2 : ℝ)) • Matrix.vecMulVec y.ofLp y.ofLp := by
  have hn : d.v ≠ 1 := by rw [hv]; norm_num
  have he := d.chart y hy
  rw [hv, show (-1 : ℝ) - 1 = -2 by norm_num, neg_mul, neg_smul, ← sub_eq_add_neg] at he
  exact ⟨Or.resolve_left hy hn, he⟩

/-- Proposition 7.3 (nri:annular), eq:end-chart in the translation case. -/
theorem pos_chart (hv : d.v = 1) (y : Point n) : d.φ y = y ∧ d.Q y = 1 := by
  simpa [hv] using d.chart y (Or.inl hv)

/-- Proposition 7.3 (nri:annular), smoothness of the chart and its matrix. -/
theorem chart_regular : ContDiffOn ℝ 1 d.φ d.W ∧ ContDiffOn ℝ 1 d.Q d.W := by
  rcases d.hv with hv | hv
  · exact Exterior.regularity (fun y hy ↦ (d.neg_chart hv y hy).1)
      (fun y hy ↦ (d.neg_chart hv y hy).2)
  · exact ⟨contDiffOn_id.congr (fun y _ ↦ (d.pos_chart hv y).1),
      contDiffOn_const.congr (fun y _ ↦ (d.pos_chart hv y).2)⟩

/-- Proposition 7.3 (nri:annular), the translated chart on W. -/
theorem j_regular_W : ContDiffOn ℝ 1 d.j d.W :=
  contDiffOn_const.add d.chart_regular.1

/-- Proposition 7.3 (nri:annular), openness of the transformed domain. -/
theorem open_V (hu : IsOpen U) : IsOpen d.V :=
  d.j_regular_W.continuousOn.isOpen_inter_preimage d.open_W hu

/-- Proposition 7.3 (nri:annular), regularity of the chart on V. -/
theorem j_regular : ContDiffOn ℝ 1 d.j d.V :=
  d.j_regular_W.mono (fun _ hy ↦ hy.1)

/-- Proposition 7.3 (nri:annular), regularity of the oriented potential. -/
theorem G_regular {F : Point n → ℝ} (hf : ContDiffOn ℝ 1 F U) :
    ContDiffOn ℝ 1 (d.G F) d.V :=
  (hf.comp d.j_regular (fun _ hy ↦ hy.2)).const_smul z

/-- Proposition 7.3 (nri:annular), continuity in eq:end-field. -/
theorem Q_cont : ContinuousOn d.Q d.V :=
  d.chart_regular.2.continuousOn.mono (fun _ hy ↦ hy.1)

/-- Proposition 7.3 (nri:annular), symmetry in eq:end-involution. -/
theorem Q_symmetric {y : Point n} (hy : y ∈ d.W) : (d.Q y).transpose = d.Q y := by
  rw [(d.chart y hy).2, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.transpose_smul, Matrix.transpose_vecMulVec]

/-- Proposition 7.3 (nri:annular), eq:end-derivative, involutivity on W. -/
theorem Q_square {y : Point n} (hy : y ∈ d.W) : d.Q y * d.Q y = 1 := by
  rcases d.hv with hv | hv
  · obtain ⟨hne, _, hq⟩ := d.neg_chart hv y hy
    exact (reflection_identities hne _ hq).2.1
  · rw [(d.pos_chart hv y).2, one_mul]

/-- Proposition 7.3 (nri:annular), eq:end-involution restricted to V. -/
theorem Q_symm (y : Point n) (hy : y ∈ d.V) : (d.Q y).transpose = d.Q y :=
  d.Q_symmetric hy.1

/-- Proposition 7.3 (nri:annular), eq:end-derivative restricted to V. -/
theorem Q_sq (y : Point n) (hy : y ∈ d.V) : d.Q y * d.Q y = 1 :=
  d.Q_square hy.1

#print axioms open_W
#print axioms neg_chart
#print axioms pos_chart
#print axioms chart_regular
#print axioms j_regular_W
#print axioms open_V
#print axioms j_regular
#print axioms G_regular
#print axioms Q_cont
#print axioms Q_symmetric
#print axioms Q_square
#print axioms Q_symm
#print axioms Q_sq

end DefinableGradient.AnnularEnd
