module

public import DefinableGradient.AnnularChart
public import DefinableGradient.AnnularMetricCore

/-! # Local metric data for Proposition 7.3 -/

@[expose] public section
noncomputable section
open Set
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient.AnnularEnd
variable {S : OMinimal} {n : ℕ+} {U : Set (Point n)} {M : Point n → Mat n}
  {J : Set ℝ} {θ : ℝ → Point n} {z : ℝ} (d : AnnularEnd S (n := n) U M J θ z)

/-- Proposition 7.3 (nri:annular), the trace factor and metric used in
equation eq:end-speed and the local hypotheses for Lemmas 7.1 and 7.2. -/
theorem metric_data (ho : IsOpen U) (hc : ContinuousOn M U) (hm : MetricValues U M) :
    ContinuousOn d.scale d.V ∧ (∀ y ∈ d.V, 0 < d.scale y) ∧
    MetricValues d.V d.field ∧ EqOn d.field d.N (d.V ∩ d.small) ∧
      (∃ k : ℝ, 0 < k ∧ ∀ y ∈ d.V ∩ d.small, ‖d.field y‖ + ‖(d.field y)⁻¹‖ ≤ k) := by
  have hj := d.j_regular.continuousOn
  obtain ⟨hl, hp⟩ := d.scale_data hc hm hj
  have ht := d.field_continuous hc hj d.Q_cont hl
  have hpos := d.field_metric hm hp d.Q_symm d.Q_sq
  have he := d.field_eq (d.open_V ho) ht
  exact ⟨hl, hp, hpos, he, d.field_bounded he⟩

#print axioms metric_data

end DefinableGradient.AnnularEnd

