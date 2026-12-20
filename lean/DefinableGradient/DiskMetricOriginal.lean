module

public import DefinableGradient.DiskMetricSeparate

/-! # Two estimates for the metric in the disk -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart
open Matrix OMinimal Formula Minimum

/-- Lemma 3.16 (lem:disk-metric), both metric estimates in the disk.
Equation eq:disk:common uses the larger of the two constants and the
intersection of the product and physical restrictions. -/
theorem disk_metric_original : DiskMetricStatement := by
  intro C
  dsimp only
  obtain ⟨l,E,hE,ho,hs,j,hb,hd,hc,κ',κ'',hκ,_,hB,hM⟩ := DiskMetric.separate C
  refine ⟨l,max κ' κ'',hκ.trans (le_max_left _ _),E,hE,ho,j,hb,hd,hc,hs,?_⟩
  intro ε hε
  obtain ⟨W,hW,hw,h⟩ := hB ε hε
  obtain ⟨Y,hY,_,h'⟩ := hM ε hε
  refine ⟨_,C.toWidth.complete_family.inter_mem hW hY,inter_subset_left.trans hw,?_⟩
  rintro y ⟨hy,hy'⟩ c Z
  constructor
  · intro z hz
    exact (h y hy z hz c Z).trans (add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) le_rfl)
  · intro z hz hx
    exact (h' y hy' z hz c Z hx).trans (add_le_add
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) le_rfl)

#print axioms disk_metric_original

end DefinableGradient.NormalChart
