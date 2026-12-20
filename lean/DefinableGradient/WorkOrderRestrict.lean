module

public import DefinableGradient.WorkOrderTrajectory

/-! # Restriction to the chosen base -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

/-- Theorem 3.32 (nri:tilted:order). Restrict the definable band
graphs when passing to a smaller definable base. -/
theorem restrict_graph {m n : ℕ} {S : OMinimal} {U V : Set (Point m)}
    {u : Point m × ℝ → Point n} (hm : 0 < m) (hn : 0 < n)
    (hv : S.DefSet V) (hs : V ⊆ U) (hu : Cap.DefGraph S (U ×ˢ Ioo 0 1) u) :
    Cap.DefGraph S (V ×ˢ Ioo 0 1) u :=
  EnergyBands.graph_iff.mpr (S.defMap_subset (Nat.succ_pos _) hn
    (EnergyBands.graph_iff.mp hu) (EnergyBands.unit_domain hm hv)
    (image_mono (prod_mono_left hs)))

#print axioms restrict_graph

end DefinableGradient.Levels.WorkOrder
