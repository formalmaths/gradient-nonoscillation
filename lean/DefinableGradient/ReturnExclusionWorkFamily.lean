module

public import DefinableGradient.ReturnExclusionWorkVisits

/-! # A single chart for the pulled-back work and the section tests -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Return

open WidthVisits
variable (C : Excursions.Data) {a : Point C.m → ℝ} {U : Set (Point C.m)}
    (ha : a ∈ C.accessed) (hU : U ∈ C.baseFamily) (ho : IsOpen U)
    (hc : ContDiffOn ℝ 3 a U)

/-- Proposition 6.8 (prop:return, eq:return-width-domain). The same
restricted width as for the annular lift, with its specified collar. -/
abbrev workWidth :=
  width C ha (access C ha).1 hU ho hc (width_domain C ha hU ho hc).2.1

variable (A : Anchored) (hA : A.toDisk = unitDisk (workWidth C ha hU ho hc))
local notation "D₀" => unitVisits A hA

/-- Proposition 6.8 (prop:return, eq:return-work). The actual unit
visits satisfy the previous-rank bound from Setting 4.1. Their open
family is exactly the trace on the smooth width domain. -/
theorem work_family :
    (D₀).K = 1 ∧ previous (D₀).toWidth ∧ (D₀).family = {E ∈ C.baseFamily | E ⊆ U} :=
  ⟨rfl,⟨C.atLeastTwo,C.j,C.leDim,C.prev,C.rank⟩,
    family_eq C ha (access C ha).1 hU ho hc (width_domain C ha hU ho hc).2.1⟩

#print axioms workWidth
#print axioms work_family


end DefinableGradient.Polar.Exclusion
