module

public import DefinableGradient.ReturnExclusionRowProject

/-! # The differentiability of the inverse-label row family -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

variable (D : CapData) (S : AtlasInput D → ℝ)
local notation "ℓ" => (D.C.m + 1)
local notation "κ" => D.C.k.val
variable {ν : Point D.C.k × ℝ} {ξ : Point D.C.m} {h : ℝ} {z : Point ℓ}
include ν
local notation "Z₀" => (Set.ofPred (fun p ↦ (ν, p) ∈ D.attained))
local notation "S₀" => (fun p ↦ S (ν, p))
local notation "X₀" => (rowDomain D S ν h ξ)
local notation "G₀" => (smoothDomain Z₀ S₀)
local notation "Y₀" => (fun p : ℝ × ℝ ↦ Lift.pair ξ (Prod.fst p * h))

/-- Proposition 6.8 (prop:return, eq:return-row-family).
Differentiate the smooth slice in its base variables and raise
the resulting covector with the inverse polar metric. -/
theorem raised_regular :
    ContDiffOn ℝ 1 (fun p : Point ℓ × ℝ ↦ toEuclideanLin (D.L.gbar p.1)⁻¹
      (gradient (fun w ↦ S (ν, w, p.2)) p.1)) G₀ := by
  obtain ⟨hs, ho, hf, _⟩ := smoothDomain_data Z₀ S₀
  have hgrad : ContDiffOn ℝ 1
      (fun p : Point ℓ × ℝ ↦ gradient (fun w ↦ S (ν, w, p.2)) p.1) G₀ := by
    have hc : ContDiffOn ℝ 1 (fderiv ℝ S₀) G₀ :=
      hf.fderiv_of_isOpen ho (by norm_num)
    apply ((InnerProductSpace.toDual ℝ (Point ℓ)).symm.toContinuousLinearEquiv.contDiff
      |>.comp_contDiffOn (hc.clm_comp (contDiffOn_const
        (c := ContinuousLinearMap.inl ℝ (Point ℓ) ℝ)))).congr
    intro p hp
    apply congrArg (InnerProductSpace.toDual ℝ (Point ℓ)).symm
    exact ContinuousLinearMap.ext (fun v ↦ (at_fixed
      ((hf.contDiffAt (ho.mem_nhds hp)).differentiableAt (by norm_num)) v).symm)
  have hg := (Comparison.metric_smooth D.C D.L).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hi := (contDiffOn_infty.mp (inverse_matrix_smooth ℓ) 1).comp hg
    (fun x hx ↦ ((Comparison.metric_bounds D.C D.L).1 x hx).2)
  have hu : MapsTo Prod.fst G₀ D.C.polarDomain := fun _ hp ↦ (hs hp).2.1
  exact (chartAction.contDiff.comp_contDiffOn (hi.comp contDiffOn_fst hu)).clm_apply hgrad

#print axioms raised_regular

#check @raised_regular

omit ν in
omit ν in
/-- Proposition 6.8 (prop:return, eq:return-row-domain, eq:return-row-graph).
Pull the inverse label and its raised gradient back to the two-variable
domain, then evaluate the prescribed row. -/
theorem row_regular (a : Point D.C.k × ℝ) (r : ℝ) (b : Point D.C.m) (w : Point (D.C.m + 1)) :
    IsOpen (rowDomain D S a r b) ∧
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ S (a, Lift.pair b (p.1 * r), p.2)) (rowDomain D S a r b) ∧
    ContDiffOn ℝ 1 (rowValue D S a r b w) (rowDomain D S a r b) := by
  let X := rowDomain D S a r b
  let Y := fun p : ℝ × ℝ ↦ Lift.pair b (p.1 * r)
  let F := fun p : ℝ × ℝ ↦ (Y p, p.2)
  let T := fun p : Point (D.C.m + 1) × ℝ ↦ S (a, p)
  let Z := {p | (a, p) ∈ D.attained}
  have hr : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (b, p.1 * r)) :=
    contDiff_const.prodMk (contDiff_fst.mul contDiff_const)
  have hc : ContDiff ℝ 1 Y := (Cover.patchSplit D.C.m).symm.contDiff.comp hr
  have hp : ContDiff ℝ 1 F := hc.prodMk contDiff_snd
  have hm : MapsTo F X (smoothDomain Z T) := fun _ ht ↦ ht.2
  obtain ⟨_, ho, hs, _⟩ := smoothDomain_data Z T
  have hq : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have ht := (hs.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp hp.contDiffOn hm
  refine ⟨hq.inter (ho.preimage hp.continuous), ht, ?_⟩
  have hu := (raised_regular D S (ν := a)).comp hp.contDiffOn hm
  have hv := projected_regular hc.contDiffOn hu
  have ht' : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ -(p.1 * r)) X :=
    (contDiffOn_fst.mul contDiffOn_const).neg
  have hinner := (contDiffOn_const (c := w)).inner ℝ hv
  exact ht'.mul hinner

#print axioms row_regular

end DefinableGradient.Polar.Exclusion
