module

public import DefinableGradient.ReturnExclusionRegular
public import DefinableGradient.CapSeparateMixedPartial
public import DefinableGradient.NoReturnError
public import DefinableGradient.ReturnExclusionBandGraph

/-! # Derivatives of the comparison band in the regular-set estimate -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

namespace Regular

open Bands.Separation Levels.WorkOrder

variable (D : CapData)
local notation "ℓ" => (D.C.m + 1)
variable {R : Point (D.C.m + 1) → Mat (D.C.m + 1)}
    {F : Point (D.C.m + 1) × ℝ → ℝ} {O : Set (Point (D.C.m + 1))}
    {ρ : ℝ}
local notation "J₀" => (Set.prod O (Ioo (0 : ℝ) ρ))
local notation "δ₀" => (fun z : Point ℓ × ℝ ↦ deriv (fun r ↦ F (Prod.fst z, r)) (Prod.snd z))
local notation "α₀" => (fun z : Point ℓ × ℝ ↦ gradient (fun u ↦ F (u, Prod.snd z)) (Prod.fst z))

/-- Proposition 6.8 (prop:return, eq:return-rows).
The partial derivatives in the radius label and in the polar base
are C¹ and definable in the joint variables on the open band. -/
theorem partials (ho : IsOpen O) (hc : ContDiffOn ℝ 2 F J₀)
    (hd : Cap.DefGraph D.C.S J₀ (singletonCoord ∘ F)) :
    ContDiffOn ℝ 1 δ₀ J₀ ∧ Cap.DefGraph D.C.S J₀ (singletonCoord ∘ δ₀) ∧
    ContDiffOn ℝ 1 α₀ J₀ ∧ Cap.DefGraph D.C.S J₀ α₀ := by
  have hop : IsOpen J₀ := ho.prod isOpen_Ioo
  have hc' := hc.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hF := hc.fderiv_of_isOpen hop (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have h : EqOn δ₀ (fun z ↦ fderiv ℝ F z (0, 1)) J₀ := by
    intro z hz
    exact (vertical ((hc'.contDiffAt (hop.mem_nhds hz)).differentiableAt one_ne_zero)).symm
  refine ⟨(hF.clm_apply contDiffOn_const).congr h,
    graph_congr (partial_def hop hc' hd (0, 1)) h, ?_, ?_⟩
  · apply ((InnerProductSpace.toDual ℝ (Point ℓ)).symm.toContinuousLinearEquiv.contDiff
      |>.comp_contDiffOn (hF.clm_comp (contDiffOn_const
        (c := ContinuousLinearMap.inl ℝ (Point ℓ) ℝ)))).congr
    intro z hz
    apply congrArg (InnerProductSpace.toDual ℝ (Point ℓ)).symm
    exact ContinuousLinearMap.ext (fun v ↦ (at_fixed
      ((hc'.contDiffAt (hop.mem_nhds hz)).differentiableAt one_ne_zero) v).symm)
  · apply graph_iff.mpr
    apply Levels.BandCells.array_def (Nat.succ_pos _) (D.C.S.domain (graph_iff.mp hd))
    intro i
    let e := EuclideanSpace.basisFun (Fin ℓ) ℝ i
    let g := fun z : Point ℓ × ℝ ↦ α₀ z i
    have hg : Cap.DefGraph D.C.S J₀ (singletonCoord ∘ g) := by
      apply graph_congr (partial_def hop hc' hd (e, 0))
      intro z hz
      have h' := (hc'.contDiffAt (hop.mem_nhds hz)).differentiableAt one_ne_zero
      unfold g
      erw [← EuclideanSpace.inner_basisFun_real, inner_gradient_left]
      exact (at_fixed h' e).symm
    exact graph_iff.mp hg

#print axioms partials

end DefinableGradient.Polar.Exclusion.Regular
