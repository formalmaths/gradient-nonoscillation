module

public import DefinableGradient.CapSeparateMixedPartial

/-! # Continuity and definability of the two label derivatives -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion.Hess
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Bands Bands.Separation Polar Levels Choice EnergyBands

variable (D : Band)
local notation "m₀" => D.C.m + 1
local notation "J₀" => (Set.prod D.O (Ioo (0 : ℝ) D.radius))
local notation "γ₀" => (fun z : Point m₀ × ℝ ↦ deriv (fun r ↦ D.F (Prod.fst z, r)) (Prod.snd z))
local notation "ν₀" => (fun z : Point m₀ × ℝ ↦
  deriv (deriv (fun r ↦ D.F (Prod.fst z, r))) (Prod.snd z))

/-- Proposition 6.8 (prop:return, eq:return-mixed). The energy derivative in
the label is a definable C¹ function of both variables. -/
theorem label_regular :
    ContDiffOn ℝ 1 γ₀ J₀ ∧ Cap.DefGraph D.C.S J₀ (singletonCoord ∘ γ₀) := by
  have ho : IsOpen J₀ := D.base.2.1.prod isOpen_Ioo
  have h : EqOn γ₀ (fun z ↦ fderiv ℝ D.F z (0, 1)) J₀ := by
    intro z hz
    exact (vertical ((D.regular.1.contDiffAt (ho.mem_nhds hz)).differentiableAt
      (by norm_num))).symm
  have hc : ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ D.F z (0, 1)) J₀ :=
    (D.regular.1.fderiv_of_isOpen ho
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffOn_const
  exact ⟨hc.congr h, graph_congr
    (partial_def ho (D.regular.1.of_le (by norm_num)) D.regular.2.1 (0, 1)) h⟩

/-- Proposition 6.8 (prop:return, eq:return-mixed). The second label derivative
is the vertical evaluation of the full differential of the first one. -/
theorem nu_vertical : EqOn ν₀ (fun z ↦ fderiv ℝ γ₀ z (0, 1)) J₀ := by
  have ho : IsOpen J₀ := D.base.2.1.prod isOpen_Ioo
  intro z hz
  exact (vertical (((label_regular D).1.contDiffAt (ho.mem_nhds hz)).differentiableAt
    one_ne_zero)).symm

/-- Proposition 6.8 (prop:return, eq:return-mixed). Joint continuity of ν. -/
theorem continuousNu : ContinuousOn ν₀ J₀ := by
  have ho : IsOpen J₀ := D.base.2.1.prod isOpen_Ioo
  exact (((label_regular D).1.continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply
    (continuousOn_const (c := (0, 1)))).congr (nu_vertical D)

/-- Proposition 6.8 (prop:return, eq:return-mixed). The concatenated graph of ν
is definable on the full open cylinder. -/
theorem definableNu : Cap.DefGraph D.C.S J₀ (singletonCoord ∘ ν₀) := by
  obtain ⟨hc, hd⟩ := label_regular D
  exact graph_congr (partial_def (D.base.2.1.prod isOpen_Ioo) hc hd (0, 1)) (nu_vertical D)

#print axioms label_regular
#print axioms nu_vertical
#print axioms continuousNu
#print axioms definableNu

end DefinableGradient.Polar.Exclusion.Hess
