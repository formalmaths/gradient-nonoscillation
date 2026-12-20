module

public import DefinableGradient.CapSeparateGeometry

/-! # The metric coefficients before the boundary sections are chosen -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion.Hess
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Bands Bands.Separation Polar Levels Choice EnergyBands
open FrameCalc FrameSmooth WithLp Barrier.NoReturn
variable (D : Band)
local notation "m₀" => D.C.m + 1
local notation "J₀" => (Set.prod D.O (Ioo (0 : ℝ) D.radius))
local notation "U₀" => (Cap.pair '' J₀)
local notation "G₀" => D.L.gbar
local notation "γ₀" => (fun z : Point m₀ × ℝ ↦ deriv (fun r ↦ D.F (Prod.fst z, r)) (Prod.snd z))
local notation "ν₀" => (fun z : Point m₀ × ℝ ↦
  deriv (deriv (fun r ↦ D.F (Prod.fst z, r))) (Prod.snd z))
local notation "E₀" => (fun i : Fin m₀ ↦ (EuclideanSpace.single i (1 : ℝ) : Point m₀))
local notation "Γ₀" => Lift.correction D.L.gbar

/-- Proposition 6.8 (prop:return, eq:return-hessian).
Restrict the metric to O. Positive definiteness gives its definable,
continuous inverse, also on the entire O. -/
theorem metric_data :
    (ContDiffOn ℝ 2 G₀ D.O ∧ MDef D.C.S D.O G₀) ∧
    (ContDiffOn ℝ 2 (fun x ↦ (G₀ x)⁻¹) D.O ∧ MDef D.C.S D.O (fun x ↦ (G₀ x)⁻¹)) := by
  have hm := Nat.succ_pos D.C.m
  have hO := ((polar_tests_original D.C).1.members _ D.base.1).2
  have hi : D.O ⊆ D.C.polarDomain := fun _ h ↦ (D.base.2.2 h).1
  have ht := (Comparison.metric_smooth D.C D.L).mono hi
  have hd : MDef D.C.S D.O G₀ := D.C.S.defMap_subset hm (Nat.mul_pos hm hm)
    (Comparison.metric_def D.C D.L) hO hi
  have hp := fun x hx ↦ ((Comparison.metric_bounds D.C D.L).1 x (hi hx)).2
  exact ⟨⟨ht, hd⟩, ((contDiffOn_infty.mp (inverse_matrix_smooth m₀) 2).comp ht hp),
    hd.inv hm hm (fun x hx ↦ (hp x hx).det_pos.ne')⟩

/-- Proposition 6.8 (prop:return, eq:return-hessian).
The entries of a matrix field are linear projections of its flattened array. -/
theorem entry_data {A : Point m₀ → Mat m₀} (h : ContDiffOn ℝ 2 A D.O ∧ MDef D.C.S D.O A)
    (i j : Fin m₀) :
    ContDiffOn ℝ 2 (fun y ↦ A y i j) D.O ∧ D.C.S.DefScalar D.O (fun y ↦ A y i j) := by
  have hm := Nat.succ_pos D.C.m
  let k := finProdFinEquiv (i, j)
  let L := (EuclideanSpace.proj k : Point (m₀ * m₀) →L[ℝ] ℝ).comp (pack m₀ m₀)
  have he : L ∘ A = fun y ↦ A y i j := by
    funext y
    change flatten (A y) (finProdFinEquiv (i, j)) = _
    simp only [flatten, Equiv.symm_apply_apply]
  rw [← he]
  exact ⟨L.contDiff.comp_contDiffOn h.1, RankAux.coord_def hm (Nat.mul_pos hm hm) h.2 k⟩

#print axioms metric_data
#print axioms entry_data

end DefinableGradient.Polar.Exclusion.Hess
