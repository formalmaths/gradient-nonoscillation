module

public import DefinableGradient.ReturnExclusionHessData
public import DefinableGradient.NoReturnError

/-! # Continuity and definability of the scaled mixed covector -/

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
local notation "μ₀" => (fun z : Point m₀ × ℝ ↦ mixed D (Prod.fst z) (Prod.snd z))

/-- Proposition 6.8 (prop:return, eq:return-mixed). The horizontal restriction
of the full differential of the first label derivative varies continuously.
Raise it in the Euclidean coordinates and scale by the last coordinate. -/
theorem continuousMu : ContinuousOn μ₀ J₀ := by
  have ho : IsOpen J₀ := D.base.2.1.prod isOpen_Ioo
  have hc := (label_regular D).1.continuousOn_fderiv_of_isOpen ho le_rfl
  let π := (EuclideanSpace.proj (Fin.last D.C.m) : Point m₀ →L[ℝ] ℝ)
  apply (π.continuous.comp_continuousOn continuousOn_fst).smul
  apply ((InnerProductSpace.toDual ℝ (Point m₀)).symm.continuous.comp_continuousOn
    (hc.clm_comp (continuousOn_const (c := ContinuousLinearMap.inl ℝ (Point m₀) ℝ)))).congr
  intro z hz
  apply congrArg (InnerProductSpace.toDual ℝ (Point m₀)).symm
  apply ContinuousLinearMap.ext
  intro v
  exact (at_fixed (((label_regular D).1.contDiffAt (ho.mem_nhds hz)).differentiableAt
    one_ne_zero) v).symm

/-- Proposition 6.8 (prop:return, eq:return-mixed). The scalar factor of
the mixed covector is the last coordinate of the packed base block. -/
theorem mixed_radius_def :
    D.C.S.DefScalar (Cap.pair '' J₀) (fun x ↦ Lift.last (readPair x).1) := by
  have hd := D.C.S.domain (graph_iff.mp D.regular.2.1)
  have hn := Nat.succ_pos m₀
  have h := first (m₀+1) 1
  apply scalar_of_test
  exact (h.mem (Nat.succ_pos _) hn hd).conj ((second (m₀+1) 1 0).eq
    (h ((Fin.last D.C.m).castAdd 1)) D.C.S)

/-- Proposition 6.8 (prop:return, eq:return-mixed). Each component of μ is
the product of the radius and a horizontal derivative of the first label
derivative. Assemble the component graphs on the exact cylinder. -/
theorem definableMu : Cap.DefGraph D.C.S J₀ μ₀ := by
  have ho : IsOpen J₀ := D.base.2.1.prod isOpen_Ioo
  obtain ⟨hc, hd⟩ := label_regular D
  apply graph_iff.mpr
  apply BandCells.array_def (Nat.succ_pos _) (D.C.S.domain (graph_iff.mp hd))
  intro i
  let e := EuclideanSpace.basisFun (Fin m₀) ℝ i
  let g := fun z : Point m₀ × ℝ ↦ gradient (fun x ↦ γ₀ (x, z.2)) z.1 i
  have hg : Cap.DefGraph D.C.S J₀ (singletonCoord ∘ g) := by
    apply graph_congr (partial_def ho hc hd (e, 0))
    intro z hz
    have h := (hc.contDiffAt (ho.mem_nhds hz)).differentiableAt one_ne_zero
    unfold g
    erw [← EuclideanSpace.inner_basisFun_real, inner_gradient_left]
    exact (at_fixed h e).symm
  have h : D.C.S.DefScalar (Cap.pair '' J₀) (g ∘ readPair) := graph_iff.mp hg
  exact Barrier.NoReturn.mul_def (mixed_radius_def D) h

#print axioms continuousMu
#print axioms mixed_radius_def
#print axioms definableMu

end DefinableGradient.Polar.Exclusion.Hess
