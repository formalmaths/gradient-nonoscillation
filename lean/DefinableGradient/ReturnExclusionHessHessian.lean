module

public import DefinableGradient.ReturnExclusionHessConnection
public import DefinableGradient.ReturnExclusionHessData

/-! # Regularity of the horizontal covariant Hessian -/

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
local notation "B₀" => (fun z : Point m₀ × ℝ ↦ tensor D (Prod.fst z) (Prod.snd z))
local notation "γ₀" => (fun z : Point m₀ × ℝ ↦ deriv (fun r ↦ D.F (Prod.fst z, r)) (Prod.snd z))
local notation "ν₀" => (fun z : Point m₀ × ℝ ↦
  deriv (deriv (fun r ↦ D.F (Prod.fst z, r))) (Prod.snd z))
local notation "μ₀" => (fun z : Point m₀ × ℝ ↦ mixed D (Prod.fst z) (Prod.snd z))
local notation "E₀" => (fun i : Fin m₀ ↦ (EuclideanSpace.single i (1 : ℝ) : Point m₀))
local notation "Γ₀" => Lift.correction D.L.gbar

/-- Proposition 6.8 (prop:return, eq:return-hessian).
Evaluate the first derivative on the Christoffel correction by its
coordinate sum. All terms are continuous and definable. -/
theorem first_term (i j : Fin m₀) :
    let g := fun z : Point m₀ × ℝ ↦
      fderiv ℝ (fun y ↦ D.F (y, z.2)) z.1 (Γ₀ z.1 (E₀ i) (E₀ j))
    ContinuousOn g J₀ ∧ D.C.S.DefScalar U₀ (g ∘ readPair) := by
  intro g
  let f := fun k (z : Point m₀ × ℝ) ↦ Γ₀ z.1 (E₀ i) (E₀ j) k *
    fderiv ℝ (fun y ↦ D.F (y, z.2)) z.1 (E₀ k)
  have he : g = fun z ↦ ∑ k, f k z := by
    funext z
    let e := EuclideanSpace.basisFun (Fin m₀) ℝ
    have h := congrArg (fderiv ℝ (fun y ↦ D.F (y, z.2)) z.1)
      (e.sum_repr (Γ₀ z.1 (E₀ i) (E₀ j)))
    simpa only [map_sum, map_smul, smul_eq_mul, e, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply] using h.symm
  rw [he]
  constructor
  · apply continuousOn_finsetSum (f := f)
    intro k _
    exact (((connection_data D i j k).1.comp continuousOn_fst
      (show MapsTo Prod.fst J₀ D.O from fun _ hz ↦ hz.1))).mul (horizontal D (E₀ k)).1.continuousOn
  · apply sum_coeff (f := fun k ↦ f k ∘ readPair)
    intro k
    exact mul_def (cylinder_coeff D (connection_data D i j k).2)
      (graph_iff.mp (horizontal D (E₀ k)).2)

/-- Proposition 6.8 (prop:return, eq:return-hessian).
The second base derivative is the horizontal derivative of the
corresponding first partial. Subtract the connection term. -/
theorem hessian_data (i j : Fin m₀) :
    let h := fun z : Point m₀ × ℝ ↦ hessian G₀ (fun y ↦ D.F (y, z.2)) z.1 i j
    ContinuousOn h J₀ ∧ D.C.S.DefScalar U₀ (h ∘ readPair) := by
  intro h
  have ho : IsOpen J₀ := D.base.2.1.prod isOpen_Ioo
  let H := fun z : Point m₀ × ℝ ↦ fderiv ℝ (fun y ↦ D.F (y, z.2)) z.1 (E₀ j)
  let w := fun z : Point m₀ × ℝ ↦ fderiv ℝ (fun x ↦ H (x, z.2)) z.1 (E₀ i)
  obtain ⟨hc, hd⟩ := horizontal D (E₀ j)
  have he : EqOn w (fun z ↦ fderiv ℝ H z (E₀ i, 0)) J₀ :=
    fun z hz ↦ (at_fixed ((hc.contDiffAt (ho.mem_nhds hz)).differentiableAt
      one_ne_zero) (E₀ i)).symm
  have hw : ContinuousOn w J₀ :=
    ((hc.continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply
      (continuousOn_const (c := (E₀ i, 0)))).congr he
  have hw' : D.C.S.DefScalar U₀ (w ∘ readPair) :=
    graph_iff.mp (graph_congr (partial_def ho hc hd (E₀ i, 0)) he)
  obtain ⟨h₁, h₂⟩ := first_term D i j
  exact ⟨hw.sub h₁, sub_def hw' h₂⟩

#print axioms first_term
#print axioms hessian_data

end DefinableGradient.Polar.Exclusion.Hess
