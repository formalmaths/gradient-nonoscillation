module

public import DefinableGradient.CapSeparateGeometry

/-! # Derivatives of the metric in the Koszul formula -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Separation
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar Levels Choice EnergyBands FrameCalc FrameSmooth WithLp Barrier.NoReturn
variable (D : HessianData)
local notation "m₀" => D.C.m + 1
local notation "J₀" => (Set.prod D.O (Ioo (0 : ℝ) D.radius))
local notation "U₀" => (Cap.pair '' J₀)
local notation "G₀" => D.L.gbar
local notation "B₀" => (fun z : Point m₀ × ℝ ↦ D.tensor (Prod.fst z) (Prod.snd z))
local notation "γ₀" => (fun z : Point m₀ × ℝ ↦ deriv (fun r ↦ D.F (Prod.fst z,r)) (Prod.snd z))
local notation "ν₀" => (fun z : Point m₀ × ℝ ↦
  deriv (deriv (fun r ↦ D.F (Prod.fst z,r))) (Prod.snd z))
local notation "μ₀" => (fun z : Point m₀ × ℝ ↦ D.mixed (Prod.fst z) (Prod.snd z))
local notation "E₀" => (fun i : Fin m₀ ↦ (EuclideanSpace.single i (1 : ℝ) : Point m₀))
local notation "Γ₀" => Lift.correction D.L.gbar

/-- Lemma 5.19 (nri:separator, eq:cap-hessian).
Directional differentiation of each metric coefficient commutes
with the continuous linear entry evaluation. -/
theorem metric_partial (i j k : Fin m₀) :
    let f := fun y ↦ fderiv ℝ G₀ y (E₀ i) j k
    ContinuousOn f D.O ∧ D.C.S.DefScalar D.O f := by
  intro f
  obtain ⟨hc,hd⟩ := entry_data D (metric_data D).1 j k
  let L := (EuclideanSpace.proj (finProdFinEquiv (j,k)) :
    Point (m₀ * m₀) →L[ℝ] ℝ).comp (pack m₀ m₀)
  have he (M : Mat m₀) : L M = M j k := by
    change flatten M (finProdFinEquiv (j,k)) = _
    simp only [flatten,Equiv.symm_apply_apply]
  have h : EqOn f (fun x ↦ fderiv ℝ (fun y ↦ G₀ y j k) x (E₀ i)) D.O := by
    intro x hx
    have hh := (((metric_data D).1.1.contDiffAt (D.base.2.1.mem_nhds hx)).differentiableAt
      (by norm_num))
    dsimp only
    rw [show (fun y ↦ G₀ y j k) = L ∘ G₀ from funext fun y ↦ (he _).symm,
      L.fderiv_comp_left hh]
    exact (he _).symm
  refine ⟨((hc.continuousOn_fderiv_of_isOpen D.base.2.1 (by norm_num)).clm_apply
    (continuousOn_const (c := E₀ i))).congr h,?_⟩
  have hd' := Unary.direction_def D.base.2.1 hd (hc.of_le (by norm_num)) (E₀ i)
  unfold DefScalar DefMap at hd' ⊢
  refine Eq.mp (congrArg D.C.S.DefSet (image_congr ?_)) hd'
  exact fun x hx ↦ congrArg (fun a ↦ concatenate x (singletonCoord a)) (h hx).symm

/-- Lemma 5.19 (nri:separator, eq:cap-hessian).
Koszul's coordinate expression before applying the inverse metric. -/
theorem christoffel_entry (i j k : Fin m₀) :
    let d := fun x ↦ fderiv ℝ G₀ x
    let a := fun x ↦ (toEuclideanLin (d x (E₀ i)) (E₀ j) k +
      toEuclideanLin (d x (E₀ j)) (E₀ i) k -
      ⟪E₀ i,toEuclideanLin (d x (E₀ k)) (E₀ j)⟫) / 2
    ContinuousOn a D.O ∧ D.C.S.DefScalar D.O a := by
  intro d a
  have he (M : Mat m₀) (r l : Fin m₀) :
      toEuclideanLin M (E₀ r) l = M l r := by
    change (M *ᵥ Pi.single r 1) l = _
    rw [mulVec_single_one]
    rfl
  have hp (M : Mat m₀) : ⟪E₀ i,toEuclideanLin M (E₀ j)⟫ = M i j := by
    rw [EuclideanSpace.inner_single_left,he]
    simp
  unfold a
  simp only [hp,he,div_eq_mul_inv]
  obtain ⟨h₁,d₁⟩ := metric_partial D i k j
  obtain ⟨h₂,d₂⟩ := metric_partial D j k i
  obtain ⟨h₃,d₃⟩ := metric_partial D k i j
  exact ⟨((h₁.add h₂).sub h₃).mul continuousOn_const,
    mul_def (sub_def (sum_def d₁ d₂) d₃) (Barrier.NoReturn.const_def d₁ _)⟩

#print axioms metric_partial
#print axioms christoffel_entry

end DefinableGradient.Bands.Separation
