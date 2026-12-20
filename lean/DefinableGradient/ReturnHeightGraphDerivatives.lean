module

public import DefinableGradient.ReturnHeightGraphBorel

/-! # Height derivatives in the physical coordinates -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.Height
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands
open WithLp Central

variable {m : ℕ} {S : OMinimal} {V : Set ((Point m × ℝ) × ℝ)}
  {f : (Point m × ℝ) × ℝ → ℝ}

/-- Lemma 6.6 (nri:height, eq:height-regular). Definability of the
components of the gradient in the first coordinate block. -/
theorem horizontal_def (ho : IsOpen V) (hc : ContDiffOn ℝ 1 f V)
    (hd : DefHeight S V (singletonCoord ∘ f)) :
    DefHeight S V (fun z ↦ gradient (fun u ↦ f ((u,z.1.2),z.2)) z.1.1) := by
  apply height_iff.mpr
  apply BandCells.array_def (Nat.succ_pos _) (S.domain (height_iff.mp hd))
  intro i
  let w := EuclideanSpace.basisFun (Fin m) ℝ i
  let g := fun z : (Point m × ℝ) × ℝ ↦ gradient (fun u ↦ f ((u,z.1.2),z.2)) z.1.1 i
  have h : DefHeight S V (singletonCoord ∘ g) := by
    apply height_partial_def ho hc hd ((w,0),0)
    intro z hz
    have hj := ((hc.contDiffAt (ho.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
    have hcomp := hj.comp z.1.1 (((hasFDerivAt_id (𝕜 := ℝ) z.1.1).prodMk
      (hasFDerivAt_const z.1.2 z.1.1)).prodMk (hasFDerivAt_const z.2 z.1.1))
    unfold g
    erw [← EuclideanSpace.inner_basisFun_real,inner_gradient_left]
    exact DFunLike.congr_fun hcomp.fderiv w
  exact height_iff.mp h

/-- Lemma 6.6 (nri:height, eq:height-partials). The two final scalar
coordinate derivatives and the entire physical gradient row are definable. -/
theorem physical_derivatives (hm : 0 < m) (ho : IsOpen V) (hc : ContDiffOn ℝ 1 f V)
    (hd : DefHeight S V (singletonCoord ∘ f)) :
    DefHeight S V (singletonCoord ∘ (fun z ↦ deriv (fun r ↦ f ((z.1.1,r),z.2)) z.1.2)) ∧
    DefHeight S V (singletonCoord ∘ (fun z ↦ deriv (fun t ↦ f (z.1,t)) z.2)) ∧
    DefHeight S V (fun z ↦ heightGradient f z.1 z.2) := by
  have hh (z) (hz : z ∈ V) :=
    ((hc.contDiffAt (ho.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
  have hr : DefHeight S V
      (singletonCoord ∘ (fun z ↦ deriv (fun r ↦ f ((z.1.1,r),z.2)) z.1.2)) := by
    apply height_partial_def ho hc hd ((0,1),0)
    intro z hz
    exact ((hh z hz).comp_hasDerivAt z.1.2
      (((hasDerivAt_const z.1.2 z.1.1).prodMk (hasDerivAt_id' z.1.2)).prodMk
        (hasDerivAt_const z.1.2 z.2))).deriv
  refine ⟨hr,?_,?_⟩
  · apply height_partial_def ho hc hd (0,1)
    intro z hz
    exact ((hh z hz).comp_hasDerivAt z.2
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2))).deriv
  · exact height_iff.mpr (WorkOrder.binary_map (Nat.succ_pos _) hm one_pos
      (height_iff.mp (horizontal_def ho hc hd)) (height_iff.mp hr)
      concatenate (fun u v ↦ u.cat v))

#print axioms horizontal_def
#print axioms physical_derivatives

end DefinableGradient.Return.Height
