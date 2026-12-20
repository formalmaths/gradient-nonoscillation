module

public import DefinableGradient.ReturnExclusionSmoothContinuity

/-! # Higher smoothness via coordinate lines in the energy fiber -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

namespace Smooth
variable {𝓢 : OMinimal} {p m k n : ℕ}

/-- Proposition 6.8 (prop:return, eq:return-smooth-domain). Moving in
a fixed direction of the variable block keeps the parameter fixed. -/
theorem translate (a : Point p) (x d : Point m) (t : ℝ) :
    concatenate a x + t • concatenate (0 : Point p) d = concatenate a (x + t • d) := by
  let L := (unpack p m).symm.toContinuousLinearMap
  change L (a,x) + t • L (0,d) = L (a,x + t • d)
  rw [← map_smul,← map_add]
  congr 1
  exact Prod.ext (by simp) rfl

/-- Proposition 6.8 (prop:return, eq:return-smooth-domain).
On an open set in a fiber, smoothness of order n+1 means that all
coordinate derivatives exist and are smooth of order n. -/
theorem regular_iff {f : Point (p + m) → ℝ} (a : Point p) {B : Set (Point m)}
    (ho : IsOpen B) (n : ℕ) :
    let b := EuclideanSpace.basisFun (Fin m) ℝ
    let g := fun x ↦ f (concatenate a x)
    let h := fun i x (t : ℝ) ↦ f (concatenate a x + t • concatenate (0 : Point p) (b i))
    ContDiffOn ℝ (↑n + 1) g B ↔ ∀ i, (∀ x ∈ B, DifferentiableAt ℝ (h i x) 0) ∧
      ContDiffOn ℝ n (fun x ↦ deriv (h i x) 0) B := by
  intro b g h
  have he (i) (x) : h i x = fun t : ℝ ↦ g (x + t • b i) := by
    funext t
    exact congrArg f (translate a x (b i) t)
  constructor
  · intro hc i
    have hd (x) (hx : x ∈ B) : HasDerivAt (h i x) (fderiv ℝ g x (b i)) 0 := by
      have hl : HasDerivAt (fun t : ℝ ↦ x + t • b i) (b i) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (b i)).const_add x
      have hg : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • b i) := by
        rw [zero_smul,add_zero]
        exact ((hc.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
      rw [he]
      exact hg.comp_hasDerivAt 0 hl
    have hdc : ContDiffOn ℝ n (fderiv ℝ g) B := hc.fderiv_of_isOpen ho le_rfl
    exact ⟨fun x hx ↦ (hd x hx).differentiableAt,
      (hdc.clm_apply (contDiffOn_const (c := b i))).congr fun x hx ↦ (hd x hx).deriv⟩
  · intro hd
    apply Generic.smooth_succ (n := n) (d := fun i x ↦ deriv (h i x) 0) ho
      (fun i ↦ (hd i).2)
    intro i x hx
    rw [show (fun t : ℝ ↦ g (x + t • EuclideanSpace.basisFun (Fin m) ℝ i)) = h i x
      from (he i x).symm]
    exact ((hd i).1 x hx).hasDerivAt

#print axioms translate
#print axioms regular_iff

end DefinableGradient.Polar.Exclusion.Smooth
