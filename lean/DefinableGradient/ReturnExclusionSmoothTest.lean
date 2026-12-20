module

public import DefinableGradient.ReturnExclusionSmoothPartials

/-! # The first-order smoothness test on varying balls -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

namespace Smooth
variable {𝓢 : OMinimal} {p m k n : ℕ}

/-- Proposition 6.8 (prop:return, eq:return-smooth-domain). For any
finite order, test smoothness jointly in the parameter, center and
radius. The recursive test differentiates only in the variable block. -/
theorem regular_test {f : Point (p + m) → ℝ} (hm : 0 < m) (hf : 𝓢.DefScalar univ f)
    {a : Point n → Point p} {x : Point n → Point m}
    {r : Point n → ℝ} (hn : 0 < n) (ha : Tuple a) (hx : Tuple x) (hr : Term r) (j : ℕ) :
    Test 𝓢 (fun z ↦ ContDiffOn ℝ j (fun y ↦ f (concatenate (a z) y))
      (Metric.ball (x z) (r z))) := by
  induction j generalizing f with
  | zero =>
    apply iff_test (throughout hm
      (P := fun b y ↦ ContinuousAt (fun w ↦ f (concatenate b w)) y)
      (fun h hb hy ↦ continuous_test hm hf h hb hy) hn ha hx hr)
    intro z
    rw [Nat.cast_zero,contDiffOn_zero]
    exact ⟨fun h y hy ↦ (h y hy).continuousWithinAt,
      fun h y hy ↦ h.continuousAt (Metric.isOpen_ball.mem_nhds hy)⟩
  | succ j ih =>
    let b := EuclideanSpace.basisFun (Fin m) ℝ
    let d := fun i ↦ concatenate (0 : Point p) (b i)
    let g := fun i v (t : ℝ) ↦ f (v + t • d i)
    simp only [Nat.cast_succ]
    apply iff_test (P := fun z ↦ ∀ i, (∀ y ∈ Metric.ball (x z) (r z),
      DifferentiableAt ℝ (g i (concatenate (a z) y)) 0) ∧
      ContDiffOn ℝ j (fun y ↦ deriv (g i (concatenate (a z) y)) 0)
        (Metric.ball (x z) (r z)))
    · apply Test.all
      intro i
      obtain ⟨h₁,h₂⟩ := directional (Nat.add_pos_right _ hm) hf (d i)
      exact (throughout hm (P := fun c y ↦ DifferentiableAt ℝ (g i (concatenate c y)) 0)
        (fun h hc hy ↦ (hc.cat hy).mem h (Nat.add_pos_right _ hm) h₁) hn ha hx hr).conj (ih h₂)
    · exact fun z ↦ (regular_iff (f := f) (a z) Metric.isOpen_ball j).symm

#print axioms regular_test

end DefinableGradient.Polar.Exclusion.Smooth
