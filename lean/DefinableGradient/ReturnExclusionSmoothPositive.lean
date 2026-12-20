module

public import DefinableGradient.ReturnExclusionSmoothBall

/-! # The joint positive smoothness test -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

namespace Smooth
variable {𝓢 : OMinimal} {p m k n : ℕ}

/-- Proposition 6.8 (prop:return, eq:return-smooth-domain). In the
joint variables, quantify a positive ball radius and test the sign
of the partial derivative in the energy direction. -/
theorem positive_test {A : Set (Point (p + m))} {f : Point (p + m) → ℝ} (hm : 0 < m)
    (ha : 𝓢.DefSet A) (hf : 𝓢.DefScalar univ f) (d : Point m) :
    𝓢.DefSet {z | (∃ r : ℝ, 0 < r ∧
      (∀ w ∈ Metric.ball (Formula.last p m z) r, concatenate (fstCoord p m z) w ∈ A) ∧
      ContDiffOn ℝ 2 (fun y ↦ f (concatenate (fstCoord p m z) y))
        (Metric.ball (Formula.last p m z) r)) ∧
      0 < deriv (fun t : ℝ ↦ f (z + t • concatenate (0 : Point p) d)) 0} := by
  have hn := Nat.add_pos_right p hm
  have h := (directional hn hf (concatenate (0 : Point p) d)).2
  apply Test.conj
  · apply exists_real hn
    have hp := (first p m).lift 1
    have hx := (second p m).lift 1
    have hr := second (p+m) 1 0
    refine ((Formula.const 0).lt hr 𝓢).conj (Test.conj ?_ ?_)
    · exact throughout hm (P := fun b y ↦ concatenate b y ∈ A)
        (fun hk hb hy ↦ (hb.cat hy).mem hk hn ha) (Nat.succ_pos _) hp hx hr
    · simpa only [Nat.cast_ofNat] using regular_test hm hf (Nat.succ_pos _) hp hx hr 2
  · apply iff_test (exists_real hn (P := fun z t ↦
      (z ∈ univ ∧ t = deriv (fun u : ℝ ↦ f (z + u • concatenate (0 : Point p) d)) 0) ∧ 0 < t)
      ((scalar h (Nat.succ_pos _) hn (first _ _) (second _ _ 0)).conj
        ((Formula.const 0).lt (second _ _ 0) 𝓢)))
    exact fun _ ↦ ⟨by rintro ⟨_,⟨_,rfl⟩,h'⟩; exact h',fun h' ↦ ⟨_,⟨mem_univ _,rfl⟩,h'⟩⟩

#print axioms positive_test

end DefinableGradient.Polar.Exclusion.Smooth
