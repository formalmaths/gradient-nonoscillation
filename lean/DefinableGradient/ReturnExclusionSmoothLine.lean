module

public import DefinableGradient.ReturnExclusionInverseDomain
public import DefinableGradient.GenericSmooth

/-! # Definable full-domain directional derivatives -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

namespace Smooth
variable {𝓢 : OMinimal} {p m k n : ℕ}

/-- Proposition 6.8 (prop:return, eq:return-balls). Extend a graph
by zero for first-order tests. It agrees with the given function on
each ball in the attained fiber. -/
theorem extension {A : Set (Point n)} {f : Point n → ℝ} (hn : 0 < n)
    (ha : 𝓢.DefSet A) (hf : 𝓢.DefScalar A f) :
    𝓢.DefScalar univ (A.indicator f) := by
  have hd := Nat.succ_pos n
  apply scalar_of_test
  apply iff_test ((scalar hf hd hn (first n 1) (second n 1 0)).disj
    (((first n 1).mem hd hn ha).neg.conj ((second n 1 0).eq (Formula.const 0) 𝓢)))
  intro t
  by_cases h : fstCoord n 1 t ∈ A <;> simp [h]

/-- Proposition 6.8 (prop:return, eq:return-smooth-domain). Test
existence of the partial in a fixed direction, and its graph with
the calculus convention of zero where it does not exist. -/
theorem directional {f : Point n → ℝ} (hn : 0 < n) (hf : 𝓢.DefScalar univ f)
    (d : Point n) :
    𝓢.DefSet {z | DifferentiableAt ℝ (fun t : ℝ ↦ f (z + t • d)) 0} ∧
    𝓢.DefScalar univ (fun z ↦ deriv (fun t : ℝ ↦ f (z + t • d)) 0) := by
  have hg {k : ℕ} (hk : 0 < k) {x : Point k → Point n} {l : Point k → ℝ}
      (hx : Tuple x) (hl : Term l) :
      Test 𝓢 (fun z ↦ HasDerivAt (fun t : ℝ ↦ f (x z + t • d)) (l z) 0) := by
    apply iff_test (Generic.line_graph hn isOpen_univ hf d hk hx hl)
    intro z
    exact and_iff_right (mem_univ _)
  let A := {z | DifferentiableAt ℝ (fun t : ℝ ↦ f (z + t • d)) 0}
  have ha : 𝓢.DefSet A := by
    apply iff_test (exists_real hn (P := fun x l ↦
      HasDerivAt (fun t : ℝ ↦ f (x + t • d)) l 0)
      (hg (Nat.succ_pos n) (first n 1) (second n 1 0)))
    intro x
    exact ⟨fun ⟨_,h⟩ ↦ h.differentiableAt,fun h ↦ ⟨_,DifferentiableAt.hasDerivAt h⟩⟩
  refine ⟨ha,?_⟩
  apply scalar_of_test
  apply iff_test ((hg (Nat.succ_pos n) (first n 1) (second n 1 0)).disj
    (((first n 1).mem (Nat.succ_pos n) hn ha).neg.conj ((second n 1 0).eq (Formula.const 0) 𝓢)))
  intro z
  constructor
  · rintro (h|⟨h,hz⟩)
    · exact ⟨mem_univ _,h.deriv.symm⟩
    · exact ⟨mem_univ _,hz.trans (deriv_zero_of_not_differentiableAt h).symm⟩
  rintro ⟨_,hz⟩
  by_cases h : fstCoord n 1 z ∈ A
  · exact Or.inl (hz.symm ▸ DifferentiableAt.hasDerivAt h)
  · exact Or.inr ⟨h,hz.trans (deriv_zero_of_not_differentiableAt h)⟩

#print axioms extension
#print axioms directional

end DefinableGradient.Polar.Exclusion.Smooth
