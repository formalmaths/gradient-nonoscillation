module

public import DefinableGradient.WorkSquareYoung

/-! # The work denominator on a visited level -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkSquare
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Reserve) {z : Point C.m × Point C.k} {E : ℝ}

/-- Lemma 3.28 (lem:work-square, eq:reserve, eq:work-divided),
the lower and upper bounds on the denominator on every visited level. -/
theorem denominator (hz : z ∈ C.visits C.V) (he : E = C.H z) :
    0 ≤ C.a z.1 * C.P (z.1, E) ∧
    C.a z.1 * C.P (z.1, E) ≤ C.μ (z.1, E) ∧
    C.μ (z.1, E) ≤ C.sq z + C.a z.1 * C.P (z.1, E) := by
  obtain ⟨_,_,hy,_,hr,_⟩ := actual C hz he
  have ha := C.width.2.1 _ hy
  obtain ⟨_,hP,hμ⟩ := C.reserve _ hr
  have hs := (C.square z hz E he).1
  have hu := (bounds C hz he).2.2.2
  have hw : 0 ≤ C.a z.1 * C.P (z.1,E) := by rw [hP]; positivity
  have hm : 0 ≤ C.μ (z.1,E) := by rw [hμ]; positivity
  have hsq : C.μ (z.1,E) ^ 2 = ‖C.Astar (z.1,E)‖ ^ 2 + (C.a z.1 * C.P (z.1,E)) ^ 2 := by
    rw [hμ,Real.sq_sqrt (by positivity)]
  refine ⟨hw,?_,?_⟩
  · rw [← sq_le_sq₀ hw hm,hsq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [← sq_le_sq₀ hm (add_nonneg hs hw),hsq]
    linarith only [(sq_le_sq₀ (norm_nonneg _) hs).mpr hu,mul_nonneg hs hw]

#print axioms denominator

end DefinableGradient.Levels.WorkSquare
