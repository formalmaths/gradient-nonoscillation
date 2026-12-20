module

public import DefinableGradient.ClockEnergy
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # The signed potential on the physical domain -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Observations.Clock
open Matrix AbsolutelyContinuousOnInterval

variable (C : Clock) {z : ℝ}

/-- Corollary 8.2 (nri:clocks).
The signed potential G = zF is definable and C¹. Its Euclidean gradient
is z∇F, and its negative metric gradient is exactly the oriented field. -/
theorem scaled_potential (hz : z ∈ C.Z) :
    let G := fun w ↦ z * C.F w
    ContDiffOn ℝ 1 G C.U ∧ C.S.DefScalar C.U G ∧
      (∀ w, gradient G w = z • gradient C.F w) ∧
      ∀ w ∈ C.U, z • C.X w = -metricGradient C.M G w := by
  intro G
  have hg (w : Point C.n) : gradient G w = z • gradient C.F w := by
    unfold G
    rcases C.hZ.2 z hz with rfl | rfl
    · have hneg : gradient (-C.F) = -gradient C.F := by
        funext x
        simp only [gradient, fderiv_neg, map_neg, Pi.neg_apply]
      simp only [neg_one_mul, neg_one_smul]
      exact congrFun hneg w
    · simp
  refine ⟨C.hF.1.const_smul z, C.S.defScaled (n := C.n) C.hF.2 z, hg, ?_⟩
  intro w hw
  rw [(C.fields.2.2 _ hw).1, smul_neg, metricGradient, metricGradient, hg, map_smul]

#print axioms scaled_potential

end DefinableGradient.Observations.Clock
