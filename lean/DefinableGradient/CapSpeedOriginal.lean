module

public import DefinableGradient.CapSpeedStrict

/-! # Angular speed at a small ratio -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

/-- Lemma 5.14 (nri:speed). Angular speed at a small ratio. -/
theorem speed_original : SpeedStatement := by
  intro D y hy s hs z hz hf hu
  have hp := (Speed.angular D hy hs hz hf hu).1
  obtain ⟨ha,hb⟩ := Speed.separation D
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (D.L.a y))
  exact ((Speed.upper D hy hs hz hf hu).trans (mul_le_mul_of_nonneg_right ha hp.le)).trans_lt
    ((mul_lt_mul_of_pos_right hb hp).trans_le (Speed.lower D hy hs hz hf hu))

#print axioms speed_original

end DefinableGradient.Bands
