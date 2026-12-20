module

public import DefinableGradient.ReturnExclusionLiftData

/-! # Invertibility on the positive cylinder -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

/-- Proposition 6.8 (prop:return, eq:return-lift).
In the polar matrix the last coordinate is unchanged. On the
positive cylinder one therefore recovers the horizontal vector
from its scaled difference and the last coordinate. -/
theorem projection_det {m : ℕ} {y : Point (m + 1)} (hy : 0 < Lift.last y) :
    (rowProject y).det ≠ 0 := by
  have hi : Function.Injective (toEuclideanLin (rowProject y)) := by
    intro v w h
    rw [rowProject_apply,rowProject_apply] at h
    have hv := congrArg Lift.last h
    rw [(Lift.Annulus.projections _ _).2,(Lift.Annulus.projections _ _).2] at hv
    have hb := congrArg Lift.base h
    rw [(Lift.Annulus.projections _ _).1,(Lift.Annulus.projections _ _).1,hv] at hb
    have he : Lift.base v = Lift.base w := smul_right_injective _ hy.ne'
      (sub_left_inj.mp hb)
    have hr (x : Point (m + 1)) : Lift.pair (Lift.base x) (Lift.last x) = x :=
      (splitHomeo m).apply_symm_apply _
    exact (hr v).symm.trans ((congrArg₂ Lift.pair he hv).trans (hr w))
  have h : Function.Injective (rowProject y).mulVec := by
    intro v w hv
    have he : toEuclideanLin (rowProject y) (WithLp.toLp 2 v) =
        toEuclideanLin (rowProject y) (WithLp.toLp 2 w) := congrArg (WithLp.toLp 2) hv
    exact congrArg WithLp.ofLp (hi he)
  exact ((isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp h)).ne_zero

#print axioms projection_det

end DefinableGradient.Polar.Exclusion
