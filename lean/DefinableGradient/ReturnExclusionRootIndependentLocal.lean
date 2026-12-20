module

public import DefinableGradient.ReturnExclusionRootMiddle
import Mathlib.Tactic.Linarith

/-! # Proposition 6.8 (prop:return), inverting the placement on the inner annulus -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Bands Return Levels.Choice Levels.EnergyBands
local notation "𝔸" => Icc (1 / 2 : ℝ) 1
local notation "𝕍" => Icc (3 / 5 : ℝ) (9 / 10)
variable (A : Anchored)
    {W₆ W₇ W₈ : Set (Point A.m)} {g : Point A.m × ℝ → Point A.m × ℝ}

/-- Proposition 6.8 (prop:return), eq:return-independent. Apply
eq:return-inverted to the reference axis. The angular estimate and
the reverse triangle inequality put the inverse radius in 𝔸. Take
norms of the transverse coordinate to recover the radial placement. -/
theorem independent_local
    (ha : ∀ y ∈ A.W, ∀ z ∈ A.D, A.b (y, z) = A.b (y, ‖z‖ • A.e))
    (h₆ : W₆ ∈ A.family) {ε : ℝ} (hε : 0 < ε) :
    ∃ O ∈ A.family, ∀ x ∈ O, ∀ v ∈ 𝕍, ∃ z ∈ (A.W ∩ W₆) ×ˢ 𝔸,
      A.ζ z = (x, v * A.a x) ∧ |z.2 - v| ≤ ε := by
  let δ := min ε (1/20)
  have hd : δ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min hε (by norm_num),lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  obtain ⟨O,hO,htr⟩ := (inverted A).2 W₆ h₆ _ hd
  refine ⟨O,hO,?_⟩
  intro x hx v hv
  have hv' : ‖v • A.e‖ = v := by
    rw [norm_smul,Foot.axis_norm,mul_one,Real.norm_of_nonneg (by linarith [hv.1])]
  have hball : v • A.e ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,hv']
    linarith [hv.2]
  obtain ⟨⟨⟨y,w⟩,⟨hy,hw⟩,he⟩,hinv⟩ := htr x hx _ hball
  have hw' : w ∈ A.D := by
    rw [A.disk,Metric.mem_ball,dist_zero_right]
    rw [Metric.mem_closedBall,dist_zero_right] at hw
    linarith [A.hK]
  rw [← he,A.inverse.1 (show (y,w) ∈ A.W ×ˢ A.D from ⟨hy,hw'⟩)] at hinv
  have hnorm := abs_norm_sub_norm_le w (v • A.e)
  rw [hv'] at hnorm
  have hd' : |‖w‖ - v| ≤ δ := hnorm.trans hinv.2.2
  have hr : ‖w‖ ∈ 𝔸 := by
    have h := abs_le.mp (hd'.trans (min_le_right _ _))
    exact ⟨by linarith [h.1,hv.1],by linarith [h.2,hv.2]⟩
  have hi : ‖w‖ ∈ A.I := by
    rw [A.interval]
    exact ⟨by linarith [hr.1,A.hK],by linarith [hr.2,A.hK]⟩
  refine ⟨(y,‖w‖),⟨⟨hy,hinv.1⟩,hr⟩,?_,hd'.trans (min_le_left _ _)⟩
  rw [(A.lift.2.2 _ hy _ hw').2,Prod.mk.injEq] at he
  have hn := congrArg norm he.2
  rw [norm_smul,norm_smul,hv',Real.norm_of_nonneg (A.width.2.1 _ (A.baseW.1.1 hy)).le,
    Real.norm_of_nonneg (A.width.2.1 _ (hO.1 hx)).le,mul_comm (A.a x)] at hn
  rw [A.radial.2 y hy _ hi,← ha y hy _ hw',he.1,hn]

#print axioms independent_local

/-- Proposition 6.8 (prop:return), eq:return-independent. The slice
formula recovers θ for every unit vector from the same radial inverse. -/
theorem independent_axis
    (ha : ∀ y ∈ A.W, ∀ z ∈ A.D, A.b (y, z) = A.b (y, ‖z‖ • A.e))
    {y x : Point A.m} {R v : ℝ} (hy : y ∈ A.W) (hR : R ∈ 𝔸)
    (hz : A.ζ (y, R) = (x, v * A.a x)) :
    ∀ z : Point A.k, ‖z‖ = 1 → A.θ (y,R • z) = (x,(v * A.a x) • z) := by
  have hi : R ∈ A.I := by
    rw [A.interval]
    exact ⟨by linarith [hR.1,A.hK],by linarith [hR.2,A.hK]⟩
  rw [A.radial.2 y hy R hi,Prod.mk.injEq] at hz
  intro z h
  rw [chart_slice A ha hy hR h,DiskWork.diskFoot,hz.1,mul_comm R,hz.2]

#print axioms independent_axis

end DefinableGradient.Polar.Exclusion
