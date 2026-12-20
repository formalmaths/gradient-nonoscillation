module

public import DefinableGradient.BlockRanks
public import DefinableGradient.DefinableProjection

/-! # Restricting the chart to the half-radius ball -/
@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.BlockRanks.ReducedChart

variable (C : ReducedChart)

/-- Theorem 2.22 (eq:return-restricted). Base points whose graph lies in the smaller ball. -/
def W := {u ∈ C.chart.U | ‖C.chart.P u‖ < C.ε / 2}

/-- Theorem 2.22 (eq:return-restricted). Distance to the new complement, capped at one. -/
def Δ (u : Point C.m) := sInf (insert 1 ((fun y ↦ ‖u - y‖) '' C.Wᶜ))

#print axioms W
#print axioms Δ

/-- Theorem 2.22 (eq:return-restricted). The restricted base is open. -/
theorem open_W : IsOpen C.W := by
  exact C.chart.position.2.1.continuousOn.norm.isOpen_inter_preimage
    C.chart.domains.1 isOpen_Iio

/-- Theorem 2.22 (eq:return-restricted). The restricted base is definable. -/
theorem def_W : C.S.DefSet C.W := by
  have h := C.S.defSet_ball_preimage C.chart.position.1 0 _ (half_pos C.flow.hε.1)
  have he : C.W = C.chart.U ∩ C.chart.P ⁻¹' Metric.ball 0 (C.ε / 2) := by
    ext u
    simp only [W, mem_ofPred_eq, mem_inter_iff, mem_preimage, Metric.mem_ball, dist_zero_right]
  rwa [he]

/-- Theorem 2.22 (eq:return-restricted). A ball in the restricted open set gives
a positive lower bound even when its complement is empty. -/
theorem distance (u : Point C.m) (hu : u ∈ C.W) :
    C.Δ u ∈ Ioc (0 : ℝ) 1 ∧ C.Δ u ≤ C.chart.δ u := by
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp C.open_W u hu
  let B := insert (1 : ℝ) ((fun y ↦ ‖u - y‖) '' C.Wᶜ)
  have hmin : min 1 r ∈ lowerBounds B := by
    rintro z (rfl | ⟨y, hy, rfl⟩)
    · exact min_le_left _ _
    · refine (min_le_right _ _).trans (le_of_not_gt ?_)
      intro h
      exact hy (hs (Metric.mem_ball.mpr (by rwa [dist_comm, dist_eq_norm])))
  have hb : BddBelow B := ⟨_, hmin⟩
  refine ⟨⟨(lt_min zero_lt_one hr).trans_le (le_csInf (Set.insert_nonempty _ _) hmin),
    csInf_le hb (mem_insert _ _)⟩, ?_⟩
  rw [C.chart.dist_eq u hu.1]
  apply le_csInf (Set.insert_nonempty _ _)
  rintro z (rfl | ⟨y, hy, rfl⟩)
  · exact csInf_le hb (mem_insert _ _)
  · exact csInf_le hb (mem_insert_of_mem _ ⟨y, fun hw ↦ hy hw.1, rfl⟩)

#print axioms open_W
#print axioms def_W
#print axioms distance

end DefinableGradient.BlockRanks.ReducedChart
