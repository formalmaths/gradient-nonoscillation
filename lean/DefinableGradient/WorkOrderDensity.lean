module

public import DefinableGradient.WorkOrderDenominator

/-! # The work density on the full open band -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Reserve) {e : Point C.m × ℝ → ℝ} {σ : Point C.m × ℝ → Point C.k}
  {M : ℝ} {y : Point C.m} {v : ℝ}

open EnergyBands Choice FrameCalc

/-- Theorem 3.32 (nri:tilted:order, eq:work-kernel).
The actual density for each band meets all three hypotheses of 3.29. -/
theorem kernel_density (he : ContDiffOn ℝ 2 e (C.V ×ˢ Ioo 0 1))
    (hd : Cap.DefGraph C.S (C.V ×ˢ Ioo 0 1) (singletonCoord ∘ e))
    (hf : ContDiffOn ℝ 2 (fun z ↦ C.f (z.1, e z)) (C.V ×ˢ Ioo (0 : ℝ) 1))
    (hc : ∀ y ∈ C.V, ∀ v ∈ Ioo 0 1, (y, e (y, v)) ∈ C.levelsV ∧
      ‖deriv (fun t ↦ σ (y, t)) v‖ ≤ M ∧ Chain C.toProfile e σ y v (e (y, v))) :
    Density C.S C.V M (kernel C e) := by
  let D := C.V ×ˢ Ioo (0 : ℝ) 1
  have hl (z) (hz : z ∈ D) := (hc z.1 hz.1 z.2 hz.2).1
  have hp (z) (hz : z ∈ D) : 0 < C.μ (z.1, e z) := by
    obtain ⟨h,hb,hh⟩ := hc z.1 hz.1 z.2 hz.2
    exact (positive C hz.1 h hh hb).2.2.2.2.2.2
  refine ⟨kernel_regular C he hl hf hp,?_,graph_iff.mpr ?_⟩
  · rintro ⟨y,v⟩ h
    obtain ⟨hl,hb,hh⟩ := hc y h.1 v h.2
    exact (kernel_bounds C h.1 hl hh hb).1
  · apply quotient_def (Nat.succ_pos _) (numerator_def C.mem.2 he hd) (square_def C hd hl)
    rintro _ ⟨⟨y,v⟩,hz,rfl⟩
    rw [read_pair]
    have h := (hc y hz.1 v hz.2).2.2.1
    exact ⟨h,mul_pos (C.width.2.1 y ((C.family.members _ C.mem.1).1 hz.1)) (hp _ hz)⟩

#print axioms kernel_density

end DefinableGradient.Levels.WorkOrder
