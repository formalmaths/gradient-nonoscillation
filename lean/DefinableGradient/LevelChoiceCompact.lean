module

public import DefinableGradient.LevelChoiceSpectral

/-! # Compact cost sublevels at fixed energy -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.Choice
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Level)

/-- Lemma 3.21 (lem:level-choice), Heine–Borel applied to both
derivative coordinates and compactness of the prescribed K. This also
covers negative cutoffs and the empty sublevel. -/
theorem compact {z} (hz : z ∈ C.E) (s : ℝ) :
    IsCompact {p ∈ C.fixed z | C.F z.1 p ≤ s} := by
  have hΛ : 0 < C.Λ := zero_lt_one.trans_le C.bound
  let q := fun p : Point C.k × Point C.m × Point C.k ↦
    ⟪p.2.1,toEuclideanLin (C.G z.1)⁻¹ p.2.1⟫ + ‖p.2.2‖^2
  have hq : Continuous q := by
    have h := (toEuclideanLin (C.G z.1)⁻¹).continuous_of_finiteDimensional
    exact (continuous_snd.fst.inner (h.comp continuous_snd.fst)).add
      (continuous_snd.snd.norm.pow 2)
  have he : {p ∈ C.fixed z | C.F z.1 p ≤ s} = C.fixed z ∩ {p | q p ≤ s} := by
    ext p
    apply and_congr_right
    intro hp
    rw [C.cost _ (attainable C hz).1 _ ((fixed_properties C hz).2.1 p hp)]
    rfl
  have hk := C.compact.2.1.prod
    ((isCompact_closedBall (0 : Point C.m) (Real.sqrt (C.Λ*s))).prod
      (isCompact_closedBall (0 : Point C.k) (Real.sqrt s)))
  apply hk.of_isClosed_subset
  · rw [he]
    exact (fixed_properties C hz).2.2.inter (isClosed_le hq continuous_const)
  rintro p ⟨hp,h⟩
  have hl := (lower C hz hp).trans h
  have hb : ‖p.2.1‖^2 ≤ C.Λ * s :=
    (inv_mul_le_iff₀ hΛ).mp ((le_add_of_nonneg_right (sq_nonneg _)).trans hl)
  have hc : ‖p.2.2‖^2 ≤ s :=
    (le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr hΛ.le) (sq_nonneg _))).trans hl
  refine ⟨(fixed_properties C hz).2.1 _ hp,?_,?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right]
    exact Real.le_sqrt_of_sq_le hb
  · rw [Metric.mem_closedBall,dist_zero_right]
    exact Real.le_sqrt_of_sq_le hc

#print axioms compact

end DefinableGradient.Levels.Choice
