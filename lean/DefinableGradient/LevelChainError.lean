module

public import DefinableGradient.LevelChainChoice

/-! # The three errors on the selected level -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.ChainRule
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Profile)

/-- Lemma 3.23 (lem:level-chain, eq:level-error), bound each block
by the Euclidean triple error before adding. -/
theorem error {w} (hw : w ∈ C.E) {s : ℝ} {u} (h : approximates C w s u) :
    ‖u - C.σ w‖ + ‖C.q (w.1, u) - C.qstar w‖ + ‖C.A (w.1, u) - C.Astar w‖ < 3 * s := by
  have ht := h.2
  rw [C.triple _ h.1.1,C.selected _ hw] at ht
  dsimp only [triple,joint] at ht
  rw [Fourth.cat_sub,Fourth.cat_sub] at ht
  have h₁ := (Fourth.norm_first _ _).trans_lt ht
  have h₂ := (chart_second_bound _ _).trans_lt ht
  linarith only [h₁,(Fourth.norm_first _ _).trans_lt h₂,(chart_second_bound _ _).trans_lt h₂]

/-- Lemma 3.23 (lem:level-chain, eq:level-error), the three limits
over all positive errors at a fixed attained level. -/
theorem limits {w} (hw : w ∈ C.E) {u : ℝ → Point C.k}
    (h : ∀ s : ℝ, 0 < s → approximates C w s (u s)) :
    Tendsto u (𝓝[>] 0) (𝓝 (C.σ w)) ∧
    Tendsto (fun s ↦ C.q (w.1,u s)) (𝓝[>] 0) (𝓝 (C.qstar w)) ∧
    Tendsto (fun s ↦ C.A (w.1,u s)) (𝓝[>] 0) (𝓝 (C.Astar w)) := by
  have ht : Tendsto (fun s : ℝ ↦ 3 * s) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      ((show Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) from
        nhdsWithin_le_nhds).const_mul (3 : ℝ))
  have he : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ‖u s - C.σ w‖ + ‖C.q (w.1,u s) - C.qstar w‖ +
      ‖C.A (w.1,u s) - C.Astar w‖ < 3 * s :=
    by filter_upwards [self_mem_nhdsWithin] with s hs using error C hw (h s hs)
  refine ⟨?_,?_,?_⟩ <;> apply tendsto_iff_norm_sub_tendsto_zero.mpr <;>
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht <;>
    filter_upwards [he] with s hs
  · exact le_trans (le_add_of_nonneg_right (norm_nonneg _))
      ((le_add_of_nonneg_right (norm_nonneg _)).trans hs.le)
  · exact le_trans (le_add_of_nonneg_left (norm_nonneg _))
      ((le_add_of_nonneg_right (norm_nonneg _)).trans hs.le)
  · exact (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans hs.le

#print axioms error
#print axioms limits

end DefinableGradient.Levels.ChainRule
