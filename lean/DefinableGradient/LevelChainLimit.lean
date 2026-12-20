module

public import DefinableGradient.LevelChainLocal

/-! # The limit identity on the generic open set -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.ChainRule
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Profile) {p : ℕ+} {O : Set (Point p)}
  {Y : Point p → Point C.m} {f : Point p → ℝ} {b : Point p → Point C.m × ℝ}
  {v : Point (p.val + 1) → Point C.k}

/-- Lemma 3.23 (lem:level-chain), the chain rule on V by letting
s decrease to zero in the equality on the available open collar. -/
theorem on_generic (ho : IsOpen O) (hY : ContDiffOn ℝ 1 Y O)
    (hb : MapsTo b O C.E) (he : ∀ z ∈ O, b z = (Y z, f z))
    (ha : ∀ z ∈ O, ∀ s : ℝ, 0 < s →
      approximates C (b z) s (v (concatenate z (singletonCoord s))))
    {W : Set (Point (p.val + 1))} (hw : W ⊆ over O) (hwo : IsOpen W)
    (hc : ContDiffOn ℝ 1 v W)
    {z : Point p} (hz : z ∈ O)
    (hl : ∃ δ : ℝ, 0 < δ ∧ (∀ s ∈ Ioo 0 δ, concatenate z (singletonCoord s) ∈ W) ∧
      Tendsto (fun s ↦ fderiv ℝ (fun y ↦ v (concatenate y (singletonCoord s))) z)
        (𝓝[>] 0) (𝓝 (fderiv ℝ (C.σ ∘ b) z))) (d : Point p) :
    fderiv ℝ f z d = ⟪C.qstar (b z), fderiv ℝ Y z d⟫ +
      C.a (Y z) * ⟪C.Astar (b z), fderiv ℝ (C.σ ∘ b) z d⟫ := by
  obtain ⟨δ,hδ,hW,ht⟩ := hl
  obtain ⟨_,hq,hA⟩ := limits C (hb hz) (ha z hz)
  have hd : Continuous (fun L : Point p →L[ℝ] Point C.k ↦ L d) :=
    continuous_id.clm_apply continuous_const
  have hr := (hq.inner (𝕜 := ℝ) (tendsto_const_nhds (x := fderiv ℝ Y z d))).add
    ((tendsto_const_nhds (x := C.a (Y z))).mul
      (hA.inner (𝕜 := ℝ) (hd.continuousAt.tendsto.comp ht)))
  apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hr
  filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
  have hx : (b z).1 = Y z := congrArg Prod.fst (he z hz)
  simpa only [Function.comp_apply,hx] using
    on_open C hY ho he ha hw hwo hc (hW s hs) d

#print axioms on_generic

end DefinableGradient.Levels.ChainRule
