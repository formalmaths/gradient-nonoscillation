module

public import DefinableGradient.LevelChainLimit

/-! # Extension by continuity from the generic base -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.ChainRule
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Profile) {p : ℕ+} {O : Set (Point p)}
  {Y : Point p → Point C.m} {f : Point p → ℝ} {b : Point p → Point C.m × ℝ}

/-- Lemma 3.23 (lem:level-chain, eq:level-chain), extend the equality
by continuity from V to every point of O. -/
theorem extend_chain (ho : IsOpen O) (hY : ContDiffOn ℝ 1 Y O)
    (hm : MapsTo Y O C.U) (hf : ContDiffOn ℝ 1 f O) (hb : MapsTo b O C.E)
    (hc : ContDiffOn ℝ 1 (C.f ∘ b) O)
    {V : Set (Point p)} (hs : V ⊆ O) (hd : dimension (O \ V) < (p.val : EReal))
    (h : ∀ z ∈ V, ∀ d, fderiv ℝ f z d = ⟪C.qstar (b z), fderiv ℝ Y z d⟫ +
      C.a (Y z) * ⟪C.Astar (b z), fderiv ℝ (C.σ ∘ b) z d⟫) :
    ∀ z ∈ O, ∀ d, fderiv ℝ f z d = ⟪C.qstar (b z), fderiv ℝ Y z d⟫ +
      C.a (Y z) * ⟪C.Astar (b z), fderiv ℝ (C.σ ∘ b) z d⟫ := by
  have ht : ContDiffOn ℝ 1 (C.σ ∘ b) O := hc.fst.congr fun z hz ↦
    (congrArg Prod.fst (C.selected _ (hb hz))).symm
  have hq : ContinuousOn (C.qstar ∘ b) O := hc.snd.fst.continuousOn.congr fun z hz ↦
    (congrArg (fun x ↦ x.2.1) (C.selected _ (hb hz))).symm
  have hA : ContinuousOn (C.Astar ∘ b) O := hc.snd.snd.continuousOn.congr fun z hz ↦
    (congrArg (fun x ↦ x.2.2) (C.selected _ (hb hz))).symm
  have ha := C.width.1.continuousOn.comp hY.continuousOn hm
  intro z hz d
  have h₁ := (hf.continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply (continuousOn_const (c := d))
  have h₂ := (hY.continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply (continuousOn_const (c := d))
  have h₃ := (ht.continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply (continuousOn_const (c := d))
  have hr := (hq.inner (𝕜 := ℝ) h₂).add (ha.mul (hA.inner (𝕜 := ℝ) h₃))
  exact Set.EqOn.of_subset_closure (fun x hx ↦ h _ hx d) h₁ hr hs
    (Unary.dense_of_small_complement ho hd) hz

#print axioms extend_chain

end DefinableGradient.Levels.ChainRule
