module

public import DefinableGradient.LevelChainError

/-! # Differentiation on the generic set of the base -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.ChainRule
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Profile) {p : ℕ+} {O : Set (Point p)}
  {Y : Point p → Point C.m} {f : Point p → ℝ} {b : Point p → Point C.m × ℝ}
  {v : Point (p.val + 1) → Point C.k}

/-- Lemma 3.23 (lem:level-chain), apply Lemma 2.53 to the actual
chosen map on all positive errors. Only the base derivative is needed. -/
theorem differentiate (ho : IsOpen O) (hO : C.S.DefSet O) (hb : MapsTo b O C.E)
    (hv : C.S.DefMap (over O) v) (ht : C.S.DefMap O (C.σ ∘ b))
    (ha : ∀ z ∈ O, ∀ s : ℝ, 0 < s →
      approximates C (b z) s (v (concatenate z (singletonCoord s)))) :
    ∃ V ⊆ O, IsOpen V ∧ C.S.DefSet V ∧ ∃ W ⊆ over O, IsOpen W ∧ C.S.DefSet W ∧
      dimension (O \ V) < (p.val : EReal) ∧ ContDiffOn ℝ 1 v W ∧
      ∀ z ∈ V, ∃ δ : ℝ, 0 < δ ∧ (∀ s ∈ Ioo 0 δ, concatenate z (singletonCoord s) ∈ W) ∧
        Tendsto (fun s ↦ fderiv ℝ (fun y ↦ v (concatenate y (singletonCoord s))) z)
          (𝓝[>] 0) (𝓝 (fderiv ℝ (C.σ ∘ b) z)) := by
  have hsub : over O ⊆ image2 concatenate O (singletonCoord '' Ioi 0) := by
    intro x hx
    refine ⟨_,hx.1,last p.val 1 x,⟨_,hx.2,?_⟩,split_coords x⟩
    ext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  have he (z) (hz : z ∈ O) : Ioi (0 : ℝ) =
      {s ∈ Ioi 0 | concatenate z (singletonCoord s) ∈ over O} :=
    Set.ext fun _ ↦ ⟨fun hs ↦ ⟨hs,over_mem hz hs⟩,fun h ↦ h.1⟩
  obtain ⟨V,hs,hvo,hvd,W,hw,hwo,hwd,hd,_,hc,hl⟩ :=
    Unary.differentiation_original C.S p C.k O ho hO _ hsub (over_def C hO)
      v (C.σ ∘ b) hv ht (fun _ ↦ Ioi 0) (fun z hz ↦ ⟨Subset.rfl,he z hz⟩)
      (fun z hz ↦ ⟨by rw [closure_Ioi]; exact le_rfl,(limits C (hb hz) (ha z hz)).1⟩)
  refine ⟨V,hs,hvo,hvd,W,hw,hwo,hwd,hd,hc,?_⟩
  intro z hz
  obtain ⟨δ,hδ,hW,h⟩ := hl z hz
  refine ⟨δ,hδ,hW,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h
  filter_upwards [self_mem_nhdsWithin] with s hs'
  exact le_add_of_nonneg_right (mul_nonneg (le_of_lt hs') (norm_nonneg _))

#print axioms differentiate

end DefinableGradient.Levels.ChainRule
