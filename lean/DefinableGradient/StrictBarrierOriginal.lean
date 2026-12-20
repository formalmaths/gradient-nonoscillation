module

public import DefinableGradient.StrictBarrierIdentity

/-! # Strict full-level barriers on an energy interval -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels
open Matrix OMinimal Formula Minimum

/-- Theorem 3.30 (nri:tilted:strict), strict full-level barriers
on an energy interval. The strip and restriction precede both universal
quantifiers in eq:strict-contact. -/
theorem strict_original : StrictStatement := by
  intro C M hM D e σ _ _ _ _ hchain hsmall f hf hder d hd hu s hs t ht hst hdt
  obtain ⟨l,hl,h,hh,θ,hθ,W₀,hW₀,hlh,hsub,hpos⟩ :=
    StrictBarrier.strip C hM hf hd hu hs ht hst hdt
  let B := 4 * C.L * (1 + C.Λ)
  let ε := (16 * B * (1 + 2 * M / θ))⁻¹
  have hB := (WorkSquare.constants C (B := B) rfl).1
  have hb := zero_lt_one.trans_le hB
  have hm := zero_lt_one.trans_le hM
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨_,_,W₁,hW₁,h₁,hwork⟩ := work_square_original C B rfl
  obtain ⟨W₂,hW₂,_,hσ⟩ := hsmall ε hε
  let W := W₀ ∩ W₁ ∩ W₂
  have hW : W ∈ C.T := C.family.inter_mem (C.family.inter_mem hW₀ hW₁) hW₂
  have hV : W ⊆ C.V := inter_subset_left.trans (inter_subset_left.trans hsub)
  refine ⟨l,hl,h,hh,W,hW,hlh,hV,?_⟩
  intro z hz v hv he
  have hVU := (C.family.members _ C.mem.1).1
  rw [C.restriction _ (hV.trans hVU)] at hz
  have hy : z.1 ∈ W := hz.2.1
  have hzV : z ∈ C.visits C.V := by
    rw [C.restriction _ hVU]
    exact ⟨hz.1,hV hy,hz.2.2⟩
  have hz₁ : z ∈ C.visits W₁ := by
    rw [C.restriction _ (h₁.trans hVU)]
    exact ⟨hz.1,hy.1.2,hz.2.2⟩
  have hv' : v ∈ Ioo (0 : ℝ) 1 :=
    Icc_subset_Ioo (hs.1.trans_lt hl.1) (hh.2.trans_le ht.2) hv
  obtain ⟨_,hvel,hc⟩ := hchain z.1 (hV hy) v hv' _ rfl
  obtain ⟨hA,hS,hP,hμ⟩ := StrictBarrier.source C hzV he hθ hM (hpos _ hy.1.1 v hv)
    (hder _ (hV hy) v hv') hvel hc
  have hrow := hσ _ hy.2 _ hv' (C.Y z)
  rw [← C.speed z hz.1] at hrow
  have hP' := hP.trans (hμ.trans (mul_le_mul_of_nonneg_left hS (div_nonneg hm.le hθ.le)))
  obtain ⟨hq,_,hY,_⟩ := hwork z hz₁ _ he.symm
  have ha := C.width.2.1 _ (hVU (hV hy))
  obtain ⟨hr,hlow⟩ := StrictBarrier.cost (hA.trans_le hS) ha hB hM hθ
    (norm_nonneg _) (ε := ε) rfl hrow hP' hY hq
  have hp : 0 ≤ C.p z := by rw [C.speed z hz.1]; exact norm_nonneg _
  exact StrictBarrier.negative C hB ha hp hA hS hr hlow (StrictBarrier.identity C hzV he hc)

#print axioms strict_original

end DefinableGradient.Levels
