module

public import DefinableGradient.WorkPrimitiveOriginal
public import DefinableGradient.LevelChainOriginal

/-! # The strip for a prescribed uniform limit -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.StrictBarrier
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Reserve) {M θ : ℝ} {e f : Point C.m × ℝ → ℝ}
  {σ : Point C.m × ℝ → Point C.k} {z : Point C.m × Point C.k} {v : ℝ}

/-- Theorem 3.30 (nri:tilted:strict), uniform convergence controls
each evaluation because the continuous error is bounded on [0,1]. -/
theorem evaluation {d : ℝ → ℝ} (hc : ContinuousOn d (Icc 0 1))
    (hp : ContinuousOn (Function.uncurry (primitive f)) (C.V ×ˢ Icc 0 1))
    (hu : Uniform C.T C.V (primitive f) d) {ε : ℝ} (hε : 0 < ε) :
    ∃ E ∈ C.T, E ⊆ C.V ∧ ∀ y ∈ E, ∀ s ∈ Icc 0 1, |primitive f y s - d s| ≤ ε := by
  obtain ⟨E,hE,he⟩ := hu ε hε
  refine ⟨_,C.family.inter_mem hE C.mem.1,inter_subset_right,?_⟩
  intro y hy s hs
  have hc' : ContinuousOn (primitive f y) (Icc 0 1) :=
    hp.comp (continuousOn_const.prodMk continuousOn_id) (fun _ h ↦ ⟨hy.2,h⟩)
  have hb := (isCompact_Icc.image_of_continuousOn (hc'.sub hc).abs).bddAbove
  have h := he y hy.2 hy.1
  rw [mul_one] at h
  exact (le_csSup hb (mem_image_of_mem _ hs)).trans ((le_abs_self _).trans h)

/-- Theorem 3.30 (nri:tilted:strict), uniqueness of the limit on
[0,1] identifies the two endpoint values in Lemma 3.29(v). -/
theorem strip (hM : 1 ≤ M) (hf : Density C.S C.V M f)
    {d : ℝ → ℝ} (hc : ContinuousOn d (Icc 0 1)) (hu : Uniform C.T C.V (primitive f) d)
    {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) (hst : s < t) (hd : d s < d t) :
    ∃ l ∈ Ioo s t, ∃ h ∈ Ioo s t, ∃ θ : ℝ, 0 < θ ∧ ∃ W ∈ C.T, l < h ∧ W ⊆ C.V ∧
      ∀ y ∈ W, ∀ v ∈ Icc l h, θ ≤ f (y,v) := by
  obtain ⟨V,_,_,hV,_,_,_,_,_,_,_,g,_,hg,_,hp,_,hlim,_,hh⟩ :=
    work_primitive_original C.S C.m M hM C.U C.T C.family C.V C.mem.1 C.mem.2 f hf
      (Function.uncurry (primitive f)) (fun _ _ _ _ ↦ rfl)
  have he (x) (hx : x ∈ Icc (0 : ℝ) 1) : g x = d x := by
    by_contra hn
    let ε := |g x - d x|/3
    have hε : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hn)) (by norm_num)
    obtain ⟨E,hE,_,he⟩ := evaluation C hc hp hu hε
    obtain ⟨F,hF,_,hf'⟩ := evaluation C hg hp hlim hε
    obtain ⟨y,hy⟩ := C.family.member_nonempty (C.family.inter_mem hE hF)
    have hle := abs_sub_le (g x) (primitive f y x) (d x)
    rw [abs_sub_comm (g x) (primitive f y x)] at hle
    have h3 : |g x - d x| = 3 * ε := by unfold ε; ring
    linarith [he _ hy.1 _ hx,hf' _ hy.2 _ hx]
  obtain ⟨l,hl,h,hh',θ,hθ,W,hw,hlh,hsub,hpos⟩ :=
    hh s hs t ht hst (by rw [he s hs,he t ht]; exact hd)
  exact ⟨l,hl,h,hh',θ,hθ,W,hw,hlh,hsub.trans hV,hpos⟩

#print axioms evaluation
#print axioms strip

end DefinableGradient.Levels.StrictBarrier
