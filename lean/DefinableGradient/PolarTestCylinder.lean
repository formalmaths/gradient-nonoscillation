module

public import DefinableGradient.PolarTestCount

/-! # Boolean tags for positive polar cylinders -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.PolarTests
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits FrameWeighted

variable (C : Data) {W O : Set (Point C.m)} {a : Point C.m → ℝ}
    {R p τ : ℝ} {t : ℝ} {b : Point C.m}

open ScalarCounts Levels.BandCells
variable {E : Set (Point (C.m + 1))}

/-- Lemma 4.4 (lem:polar-type, eq:polar-cylinders). Retain the
positive sections. The tag at each count is true exactly when some
point with that count off the sections belongs to E. -/
theorem cylinders (he : C.S.DefSet E) :
    ∃ W ∈ C.baseFamily, IsOpen W ∧ ∃ (l : ℕ) (f : Fin l → Point C.m → ℝ)
        (ξ : Fin (l + 1) → Bool),
      (∀ i, C.S.DefScalar W (f i) ∧ ContDiffOn ℝ 1 (f i) W ∧ ∀ x ∈ W, 0 < f i x) ∧
      (dimension E < ((C.m + 1 : ℕ) : EReal) → ∀ k, ξ k = false) ∧
      ∀ x ∈ W, ∀ s : ℝ, 0 < s → (∀ i, s ≠ f i x) →
        ∀ k : Fin (l + 1), (lower f x s).card = k.val →
          (concatenate x (singletonCoord s) ∈ E ↔ ξ k = true) := by
  classical
  obtain ⟨W,hw,hu,q,h,hd,hc,ho,hE,hU⟩ := open_stack C he
  obtain ⟨l,g,hg⟩ := ordered_indices {i | stackSection W h i ⊆ C.polarDomain}
  let f := h ∘ g
  have hpos (i) (x) (hx : x ∈ W) : 0 < f i x := by
    have hh : stackSection W h (g i) ⊆ C.polarDomain := hg.subset (mem_range_self i)
    exact ((point_mem C _ _).mp (hh ⟨x,hx,rfl⟩)).2
  have hn (i) (hi : i ∉ range g) (x) (hx : x ∈ W) : h i x ≤ 0 := by
    have hs := (hU.1 i).resolve_left (fun h' ↦ hi (hg.symm.subset h'))
    exact le_of_not_gt (fun h' ↦ disjoint_left.mp hs ⟨x,hx,rfl⟩
      ((point_mem C _ _).mpr ⟨hw.1 hx,h'⟩))
  have hoff (x) (hx : x ∈ W) (s) (hs : 0 < s) (hf : ∀ i, s ≠ f i x) :
      ∀ i, s ≠ h i x := by
    intro i
    by_cases hi : i ∈ range g
    · obtain ⟨j,rfl⟩ := hi
      exact hf j
    exact ((hn i hi x hx).trans_lt hs).ne'
  let P := fun k : Fin (l + 1) ↦ ∃ x ∈ W, ∃ s : ℝ, 0 < s ∧ (∀ i, s ≠ f i x) ∧
    (lower f x s).card = k.val ∧ concatenate x (singletonCoord s) ∈ E
  refine ⟨W,hw,hu,l,f,fun k ↦ decide (P k),fun i ↦ ⟨hd _,hc _,hpos i⟩,?_,?_⟩
  · intro hsmall k
    apply decide_eq_false
    rintro ⟨x,hx,s,hs,hf,_,hp⟩
    exact (strip_at hu (fun i ↦ (hc i).continuousOn) (ho x hx) hE hx
      (hoff x hx s hs hf) hp).1 hsmall
  intro x hx s hs hf k hk
  rw [decide_eq_true_eq]
  refine ⟨fun hp ↦ ⟨x,hx,s,hs,hf,hk,hp⟩,?_⟩
  rintro ⟨y,hy,t,ht,hf',hk',hp⟩
  apply (strip_at hu (fun i ↦ (hc i).continuousOn) (ho y hy) hE hy
    (hoff y hy t ht hf') hp).2 x hx s (hoff x hx s hs hf)
  have hlow := same_lower (f := f) ((ho y hy).comp g.strictMono)
    ((ho x hx).comp g.strictMono) (hk'.trans hk.symm)
  intro i
  by_cases hi : i ∈ range g
  · obtain ⟨j,rfl⟩ := hi
    have hm : j ∈ lower f y t ↔ j ∈ lower f x s := by rw [hlow]
    simpa only [lower,f,Function.comp_apply,Finset.mem_filter,Finset.mem_univ,true_and] using hm
  exact iff_of_true ((hn i hi y hy).trans_lt ht) ((hn i hi x hx).trans_lt hs)

#print axioms cylinders

end DefinableGradient.Excursions.PolarTests
