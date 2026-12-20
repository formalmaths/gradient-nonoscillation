module

public import DefinableGradient.LevelChoiceLex

/-! # The restricted minimizer and its Euclidean coordinates -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.Choice
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Level)

/-- Lemma 3.21 (lem:level-choice), transport membership, graph
definability and the full comparison with every point of the closure. -/
theorem minimizes_iff (f : Point C.m × ℝ → Point C.k × Point C.m × Point C.k)
    (Z : Point (C.m.val + 1) → Point (size C))
    (he : ∀ z ∈ C.E, Z (Cap.pair z) = triple (f z)) :
    Minimizes C f ↔ C.S.DefMap (Cap.pair '' C.E) Z ∧
      Selects (Cap.pair '' C.E) (L C) (cost C) Z := by
  have hg : Cap.DefGraph C.S C.E (triple ∘ f) ↔ C.S.DefMap (Cap.pair '' C.E) Z := by
    unfold Cap.DefGraph OMinimal.DefMap
    rw [image_image]
    have h := Set.EqOn.image_eq (s := C.E)
      (f₁ := fun z ↦ concatenate (Cap.pair z) ((triple ∘ f) z))
      (f₂ := fun z ↦ concatenate (Cap.pair z) (Z (Cap.pair z)))
      (fun z hz ↦ by simp only [he z hz,Function.comp_apply])
    rw [h]
  unfold Minimizes
  rw [hg]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨_,h⟩ _ ⟨z,hz,rfl⟩
    obtain ⟨p,hp⟩ := (fixed_properties C hz).1
    rw [he z hz]
    refine ⟨(decode C z _).1.mpr ⟨hz,(h z hz p hp).1⟩,?_⟩
    intro v hv
    obtain ⟨q,hq⟩ : ∃ q, triple q = v := ⟨_,triple_read v⟩
    subst v
    rw [(decode C z _).2,(decode C z _).2,← lex_iff]
    exact (h z hz q ((decode C z q).1.mp hv).2).2
  · intro h
    have hsel (z) (hz : z ∈ C.E) := h _ (mem_image_of_mem Cap.pair hz)
    have hab (z) (hz : z ∈ C.E) : f z ∈ C.fixed z := by
      have hv := (hsel z hz).1
      rw [he z hz] at hv
      exact ((decode C z _).1.mp hv).2
    refine ⟨fun z hz ↦ (fixed_properties C hz).2.1 _ (hab z hz),fun z hz p hp ↦ ⟨hab z hz,?_⟩⟩
    have hv := (hsel z hz).2 (triple p) ((decode C z p).1.mpr ⟨hz,hp⟩)
    rw [he z hz,(decode C z _).2,(decode C z p).2] at hv
    exact (lex_iff _ _ _ _).mpr hv

#print axioms minimizes_iff

end DefinableGradient.Levels.Choice
