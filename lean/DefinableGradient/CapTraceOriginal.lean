module

public import DefinableGradient.CapTraceEndpoints

/-! # Increasing energy labels for a family of caps -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar Atlas Levels.Choice

/-- Lemma 5.4 (lem:cap-atlas). Increasing energy labels for a family
of caps, clauses (i)–(vii). Select the triple on the full domain, glue
the two signed expressions, and fix the single inverse label before
passing to any parameter section. -/
theorem cap_atlas_original : CapAtlasStatement := by
  intro D q d p ht
  obtain ⟨F,a,N,hF,_,hsep,hlist,hret⟩ := family_data D
  have : Finite F := hF.to_subtype
  have ha := fun w ↦ (hlist w).1
  obtain ⟨u,hdu,hu⟩ := glue D a hsep ha (increment D)
    (fun w i ↦ (signed_def D (ha w) i).1)
  obtain ⟨v,hdv,hv⟩ := glue D a hsep ha (Atlas.span D)
    (fun w i ↦ (signed_def D (ha w) i).2)
  have hS := label_def D a ha hu hv hdu hdv
  refine ⟨N,selector D,label D a u v ∘ input D,selector_def D,
    fun _ hz ↦ (in_cap D hz).1,hS,label_range D a ha hu hv,?_⟩
  intro ν hν
  obtain ⟨t,rfl⟩ : ∃ t, readPair t = ν := ⟨_,read_pair ν⟩
  obtain ⟨w,hw⟩ := hret t hν
  have h := ha w
  obtain ⟨ho,hα,hβ,hg,_,_,hp,_⟩ := h.2.2.2.2.2.2.2.2 t hν
  choose e he using fun i ↦ band D a ha hu hv hS w i hν
  refine ⟨base D w.val t,hw,ho,fun _ hy ↦ hy.1,(a w).j,(a w).l,
    fun y ↦ (a w).α (t, y),fun y ↦ (a w).β (t, y),fun y ↦ (a w).g (t, y),e,
    (hlist w).2,section_array D h h.2.2.2.1 t,section_array D h h.2.2.2.2.1 t,
    section_array D h h.2.2.2.2.2.1 t,hα,hβ,hg,Atlas.minimum D ht hν,hp,
    ?_,?_,?_,?_,?_⟩
  · intro i y hy
    obtain ⟨hm,hb,hs⟩ := (he i).2.2.2.2.1 y hy
    refine ⟨hm,hb,fun s hs' ↦ ?_⟩
    rw [Function.comp_apply,input,pair_read]
    exact hs s hs'
  · exact fun i ↦ ⟨(he i).1,(he i).2.1,(he i).2.2.1⟩
  · exact fun i ↦ ⟨(a w).ε i,h.2.2.1 i,(he i).2.2.2.2.2.1⟩
  · rintro i y hy s hs E θ _ hθ rfl
    exact (he i).2.2.2.2.2.2 y hy s hs θ hθ
  · intro i
    obtain ⟨hc,hd,hf,hm,_⟩ := he i
    exact traces D ht hν hw ho hc hd hf hm

#print axioms cap_atlas_original

end DefinableGradient.Bands
