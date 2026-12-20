module

public import DefinableGradient.CoverLocal
public import DefinableGradient.SliceCoordinates
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Propagating regular patches along the operations of Lemma 2.37 -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
namespace DefinableGradient.Cover

/-- Lemma 2.37 (pre:cover). The split into the base and the last scalar
is a continuous linear equivalence also when the base is a point. -/
def patchSplit (m : ℕ) : Point (m + 1) ≃L[ℝ] Point m × ℝ where
  toEquiv := (splitHomeo m).toEquiv.symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := (splitHomeo m).symm.continuous
  continuous_invFun := (splitHomeo m).continuous

#print axioms patchSplit

/-- Lemma 2.37 (pre:cover), passage to orthogonal coordinates preserves
the parameter rank of the patch. -/
theorem patch_rotate {m r : ℕ} {E : Set (Point m)} (he : Patch E r)
    (R : Point m ≃ₗᵢ[ℝ] Point m) : Patch (R '' E) r := by
  obtain ⟨V,a,ho,hv,ha,hm,hi⟩ := he
  refine ⟨V,R ∘ a,ho,hv,R.contDiff.comp_contDiffOn ha,?_,?_⟩
  · exact fun z hz ↦ mem_image_of_mem R (hm hz)
  intro u hu
  have ha' := ((ha.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds hu)).hasFDerivAt
  rw [(R.hasFDerivAt.comp u ha').fderiv]
  exact R.injective.comp (hi u hu)

#print axioms patch_rotate

/-- Lemma 2.37 (pre:cover), graph formation preserves the parameter rank
because the first component of the derivative is unchanged. -/
theorem patch_graph {m r : ℕ} {E : Set (Point m)} (he : Patch E r)
    {f : Point m → ℝ} (hf : ContDiffOn ℝ 1 f E) :
    Patch ((fun x ↦ concatenate x (singletonCoord (f x))) '' E) r := by
  obtain ⟨V,a,ho,hv,ha,hm,hi⟩ := he
  have hb := hf.comp ha hm
  let p := (patchSplit m).symm
  refine ⟨V,p ∘ (fun z ↦ (a z,(f ∘ a) z)),ho,hv,
    p.contDiff.comp_contDiffOn (ha.prodMk hb),?_,?_⟩
  · exact fun z hz ↦ ⟨a z,hm hz,rfl⟩
  intro u hu
  have ha' := ((ha.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds hu)).hasFDerivAt
  have hb' := ((hb.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds hu)).hasFDerivAt
  rw [(p.hasFDerivAt.comp u (ha'.prodMk hb')).fderiv]
  intro z w h
  exact hi u hu (congrArg Prod.fst (p.injective h))

#print axioms patch_graph

/-- Lemma 2.37 (pre:cover), a strict open band adds one independent parameter.
The last parameter varies in the preimage of the band over the original patch. -/
theorem patch_band {m r : ℕ} {E : Set (Point m)} (he : Patch E r)
    {f g : Point m → ℝ} (hf : ContDiffOn ℝ 1 f E) (hg : ContDiffOn ℝ 1 g E)
    (hfg : ∀ x ∈ E, f x < g x) :
    Patch {z : Point (m + 1) | ∃ x ∈ E, ∃ t ∈ Ioo (f x) (g x),
      z = concatenate x (singletonCoord t)} (r + 1) := by
  obtain ⟨V,a,ho,⟨v,hv⟩,ha,hm,hi⟩ := he
  let b := patchSplit r
  let p := (patchSplit m).symm
  let W := {u : Point (r + 1) | (b u).1 ∈ V ∧
    (b u).2 ∈ Ioo (f (a (b u).1)) (g (a (b u).1))}
  have hw : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro u hu
    have h₁ := b.continuous.fst.continuousAt (x := u)
    have h₂ := b.continuous.snd.continuousAt (x := u)
    have hV := ho.mem_nhds hu.1
    have hF := ((hf.comp ha hm).continuousOn.continuousAt hV).comp (f := fun x ↦ (b x).1) h₁
    have hG := ((hg.comp ha hm).continuousOn.continuousAt hV).comp (f := fun x ↦ (b x).1) h₁
    exact inter_mem (h₁.preimage_mem_nhds hV)
      (inter_mem (hF.eventually_lt h₂ hu.2.1) (h₂.eventually_lt hG hu.2.2))
  have hn : W.Nonempty := by
    obtain ⟨t,ht⟩ := exists_between (hfg _ (hm hv))
    refine ⟨b.symm (v,t),?_⟩
    simp only [W, mem_ofPred_eq, b.apply_symm_apply]
    exact ⟨hv,ht⟩
  have hb : ContDiffOn ℝ 1 b W := b.contDiff.contDiffOn
  have hm' : MapsTo (fun u ↦ (b u).1) W V := fun _ hu ↦ hu.1
  refine ⟨W,p ∘ (fun u ↦ ((a ∘ fun x ↦ (b x).1) u,(b u).2)),hw,hn,
    p.contDiff.comp_contDiffOn ((ha.comp hb.fst hm').prodMk hb.snd),?_,?_⟩
  · exact fun u hu ↦ ⟨_,hm hu.1,_,hu.2,rfl⟩
  intro u hu
  have ha' := ((ha.differentiableOn one_ne_zero).differentiableAt
    (ho.mem_nhds hu.1)).hasFDerivAt
  have hb' := b.hasFDerivAt (x := u)
  rw [(p.hasFDerivAt.comp u ((ha'.comp u hb'.fst).prodMk hb'.snd)).fderiv]
  intro z w h
  have heq := p.injective h
  have hfirst := congrArg Prod.fst heq
  have hlast := congrArg Prod.snd heq
  apply b.injective
  exact Prod.ext (hi _ hu.1 hfirst) hlast

#print axioms patch_band

end DefinableGradient.Cover
