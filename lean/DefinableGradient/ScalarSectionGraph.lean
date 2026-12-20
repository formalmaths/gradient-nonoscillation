module

public import DefinableGradient.ScalarStack
public import DefinableGradient.SliceCoordinates

/-! # A function graph in a compatible cylindrical decomposition -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.ScalarCounts

variable {m p : ℕ} {U D : Set (Point m)} {h : Fin p → Point m → ℝ} {α : Point m → ℝ}

/-- Lemma 2.39 (lem:scalar-crossing). A vertical point belongs to the
graph of the width if its base is in the domain and its height is the width. -/
theorem mem_width_graph {u : Point m} {v : ℝ} :
    concatenate u (singletonCoord v) ∈ (fun x ↦ concatenate x (singletonCoord (α x))) '' D ↔
      u ∈ D ∧ v = α u := by
  constructor
  · rintro ⟨x,hx,he⟩
    have hp : (x,α x) = (u,v) := (splitHomeo m).injective he
    have hu := congrArg Prod.fst hp
    have hv := congrArg Prod.snd hp
    exact ⟨(show x = u from hu) ▸ hx,(show α x = v from hv).symm.trans (congrArg α hu)⟩
  · rintro ⟨hu,rfl⟩
    exact mem_image_of_mem _ hu

/-- Lemma 2.39 (lem:scalar-crossing). A nonempty open band contains more than
one height at the same base, even if its upper endpoint is infinite. -/
theorem higher_in_band {u : Point m} {v : ℝ} {k : Fin (p + 1)}
    (hv : InBand h k u v) : ∃ w : ℝ, v < w ∧ InBand h k u w := by
  by_cases hk : k.val < p
  · let i : Fin p := ⟨k.val,hk⟩
    obtain ⟨w,hvw,hwi⟩ := exists_between (hv.2 i rfl)
    refine ⟨w,hvw,fun j hj ↦ (hv.1 j hj).trans hvw,fun j hj ↦ ?_⟩
    exact (show i = j from Fin.ext hj.symm) ▸ hwi
  · exact ⟨v + 1,lt_add_one _,fun j hj ↦ (hv.1 j hj).trans (lt_add_one _),
      fun j hj ↦ (hk (hj ▸ j.isLt)).elim⟩

/-- Lemma 2.39 (lem:scalar-crossing), second use of cylindrical decomposition.
A cell compatible with a single-valued graph containing one of its points is
a section. That same section then agrees with the function at every base. -/
theorem section_on_graph
    (hord : ∀ x ∈ U, StrictMono (fun i ↦ h i x))
    (hcompat : StackCompatible U h ((fun x ↦ concatenate x (singletonCoord (α x))) '' D))
    {x : Point m} (hx : x ∈ U) (hxD : x ∈ D) :
    ∃ i : Fin p, ∀ u ∈ U, h i u = α u := by
  let A := (fun u ↦ concatenate u (singletonCoord (α u))) '' D
  have hA : concatenate x (singletonCoord (α x)) ∈ A := mem_width_graph.mpr ⟨hxD,rfl⟩
  rcases section_or_cut x (α x) (hord x hx) with ⟨i,hi⟩ | ⟨k,hl,hr⟩
  · have hs : concatenate x (singletonCoord (α x)) ∈ stackSection U h i := ⟨x,hx,by rw [hi]⟩
    have hsub := (hcompat.1 i).resolve_right (fun hd ↦ Set.disjoint_left.mp hd hs hA)
    exact ⟨i,fun u hu ↦ (mem_width_graph.mp (hsub (mem_image_of_mem _ hu))).2⟩
  · have hv : InBand h k x (α x) := ⟨fun i hi ↦ hl i (by omega),fun i hi ↦ hr i hi.ge⟩
    have hs : concatenate x (singletonCoord (α x)) ∈ stackBand U h k := ⟨x,hx,α x,hv,rfl⟩
    have hsub := (hcompat.2 k).resolve_right (fun hd ↦ Set.disjoint_left.mp hd hs hA)
    obtain ⟨w,hw,hb⟩ := higher_in_band hv
    have hm : concatenate x (singletonCoord w) ∈ A := hsub ⟨x,hx,w,hb,rfl⟩
    exact (hw.ne' (mem_width_graph.mp hm).2).elim

#print axioms mem_width_graph
#print axioms higher_in_band
#print axioms section_on_graph

end DefinableGradient.ScalarCounts
