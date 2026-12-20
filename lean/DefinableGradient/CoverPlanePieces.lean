module

public import DefinableGradient.CoverLine
public import DefinableGradient.CoverSectionChoice
public import DefinableGradient.CoverAssembly

/-! # Planar pieces on which one coordinate controls the other -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
namespace DefinableGradient.Cover

open OMinimal Formula Minimum
variable {S : OMinimal} {E D : Set (Point 2)}

/-- Lemma 2.37 (pre:cover), the comparison needed for a pair of coordinates. -/
def Comparable (E : Set (Point 2)) : Prop :=
  (∀ x ∈ E, ∀ y ∈ E, |x 1 - y 1| ≤ |x 0 - y 0|) ∨
  (∀ x ∈ E, ∀ y ∈ E, |x 0 - y 0| ≤ |x 1 - y 1|)

/-- Lemma 2.37 (pre:cover), a finite cover by comparable subsets. -/
def PlanePieces (S : OMinimal) (E : Set (Point 2)) : Prop :=
  ∃ P : Set (Set (Point 2)), P.Finite ∧ (∀ W ∈ P, S.DefSet W ∧ Comparable W) ∧
    ∀ z ∈ E, ∃ W ∈ P, z ∈ W

/-- Lemma 2.37 (pre:cover). Points are determined by their two coordinates. -/
theorem plane_split (z : Point 2) :
    concatenate (singletonCoord (z 0)) (singletonCoord (z 1)) = z := by
  have h (v : Point 1) : singletonCoord (v 0) = v := by
    ext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  change concatenate (singletonCoord (fstCoord 1 1 z 0)) (singletonCoord (last 1 1 z 0)) = z
  rw [h,h,split_coords]

/-- Lemma 2.37 (pre:cover), unite two finite families of pieces. -/
theorem PlanePieces.join (h : PlanePieces S E) (g : PlanePieces S D)
    {T : Set (Point 2)} (hs : T ⊆ E ∪ D) : PlanePieces S T := by
  obtain ⟨P,hp,hd,hc⟩ := h
  obtain ⟨Q,hq,he,hf⟩ := g
  refine ⟨P ∪ Q,hp.union hq,fun w hw ↦ hw.elim (hd w) (he w),?_⟩
  intro z hz
  rcases hs hz with a | b
  · obtain ⟨W,hw,hz⟩ := hc z a
    exact ⟨W,Or.inl hw,hz⟩
  · obtain ⟨W,hw,hz⟩ := hf z b
    exact ⟨W,Or.inr hw,hz⟩

/-- Lemma 2.37 (pre:cover), apply the one-dimensional derivative partition
to a definable graph above any definable subset of the real line. -/
theorem plane_graph {A : Set (Point 1)} {f : Point 1 → Point 1} (hf : S.DefMap A f) :
    PlanePieces S ((fun x ↦ concatenate x (f x)) '' A) := by
  let B := singletonCoord ⁻¹' A
  let g (t : ℝ) := f (singletonCoord t) 0
  let G (t : ℝ) := concatenate (singletonCoord t) (singletonCoord (g t))
  have hr (x : Point 1) : singletonCoord (x 0) = x := by
    ext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  have hA : singletonCoord '' B = A := by
    exact image_preimage_eq_of_subset (fun x _ ↦ ⟨_,hr x⟩)
  have hg : S.DefScalar (singletonCoord '' B) (fun v ↦ g (v 0)) := by
    have he : singletonCoord ∘ (fun v : Point 1 ↦ g (v 0)) = f := by
      funext x
      simp only [Function.comp_apply,g,hr]
    rw [DefScalar,hA,he]
    exact hf
  obtain ⟨P,hp,heq,_,hp'⟩ := line_partition hg
  refine ⟨(fun I ↦ G '' I) '' P,hp.image _,?_,?_⟩
  · rintro _ ⟨I,hi,rfl⟩
    obtain ⟨_,_,_,hd,hcomp⟩ := hp' I hi
    refine ⟨?_,?_⟩
    · unfold DefScalar DefMap at hd
      rwa [image_image] at hd
    · rcases hcomp with hc | hc
      · left
        rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
        exact hc x hx y hy
      · right
        rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
        exact hc x hx y hy
  · rintro _ ⟨x,hx,rfl⟩
    have hb : x 0 ∈ B := by change singletonCoord (x 0) ∈ A; rwa [hr]
    rw [← heq] at hb
    obtain ⟨I,hi,hx'⟩ := hb
    exact ⟨_,mem_image_of_mem (fun I ↦ G '' I) hi, x 0,hx',
      by simp only [G,g,hr]⟩

#print axioms Comparable
#print axioms PlanePieces
#print axioms plane_split
#print axioms PlanePieces.join
#print axioms plane_graph

end DefinableGradient.Cover
