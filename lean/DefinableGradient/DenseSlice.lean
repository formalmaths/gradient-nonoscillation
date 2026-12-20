module

public import DefinableGradient.Definitions
public import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A Baire category step for Lemma 2.30 (lem:complete)

This is an alternative way to obtain the topological part of the dimension
argument. The manuscript cites the o-minimal dimension theorem.
-/

@[expose] public section
open Set
namespace DefinableGradient

variable {X : Type*} [TopologicalSpace X] [BaireSpace X]
    {E : Set (X × ℝ)} {U : Set X} {I : Set ℝ}

/-- Lemma 2.30 (lem:complete), auxiliary Baire step using only open intervals
in the hypothesis. A single vertical fiber meets both sets in every open test. -/
theorem dense_slice_of_convex (hu : IsOpen U) (hne : U.Nonempty) (_hi : IsOpen I)
    (_hneI : I.Nonempty)
    (hd : ∀ V : Set ℝ, IsOpen V → V.Nonempty → V ⊆ I → Convex ℝ V →
      U ⊆ closure (interior (Prod.fst '' (E ∩ (univ ×ˢ V)))) ∧
      U ⊆ closure (interior (Prod.fst '' (Eᶜ ∩ (univ ×ˢ V))))) :
    ∃ x ∈ U, ∀ V : Set ℝ, IsOpen V → V.Nonempty → V ⊆ I →
      ∃ y ∈ V, ∃ z ∈ V, (x,y) ∈ E ∧ (x,z) ∉ E := by
  let interval := fun p : ℚ × ℚ ↦ Ioo (p.1 : ℝ) (p.2 : ℝ)
  let J := {p : ℚ × ℚ // (interval p).Nonempty ∧ interval p ⊆ I}
  let P := fun (A : Set (X × ℝ)) (p : J) ↦
    interior (Prod.fst '' (A ∩ (univ ×ˢ interval p.val))) ∪ (closure U)ᶜ
  have ho (A : Set (X × ℝ)) (p : J) : IsOpen (P A p) :=
    isOpen_interior.union isClosed_closure.isOpen_compl
  have dense (W : Set X) (h : U ⊆ closure W) : Dense (W ∪ (closure U)ᶜ) := by
    intro x
    by_cases hx : x ∈ closure U
    · exact closure_mono subset_union_left (closure_minimal h isClosed_closure hx)
    · exact subset_closure (Or.inr hx)
  have hall : Dense (⋂ p : J, P E p ∩ P Eᶜ p) := by
    apply dense_iInter_of_isOpen (fun p ↦ (ho E p).inter (ho Eᶜ p))
    intro p
    have h := hd (interval p.val) isOpen_Ioo p.property.1 p.property.2 (convex_Ioo _ _)
    exact (dense _ h.1).inter_of_isOpen_left (dense _ h.2) (ho E p)
  obtain ⟨x, hx, hxp⟩ := hall.inter_open_nonempty U hu hne
  refine ⟨x, hx, ?_⟩
  intro V hv hn hs
  obtain ⟨t, ht⟩ := hn
  obtain ⟨B, hb, htb, hbv⟩ :=
    Real.isTopologicalBasis_Ioo_rat.exists_subset_of_mem_open ht hv
  simp only [mem_iUnion, mem_singleton_iff] at hb
  obtain ⟨a, b, _, rfl⟩ := hb
  let p : J := ⟨(a,b), ⟨t, htb⟩, hbv.trans hs⟩
  have hit (A : Set (X × ℝ)) (h : x ∈ P A p) : ∃ y ∈ V, (x,y) ∈ A := by
    have h' := interior_subset (h.resolve_right (fun hno ↦ hno (subset_closure hx)))
    obtain ⟨⟨u, y⟩, ⟨ha, _, hy⟩, he⟩ := h'
    change u = x at he
    subst u
    exact ⟨y, hbv hy, ha⟩
  obtain ⟨he, he'⟩ := mem_iInter.mp hxp p
  obtain ⟨y, hy, hy'⟩ := hit E he
  obtain ⟨z, hz, hz'⟩ := hit Eᶜ he'
  exact ⟨y, hy, z, hz, hy', hz'⟩

/-- Lemma 2.30 (lem:complete), version with all open vertical tests. -/
theorem dense_slice (hu : IsOpen U) (hne : U.Nonempty) (hi : IsOpen I) (hneI : I.Nonempty)
    (hd : ∀ V : Set ℝ, IsOpen V → V.Nonempty → V ⊆ I →
      U ⊆ closure (interior (Prod.fst '' (E ∩ (univ ×ˢ V)))) ∧
      U ⊆ closure (interior (Prod.fst '' (Eᶜ ∩ (univ ×ˢ V))))) :
    ∃ x ∈ U, ∀ V : Set ℝ, IsOpen V → V.Nonempty → V ⊆ I →
      ∃ y ∈ V, ∃ z ∈ V, (x,y) ∈ E ∧ (x,z) ∉ E :=
  dense_slice_of_convex hu hne hi hneI (fun V hv hn hs _ ↦ hd V hv hn hs)

#print axioms dense_slice_of_convex
#print axioms dense_slice

end DefinableGradient
