module

public import DefinableGradient.KPExact
public import DefinableGradient.KPSelection

/-! # Selection of the cells used in the manuscript -/

@[expose] public section
noncomputable section
open Set
open scoped NNReal
namespace DefinableGradient.KP

/-- Lemma 2.37 (pre:cover, eq:graph-pieces).
Apply the single-set consequence of KP Proposition 1.4 to the augmented
set. A maximum of finitely many cell bounds serves as a common constant.
Invariance under rotation and the rank of a patch give the band count. -/
theorem select_exact
    (h : ∀ {n : ℕ} {S : OMinimal} {E : Set (Point n)}, S.DefSet E → interior E = ∅ → Exact S E)
    (S : OMinimal) (n : ℕ+) (j : ℕ)
    (E : Set (Point n)) (hd : S.DefSet E) (he : dimension E ≤ (j : EReal))
    (hj : j < n.val) :
    ∃ (C : ℝ≥0) (P : Set ((Point n ≃ₗᵢ[ℝ] Point n) × Set (Point n))),
      P.Finite ∧ P.Nonempty ∧
      (∀ x, x ∈ insert 0 E ↔ ∃ q ∈ P, q.1 x ∈ q.2) ∧
      ∀ q ∈ P, S.DefSet q.2 ∧ q.2.Nonempty ∧ ∃ r ≤ j, Standard C q.2 r := by
  have hn : 0 < n.val := Nat.zero_lt_of_lt hj
  have hd' : S.DefSet (insert 0 E) := by
    rw [← singleton_union]
    exact (S.defSet_pos hn _).mpr (S.boolean hn
      ((S.defSet_pos hn _).mp (S.defSingleton 0)) ((S.defSet_pos hn _).mp hd)).2.1
  have hdim := dimension_insert_zero he
  have hthin := Boundary.small_interior _ (hdim.trans_lt (by exact_mod_cast hj))
  obtain ⟨T,hT,hp,heq⟩ := h hd' hthin
  let _ := hT.to_subtype
  choose R B r hr using (fun i : T ↦ (hp i.val i.property).2.2)
  obtain ⟨C,hC⟩ := (finite_range B).bddAbove
  let P := range (fun i : T ↦ (R i, R i '' i.val))
  have hcov : ∀ x, x ∈ insert 0 E ↔ ∃ q ∈ P, q.1 x ∈ q.2 := by
    intro x
    rw [← heq]
    constructor
    · rintro ⟨W,hW,hx⟩
      let i : T := ⟨W,hW⟩
      exact ⟨_, ⟨i,rfl⟩, mem_image_of_mem (R i) hx⟩
    · rintro ⟨_, ⟨i,rfl⟩, hx⟩
      exact ⟨_, i.property, (R i).injective.mem_set_image.mp hx⟩
  obtain ⟨p,hp',_⟩ := (hcov 0).mp (mem_insert _ _)
  refine ⟨C,P,finite_range _,⟨p,hp'⟩,hcov,?_⟩
  rintro _ ⟨i,rfl⟩
  have hi := hp _ i.property
  refine ⟨rotate_defSet hi.1 (R i), hi.2.1.image _, r i, ?_,
    (hr i).enlarge (hC (mem_range_self i))⟩
  have hs : i.val ⊆ insert 0 E := heq ▸ subset_sUnion_of_mem i.property
  obtain ⟨V,f,ho,hv,hf,hm,hinj⟩ := (hr i).patch
  have hrank := Cover.parametrized_dimension ho hv hf
    (hm.mono_right (image_mono hs)) hinj
  rw [Cover.dimension_rotate hd' (R i)] at hrank
  exact_mod_cast hrank.trans hdim

#check @select_exact
#print axioms select_exact

end DefinableGradient.KP
