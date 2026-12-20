module

public import DefinableGradient.Return
public import DefinableGradient.BandCellsArrays
public import DefinableGradient.BandCellsRefine
public import DefinableGradient.RowsRank
public import DefinableGradient.Family
public import DefinableGradient.ScalarSectionGraph
import Mathlib.Tactic.Linarith

/-! # Lemma 6.7 (lem:return-cuts), a common smooth stack including the two endpoint graphs -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Return.Cut
open OMinimal Formula Minimum MeasureTheory WithLp NormalChart Levels.BandCells ScalarCounts

variable {S : OMinimal} {m : ℕ+} {U 𝓣 W₁ W₂ I J A B R 𝓟}

/-- Lemma 6.7 (lem:return-cuts), apply simultaneous smooth cylindrical
decomposition to the finite family and both constant endpoint graphs,
then retain one base cell by completeness and pass to its interior. -/
theorem stack (H : CutsData S m U 𝓣 W₁ W₂ I J A B R 𝓟) :
    ∃ O ∈ 𝓣, IsOpen O ∧ O ⊆ W₁ ∩ W₂ ∧
    ∃ (p : ℕ) (f : Fin p → Point m → ℝ),
      (∀ i, S.DefScalar univ (f i)) ∧ (∀ i, ContDiffOn ℝ 2 (f i) O) ∧
      (∀ x ∈ O, StrictMono (fun i ↦ f i x)) ∧
      (∀ P ∈ 𝓟 ∪ {A, B}, StackCompatible O f (Cap.pair '' P)) ∧
      ∃ i j : Fin p, i < j ∧ (∀ x ∈ O, f i x = 1 / 2) ∧ (∀ x ∈ O, f j x = 1) := by
  let E := 𝓟 ∪ {A, B}
  have hE : E.Finite := H.finite.union (finite_singleton B |>.insert A)
  have : Finite E := hE.to_subtype
  let a : Bool → ℝ := fun b ↦ if b then 1 else 1/2
  let T : E ⊕ Bool → Set (Point (m + 1)) :=
    Sum.elim (fun P ↦ Cap.pair '' P.val)
      (fun b ↦ (fun x : Point m ↦ concatenate x (singletonCoord (a b))) '' univ)
  have hT (i) : S.DefSet (T i) := by
    rcases i with ⟨P,hP⟩|b
    · change DefProduct S P
      rcases hP with hP|hP
      · exact (H.tests P hP).2
      rcases mem_insert_iff.mp hP with rfl|hP
      · exact H.defA
      rw [mem_singleton_iff] at hP
      exact hP.symm ▸ H.defB
    · change S.DefScalar univ (fun _ : Point m ↦ a b)
      apply scalar_of_test
      exact iff_test ((second m 1 0).eq (Formula.const (a b)) S)
        (fun _ ↦ (and_iff_right (mem_univ _)).symm)
  have hbase := H.family.inter_mem H.mem₁ H.mem₂
  have hm := H.family.members _ hbase
  obtain ⟨F,hF,hp,hstack⟩ := regular_stacks m.pos hm.2 hT
  obtain ⟨G,hG,hg,hcells⟩ := cylindrical_refinement hF hp (fun V hv ↦ (hstack V hv).1)
  have : Finite G := hG.to_subtype
  have cover (x) (hx : x ∈ W₁ ∩ W₂) : ∃ W : G, x ∈ W.val := by
    obtain ⟨W,⟨hw,hxw⟩,_⟩ := hg.2 x hx
    exact ⟨⟨W,hw⟩,hxw⟩
  obtain ⟨W,hW⟩ := Rows.finite_case H.family hbase (A := fun W : G ↦ W.val)
    (fun W ↦ (hg.1 _ W.property).1.trans hm.1)
    (fun W ↦ (hcells _ W.property).1) cover
  obtain ⟨_,_,V,hv,hs⟩ := hcells _ W.property
  let O := interior W.val
  have hO := H.family.interior_mem hW
  have hsub : O ⊆ V := interior_subset.trans hs
  obtain ⟨_,p,f,hf,hc,ho,ht⟩ := hstack V hv
  have ho' (x) (hx : x ∈ O) := ho x (hsub hx)
  have ht' (i) := (ht i).restrict hsub
  obtain ⟨x,hx⟩ := H.family.member_nonempty hO
  have ends (b : Bool) : ∃ i : Fin p, ∀ y ∈ O, f i y = a b :=
    section_on_graph (D := univ) (α := fun _ ↦ a b) ho' (ht' (.inr b)) hx (mem_univ _)
  obtain ⟨i,hi⟩ := ends false
  obtain ⟨j,hj⟩ := ends true
  have hij : i < j := (ho' x hx).lt_iff_lt.mp (by
    change f i x < f j x
    rw [hi x hx,hj x hx]
    norm_num [a])
  exact ⟨O,hO,isOpen_interior,interior_subset.trans (hg.1 _ W.property).1,
    p,f,hf,fun i ↦ (hc i).mono hsub,ho',fun P hP ↦ ht' (.inl ⟨P,hP⟩),i,j,hij,hi,hj⟩

#print axioms stack

end DefinableGradient.Return.Cut
