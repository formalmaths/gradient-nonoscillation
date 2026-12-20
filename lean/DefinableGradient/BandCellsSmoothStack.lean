module

public import DefinableGradient.BandCellsSmoothPartition

/-! # Ordered smooth stacks compatible with a map and a finite family -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.BandCells
open Matrix OMinimal Formula Minimum NormalChart Cover

open ScalarCounts Blocks

variable {S : OMinimal} {d q : ℕ} {ι : Type} [Finite ι]
  {U : Set (Point d)} {A : ι → Set (Point (d + 1))} {h : Fin q → Point d → ℝ}

/-- Lemma 3.24 (lem:band-cells). Regularize every defining height by
refining the base. All incidences with the given sets are preserved. -/
theorem regular_stacks (hd : 0 < d) (hu : S.DefSet U) (ha : ∀ i, S.DefSet (A i)) :
    ∃ F : Set (Set (Point d)), F.Finite ∧ IsPartition U F ∧
      ∀ V ∈ F, S.DefSet V ∧ ∃ (q : ℕ) (h : Fin q → Point d → ℝ),
        (∀ i, S.DefScalar univ (h i)) ∧ (∀ i, ContDiffOn ℝ 2 (h i) V) ∧
        (∀ x ∈ V, StrictMono (fun i ↦ h i x)) ∧ ∀ i, StackCompatible V h (A i) := by
  obtain ⟨F,hF,hp,hc⟩ := stack_partition hd hu ha
  apply refine_parts hF hp
  intro V hv
  obtain ⟨hV,q,h,hh,ho,ha⟩ := hc V hv
  obtain ⟨G,hG,hg,hs⟩ := smooth_partition one_pos hV
    (f := fun i ↦ singletonCoord ∘ h i) (fun i ↦ scalar_on_base (hh i) hV)
  refine ⟨G,hG,hg,?_⟩
  intro W hw
  have hsub := (hg.1 W hw).1
  exact ⟨(hs W hw).1,q,h,hh,fun i ↦ contDiffOn_euclidean.mp ((hs W hw).2 i) 0,
    fun x hx ↦ ho x (hsub hx),fun i ↦ (ha i).restrict hsub⟩

/-- Lemma 3.24 (lem:band-cells). Compatibility with a finite cover of
smooth restriction sets implies regularity on any included cell. -/
theorem smooth_cell_restriction {n : ℕ} {D B : Set (Point d)}
    {F : Set (Set (Point d))} {f : Point d → Point n}
    (hc : ∀ x ∈ D, ∃ W ∈ F, x ∈ W) (hs : ∀ W ∈ F, ContDiffOn ℝ 2 f W)
    (hb : B ⊆ D) (ha : ∀ W ∈ F, B ⊆ W ∨ Disjoint B W) :
    ContDiffOn ℝ 2 f B := by
  rcases B.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · exact contDiffOn_empty
  obtain ⟨W,hw,hxw⟩ := hc x (hb hx)
  exact (hs W hw).mono ((ha W hw).resolve_right (fun h ↦ disjoint_left.mp h hx hxw))

/-- Lemma 3.24 (lem:band-cells), the smooth cylindrical decomposition
step in the last variable. The base partition is definable and may
still be refined in earlier variables. -/
theorem smooth_stacks {n : ℕ} {D : Set (Point (d + 1))} {f : Point (d + 1) → Point n}
    (hd : 0 < d) (hn : 0 < n) (hu : S.DefSet U) (ha : ∀ i, S.DefSet (A i))
    (hD : S.DefSet D) (hf : S.DefMap D f) :
    ∃ F : Set (Set (Point d)), F.Finite ∧ IsPartition U F ∧
      ∀ V ∈ F, S.DefSet V ∧ ∃ (q : ℕ) (h : Fin q → Point d → ℝ),
        (∀ i, S.DefScalar univ (h i)) ∧ (∀ i, ContDiffOn ℝ 2 (h i) V) ∧
        (∀ x ∈ V, StrictMono (fun i ↦ h i x)) ∧ StackCompatible V h D ∧
        (∀ i, StackCompatible V h (A i)) ∧
        (∀ j, stackSection V h j ⊆ D → ContDiffOn ℝ 2 f (stackSection V h j)) ∧
        ∀ k, stackBand V h k ⊆ D → ContDiffOn ℝ 2 f (stackBand V h k) := by
  obtain ⟨G,hG,hg,hs⟩ := smooth_partition hn hD (f := fun _ : Unit ↦ f) (fun _ ↦ hf)
  have : Finite G := hG.to_subtype
  let B : Option (ι ⊕ G) → Set (Point (d + 1)) :=
    fun a ↦ a.elim D (Sum.elim A Subtype.val)
  have hB (a) : S.DefSet (B a) := by
    rcases a with _|i|W
    · exact hD
    · exact ha i
    · exact (hs W W.property).1
  obtain ⟨F,hF,hp,h⟩ := regular_stacks hd hu hB
  refine ⟨F,hF,hp,?_⟩
  intro V hv
  obtain ⟨hV,q,h,hh,hr,ho,hc⟩ := h V hv
  have hcov (x) (hx : x ∈ D) : ∃ W ∈ G, x ∈ W := (hg.2 x hx).exists
  have hsm := fun W hw ↦ (hs W hw).2 ()
  refine ⟨hV,q,h,hh,hr,ho,hc none,fun i ↦ hc (some (.inl i)),?_,?_⟩
  · exact fun j hj ↦ smooth_cell_restriction hcov hsm hj
      (fun W hw ↦ (hc (some (.inr ⟨W,hw⟩))).1 j)
  · exact fun k hk ↦ smooth_cell_restriction hcov hsm hk
      (fun W hw ↦ (hc (some (.inr ⟨W,hw⟩))).2 k)

#print axioms regular_stacks
#print axioms smooth_cell_restriction
#print axioms smooth_stacks

end DefinableGradient.Levels.BandCells
