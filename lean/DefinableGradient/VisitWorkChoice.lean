module

public import DefinableGradient.VisitWorkLevel

/-! # The minimizing profile for the disk comparison -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits.DiskWork
open Matrix OMinimal Formula Minimum Time NormalChart

open Levels

/-- Lemma 3.41 (lem:s3-work, eq:s3-work-choice). Obtain the three
definable component graphs by projecting the selected triple of 3.21. -/
theorem component (L : Level)
    {f : Point L.m × ℝ → Point L.k × Point L.m × Point L.k} (hf : Minimizes L f)
    {q : ℕ} (π : Point L.k × Point L.m × Point L.k → Point q)
    (hπ : Tuple (π ∘ Choice.coordinates L.m L.k)) :
    Cap.DefGraph L.S L.E (π ∘ f) := by
  let d := Choice.size L
  have hd : 0 < d := Nat.add_pos_left L.k.pos _
  have hg : L.S.DefMap (Cap.pair '' L.E) ((triple ∘ f) ∘ Choice.readPair) := by
    unfold OMinimal.DefMap
    rw [image_image]
    simp only [Function.comp_apply,Choice.read_pair]
    exact hf.1
  have hp : L.S.DefMap (univ : Set (Point d)) (π ∘ Choice.coordinates L.m L.k) := by
    apply map_of_test
    apply iff_test ((second d q).eq (hπ.lift q) L.S)
    exact fun _ ↦ ⟨fun h ↦ ⟨mem_univ _,h⟩,fun h ↦ h.2⟩
  have h := RankAux.compose_def hd hg hp (fun _ _ ↦ mem_univ _)
  unfold OMinimal.DefMap at h
  rw [image_image] at h
  simp only [Function.comp_apply,Choice.read_pair,Choice.read_triple] at h
  exact h

/-- Lemma 3.41 (lem:s3-work, eq:s3-work-choice). Supply the minimizing
choice of 3.21 to Setting 3.22 without adding any selection premise. -/
def selected (L : Level) : Profile :=
  let f := (level_choice_original L).choose
  let hf := (level_choice_original L).choose_spec.1
  { toLevel := L
    σ := fun z ↦ (f z).1
    qstar := fun z ↦ (f z).2.1
    Astar := fun z ↦ (f z).2.2
    f := f
    definitions := ⟨component L hf Prod.fst (first _ _),
      component L hf (fun u ↦ u.2.1)
        (fun i ↦ second L.k.val (L.m.val + L.k.val) (i.castAdd L.k.val)),
      component L hf (fun u ↦ u.2.2)
        (fun i ↦ second L.k.val (L.m.val + L.k.val) (i.natAdd L.m.val)),hf.2.1,hf⟩
    selected := fun _ _ ↦ rfl }

#print axioms component
#print axioms selected

end DefinableGradient.Visits.DiskWork
