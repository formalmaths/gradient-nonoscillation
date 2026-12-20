module

public import DefinableGradient.KPFamily

/-! # Exact finite coverings by L-regular cells -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace DefinableGradient.KP
open OMinimal Formula Minimum

variable {n : ℕ} {S : OMinimal} {E : Set (Point n)}

/-- Lemma 2.37 (pre:cover), external KP input. The manuscript uses
only the cells lying inside one definable set, with no parameters.
Equality here requires covering every point, including the remainder. -/
def Exact (S : OMinimal) (E : Set (Point n)) : Prop :=
  ∃ T : Set (Set (Point n)), T.Finite ∧ (∀ W ∈ T, Piece S W) ∧ ⋃₀ T = E

/-- Lemma 2.37 (pre:cover), external KP input. Finite unions preserve
definability even when the index family is empty. -/
theorem union_def {T : Set (Set (Point n))} (ht : T.Finite)
    (hd : ∀ W ∈ T, S.DefSet W) : S.DefSet (⋃₀ T) := by
  induction T,ht using Set.Finite.induction_on with
  | empty =>
    rw [sUnion_empty]
    simpa [Test] using (Test.true_test S n).neg
  | @insert W T _ _ ih =>
    have hw := hd W (mem_insert _ _)
    have hT := ih (fun V hv ↦ hd V (mem_insert_of_mem _ hv))
    rw [sUnion_insert]
    exact Test.disj (P := (· ∈ W)) (Q := (· ∈ ⋃₀ T)) hw hT

/-- Lemma 2.37 (pre:cover), external KP input. A singleton is obtained
by successively adjoining constant graphs, starting with the point base. -/
theorem standard_point (x : Point n) : Standard 0 ({x} : Set (Point n)) 0 := by
  induction n with
  | zero =>
    have he : ({x} : Set (Point 0)) = univ := eq_univ_of_forall fun y ↦
      mem_singleton_iff.mpr (Subsingleton.elim y x)
    rw [he]
    exact .point
  | succ n ih =>
    obtain ⟨⟨y,t⟩,rfl⟩ := (splitHomeo n).surjective x
    have hf : Height 0 ({y} : Set (Point n)) (fun _ ↦ t) :=
      ⟨contDiffOn_const, fun z _ ↦ ⟨0,(hasFDerivAt_const t z).hasFDerivWithinAt,by simp⟩⟩
    have h := (ih y).graph hf
    rw [image_singleton] at h
    exact h

/-- Lemma 2.37 (pre:cover), external KP input. All finite remainders
have exact covers, including the empty family. -/
theorem exact_finite (he : E.Finite) : Exact S E := by
  let A := fun x : Point n ↦ ({x} : Set (Point n))
  refine ⟨A '' E, he.image _, ?_, ?_⟩
  · rintro _ ⟨x,_,rfl⟩
    have hd : S.DefSet {x} := (Formula.identity n).eq
      (show Tuple (fun _ : Point n ↦ x) from fun i ↦ Formula.const (x i)) S
    refine ⟨hd,singleton_nonempty _, LinearIsometryEquiv.refl ℝ _, 0, 0, ?_⟩
    unfold A
    rw [image_singleton]
    exact standard_point x
  · ext x
    exact ⟨by rintro ⟨_, ⟨y,hy,rfl⟩, (rfl : x = y)⟩; exact hy,
      fun hx ↦ ⟨_, mem_image_of_mem A hx, mem_singleton x⟩⟩

#print axioms Exact
#print axioms union_def
#print axioms standard_point
#print axioms exact_finite

end DefinableGradient.KP
