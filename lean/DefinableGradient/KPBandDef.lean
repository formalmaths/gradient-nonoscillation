module

public import DefinableGradient.KPCells
import DefinableGradient.ScalarChoice

/-! # Definability of the base and finite boundaries of a standard band -/

@[expose] public section
noncomputable section
open Set
open scoped NNReal

namespace DefinableGradient.KP
open OMinimal Formula Minimum

variable {m : ℕ} {S : OMinimal} {C : ℝ≥0} {E : Set (Point m)} {I : Point m → Set ℝ}

/-- Lemma 2.37 (pre:cover), KP Lemma 1.1. The band in the recursive definition. -/
def region (E : Set (Point m)) (I : Point m → Set ℝ) : Set (Point (m + 1)) :=
  {z | ∃ x ∈ E, ∃ t ∈ I x, z = concatenate x (singletonCoord t)}

/-- Lemma 2.37 (pre:cover), KP Lemma 1.1. Split a band point into base and height. -/
theorem mem_region {x : Point m} {t : ℝ} :
    concatenate x (singletonCoord t) ∈ region E I ↔ x ∈ E ∧ t ∈ I x := by
  constructor
  · rintro ⟨y, hy, u, hu, he⟩
    have hx := congrArg (fstCoord m 1) he
    have ht := congrArg (last m 1) he
    simp only [fstCoord_concat] at hx
    simp only [last_concat] at ht
    have htu : t = u := congrArg (fun v : Point 1 ↦ v 0) ht
    rwa [hx, htu, and_iff_right hy]
  · exact fun h ↦ ⟨x, h.1, t, h.2, rfl⟩

/-- Lemma 2.37 (pre:cover), KP Lemma 1.1. Projection recovers the whole base,
including in dimension zero, because each band fiber is nonempty. -/
theorem Band.base_def (hi : Band C E I) (hd : S.DefSet (region E I)) : S.DefSet E := by
  have hne (x : Point m) (hx : x ∈ E) : (I x).Nonempty := by
    cases hi with
    | full => exact univ_nonempty
    | above _ => exact nonempty_Ioi
    | below _ => exact nonempty_Iio
    | between _ _ hlt => exact nonempty_Ioo.mpr (hlt x hx)
  have he : fstCoord m 1 '' region E I = E := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, _, _, rfl⟩, rfl⟩
      rwa [fstCoord_concat]
    · intro hx
      obtain ⟨t, ht⟩ := hne x hx
      exact ⟨_, mem_region.mpr ⟨hx, ht⟩, fstCoord_concat _ _⟩
  exact he ▸ S.project hd

/-- Lemma 2.37 (pre:cover), KP Lemma 1.1. A finite lower endpoint is the
greatest lower bound of the vertical fiber. Outside E the fiber is empty,
so no spurious graph points arise there. -/
theorem lower_def {f : Point m → ℝ} (hd : S.DefSet (region E I))
    (h : ∀ x ∈ E, IsGLB (I x) (f x)) : S.DefScalar E f := by
  let B := fun x : Point m ↦ {t : ℝ | concatenate x (singletonCoord t) ∈ region E I}
  have he (x : Point m) (hx : x ∈ E) : IsGLB (B x) (f x) := by
    have heq : B x = I x := by ext t; exact mem_region.trans (and_iff_right hx)
    rw [heq]
    exact h x hx
  have hg : Test S (fun z ↦ IsGLB (B (fstCoord m 1 z)) (last m 1 z 0)) := by
    apply glb_test _ (Nat.succ_pos _) (first m 1) (second m 1 0)
    intro k hk x t hx ht
    exact (hx.cat ht.single).mem hk (Nat.succ_pos _) hd
  apply scalar_of_test
  apply iff_test hg
  intro z
  constructor
  · intro hz
    obtain ⟨t, ht⟩ := hz.nonempty
    have hx := (mem_region.mp ht).1
    exact ⟨hx, hz.unique (he _ hx)⟩
  · rintro ⟨hx, ht⟩
    rw [ht]
    exact he _ hx

/-- Lemma 2.37 (pre:cover), KP Lemma 1.1. Quantify over upper bounds
of the vertical fiber to recover its finite upper endpoint. -/
theorem upper_def {f : Point m → ℝ} (hd : S.DefSet (region E I))
    (h : ∀ x ∈ E, IsLUB (I x) (f x)) : S.DefScalar E f := by
  let B := fun x : Point m ↦ {t : ℝ | concatenate x (singletonCoord t) ∈ region E I}
  have he (x : Point m) (hx : x ∈ E) : IsLUB (B x) (f x) := by
    have heq : B x = I x := by ext t; exact mem_region.trans (and_iff_right hx)
    rw [heq]
    exact h x hx
  have hub {k : ℕ} (hk : 0 < k) {x : Point k → Point m} {a : Point k → ℝ}
      (hx : Tuple x) (ha : Term a) : Test S (fun z ↦ a z ∈ upperBounds (B (x z))) := by
    change Test S (fun z ↦ ∀ t : ℝ, t ∈ B (x z) → t ≤ a z)
    apply all_reals hk
    exact both (((hx.lift 1).cat (second k 1 0).single).mem (Nat.succ_pos _) (Nat.succ_pos _) hd)
      ((second k 1 0).le (ha.lift 1) S)
  have hg : Test S (fun z ↦ IsLUB (B (fstCoord m 1 z)) (last m 1 z 0)) := by
    change Test S (fun z ↦ last m 1 z 0 ∈ upperBounds (B (fstCoord m 1 z)) ∧
      ∀ a : ℝ, a ∈ upperBounds (B (fstCoord m 1 z)) → last m 1 z 0 ≤ a)
    apply (hub (Nat.succ_pos m) (first m 1) (second m 1 0)).conj
    apply all_reals (Nat.succ_pos _)
    exact both (hub (Nat.succ_pos _) ((first m 1).lift 1) (second (m + 1) 1 0))
      (((second m 1 0).lift 1).le (second (m + 1) 1 0) S)
  apply scalar_of_test
  apply iff_test hg
  intro z
  constructor
  · intro hz
    obtain ⟨t, ht⟩ := hz.nonempty
    have hx := (mem_region.mp ht).1
    exact ⟨hx, hz.unique (he _ hx)⟩
  · rintro ⟨hx, ht⟩
    rw [ht]
    exact he _ hx

#print axioms region
#print axioms mem_region
#print axioms Band.base_def
#print axioms lower_def
#print axioms upper_def

end DefinableGradient.KP
