module

public import DefinableGradient.CoverFamily
import Mathlib.Data.Set.Card

/-! # Enumerating finite definable families over an arbitrary base -/

@[expose] public section
noncomputable section
open Set WithLp
namespace DefinableGradient.Cover
open Formula Minimum OMinimal
variable {m : ℕ} {S : OMinimal} {B : Point m → Set ℝ}

/-- Lemma 2.37 (pre:cover), choose the least value of each nonempty
finite fiber, with the default zero over an empty fiber. -/
theorem ScalarFamily.first_value (hm : 0 < m) (hd : ScalarFamily S B)
    (hf : ∀ x, (B x).Finite) :
    ∃ g : Point m → ℝ, S.DefScalar univ g ∧ ∀ x,
      ((B x).Nonempty → IsLeast (B x) (g x)) ∧ (¬(B x).Nonempty → g x = 0) := by
  let P := fun x ↦ {y : Point 1 | ((B x).Nonempty → IsLeast (B x) (y 0)) ∧
    (¬(B x).Nonempty → y 0 = 0)}
  have hp : Fibers S P := by
    have hu := first m 1
    have hv := second m 1 0
    have hne : Test S (fun w : Point (m + 1) ↦ (B (fstCoord m 1 w)).Nonempty) := by
      apply exists_real (Nat.succ_pos m) (P := fun w t ↦ t ∈ B (fstCoord m 1 w))
      exact hd.test (Nat.succ_pos _) (hu.lift 1) (second _ _ 0)
    have hle : Test S (fun w : Point (m + 1) ↦
        ∀ t ∈ B (fstCoord m 1 w), last m 1 w 0 ≤ t) := by
      apply all_reals (Nat.succ_pos m)
      have ht := second (m + 1) 1 0
      exact both (hd.test (Nat.succ_pos _) (hu.lift 1) ht) ((hv.lift 1).le ht S)
    have hl : Test S (fun w : Point (m + 1) ↦ IsLeast (B (fstCoord m 1 w)) (last m 1 w 0)) := by
      apply iff_test ((hd.test (Nat.succ_pos _) hu hv).conj hle)
      intro w
      exact ⟨fun h ↦ ⟨h.1, fun _ ht ↦ h.2 _ ht⟩, fun h ↦ ⟨h.1, fun _ ht ↦ h.2 ht⟩⟩
    exact (both hne hl).conj (both hne.neg (hv.eq (Formula.const 0) S))
  have hne (x : Point m) (_ : x ∈ univ) : (P x).Nonempty := by
    by_cases h : (B x).Nonempty
    · obtain ⟨t, ht⟩ := (hf x).isCompact.exists_isLeast h
      exact ⟨singletonCoord t, fun _ ↦ ht, fun hn ↦ (hn h).elim⟩
    · exact ⟨singletonCoord 0, fun hx ↦ (h hx).elim, fun _ ↦ rfl⟩
  obtain ⟨f, hdef, hmem⟩ := hp.choice hm one_pos (Test.true_test S m) hne
  let g := fun x ↦ f x 0
  refine ⟨g, ?_, fun x ↦ hmem x trivial⟩
  have he : singletonCoord ∘ g = f := by
    ext x i
    rw [Fin.fin_one_eq_zero i]
    rfl
  rwa [DefScalar, he]

/-- Lemma 2.37 (pre:cover), remove a selected graph from the relation. -/
theorem ScalarFamily.erase (hm : 0 < m) (hd : ScalarFamily S B)
    {g : Point m → ℝ} (hg : S.DefScalar univ g) :
    ScalarFamily S (fun x ↦ B x \ {g x}) := by
  have ht := scalar hg (Nat.succ_pos m) hm (first m 1) (coord (Fin.last m))
  simp only [mem_univ, true_and] at ht
  exact (show Test S (fun z : Point (m + 1) ↦ z (Fin.last m) ∈ B (fstCoord m 1 z))
    from hd).conj ht.neg

#print axioms ScalarFamily.first_value
#print axioms ScalarFamily.erase

/-- Lemma 2.37 (pre:cover), at most N members on a given subset imply a
cover by N globally definable scalar functions. The subset receiving the
bound need not be definable, and no cardinal bound is used elsewhere. -/
theorem enumerate_fibers {m : ℕ} {S : OMinimal} {B : Point m → Set ℝ}
    {U : Set (Point m)} (hm : 0 < m) (hd : ScalarFamily S B) (hf : ∀ x, (B x).Finite)
    (N : ℕ) (hb : ∀ x ∈ U, (B x).ncard ≤ N) :
    ∃ f : Fin N → Point m → ℝ, (∀ i, S.DefScalar univ (f i)) ∧
      ∀ x ∈ U, ∀ t ∈ B x, ∃ i, f i x = t := by
  induction N generalizing B with
  | zero =>
    refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩
    intro x hx t ht
    exact (((ncard_pos (hf x)).mpr ⟨t,ht⟩).not_ge (hb x hx)).elim
  | succ N ih =>
    obtain ⟨g, hg, hs⟩ := hd.first_value hm hf
    let A := fun x ↦ B x \ {g x}
    have hA (x) (hx : x ∈ U) : (A x).ncard ≤ N := by
      by_cases h : (B x).Nonempty
      · dsimp only [A]
        rw [ncard_sdiff_singleton_of_mem ((hs x).1 h).1]
        exact Nat.sub_le_iff_le_add.mpr (hb x hx)
      · simp [A, not_nonempty_iff_eq_empty.mp h]
    obtain ⟨f, hdef, hcov⟩ := ih (hd.erase hm hg) (fun x ↦ (hf x).sdiff) hA
    let F : Fin (N + 1) → Point m → ℝ := Fin.cons g f
    refine ⟨F, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hg
      | succ i => simpa only [F, Fin.cons_succ] using hdef i
    · intro x hx t ht
      by_cases he : t = g x
      · exact ⟨0, he.symm⟩
      obtain ⟨i, hi⟩ := hcov x hx t ⟨ht, he⟩
      exact ⟨i.succ, by simpa only [F, Fin.cons_succ] using hi⟩

#print axioms enumerate_fibers

end DefinableGradient.Cover

