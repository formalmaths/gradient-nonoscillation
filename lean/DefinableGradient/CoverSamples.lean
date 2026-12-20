module

public import DefinableGradient.CoverFamily
public import DefinableGradient.CoverSamplesCore

/-! # Definable finite samples meeting each vertical component -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Cover
open Formula OMinimal Minimum

variable {S : OMinimal} {m k : ℕ} {B : Point m → Set ℝ}
    {x : Point k → Point m} {t u : Point k → ℝ}

/-- Lemma 2.37 (pre:cover). Test whether a point lies on the same
vertical component as the reference height after polynomial substitution. -/
theorem ScalarFamily.component_test (hd : ScalarFamily S B) (hk : 0 < k)
    (hx : Tuple x) (ht : Term t) (hu : Term u) :
    Test S (fun z ↦ u z ∈ connectedComponentIn (B (x z)) (t z)) := by
  simp only [component_iff]
  change Test S (fun z ↦ ∀ v : ℝ, v ∈ uIcc (t z) (u z) → v ∈ B (x z))
  apply all_reals hk
  simp only [mem_uIcc]
  let hv := second k 1 0
  exact both ((((ht.lift 1).le hv S).conj (hv.le (hu.lift 1) S)).disj
    (((hu.lift 1).le hv S).conj (hv.le (ht.lift 1) S)))
    (hd.test (Nat.succ_pos _) (hx.lift 1) hv)

/-- Lemma 2.37 (pre:cover). The bounded interval used for scalar
choice is given by a polynomial comparison against all other heights. -/
theorem ScalarFamily.core_test (hd : ScalarFamily S B) (hk : 0 < k)
    (hx : Tuple x) (ht : Term t) (hu : Term u) :
    Test S (fun z ↦ u z ∈ sampleCore (connectedComponentIn (B (x z)) (t z))) := by
  apply (hd.component_test hk hx ht hu).conj
  apply all_reals hk
  let hv := second k 1 0
  exact both (hd.component_test (Nat.succ_pos _) (hx.lift 1) (ht.lift 1) hv)
    ((hu.lift 1).sq.le (hv.sq.add (Formula.const 1)) S)

/-- Lemma 2.37 (pre:cover). The chosen points form a definable family
without requiring a uniform cardinal bound on the original components. -/
theorem ScalarFamily.sample (hd : ScalarFamily S B) :
    ScalarFamily S (fun x ↦ sampleSet (B x)) := by
  let T := fun z : Point (m + 1) ↦ sampleCore
    (connectedComponentIn (B (fstCoord m 1 z)) (z (Fin.last m)))
  refine Test.conj hd (chosen_test (Nat.succ_pos _) (B := T) (coord (Fin.last m)) ?_)
  intro n hn f v hf hv
  have hx : Tuple (fun w ↦ fstCoord m 1 (f w)) := fun i ↦ hf (i.castAdd 1)
  exact hd.core_test hn hx (hf (Fin.last m)) hv

/-- Lemma 2.37 (pre:cover), alternative route to uniform finiteness.
Every definable set admits a definable family of finite sets of heights
meeting every component of each vertical slice, including unbounded slices. -/
theorem samples_any {U : Set (Point (m + 1))} (hd : S.DefSet U) :
    ∃ B : Point m → Set ℝ, ScalarFamily S B ∧ (∀ x, (B x).Finite) ∧
      (∀ x t, t ∈ B x → concatenate x (singletonCoord t) ∈ U) ∧
      ∀ x t, concatenate x (singletonCoord t) ∈ U →
        ∃ y ∈ B x, ∀ z ∈ uIcc t y, concatenate x (singletonCoord z) ∈ U := by
  let A := fun x : Point m ↦ {t : ℝ | concatenate x (singletonCoord t) ∈ U}
  have ha : ScalarFamily S A :=
    ((first m 1).cat (coord (Fin.last m)).single).mem (Nat.succ_pos _) (Nat.succ_pos _) hd
  exact ⟨fun x ↦ sampleSet (A x), ha.sample, fun x ↦ sampleSet_finite (vertical_def S hd x),
    fun _ _ h ↦ h.1, fun x _ ht ↦ by
      obtain ⟨y, hy, hs⟩ := sampleSet_meets (A := A x) ht
      exact ⟨y, hy, fun _ hz ↦ hs hz⟩⟩

/-- Lemma 2.37 (pre:cover), specialization to open sets in the
induction step for finite decomposition. -/
theorem samples {m : ℕ} {S : OMinimal} {U : Set (Point (m + 1))}
    (_hm : 0 < m) (hd : S.DefSet U) (_ho : IsOpen U) :
    ∃ B : Point m → Set ℝ, ScalarFamily S B ∧ (∀ x, (B x).Finite) ∧
      (∀ x t, t ∈ B x → concatenate x (singletonCoord t) ∈ U) ∧
      ∀ x t, concatenate x (singletonCoord t) ∈ U →
        ∃ y ∈ B x, ∀ z ∈ uIcc t y, concatenate x (singletonCoord z) ∈ U :=
  samples_any hd

#print axioms ScalarFamily.component_test
#print axioms ScalarFamily.core_test
#print axioms ScalarFamily.sample
#print axioms samples_any
#print axioms samples
end DefinableGradient.Cover
