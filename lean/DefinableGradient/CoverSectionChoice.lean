module

public import DefinableGradient.BoundedChoice

/-! # Definable choice with a vector parameter for the projection argument -/

@[expose] public section
noncomputable section
open Set WithLp
namespace DefinableGradient.Cover
open OMinimal Formula Minimum

variable {S : OMinimal} {k m n : ℕ} {P : Point m → Set (Point n)}
    {D : Set (Point m)}

/-- Lemma 2.37 (pre:cover), definability of a family with vector parameter,
expressed by definability of the incidence set in concatenated coordinates. -/
def Fibers (S : OMinimal) (P : Point m → Set (Point n)) : Prop :=
  Test S (fun x : Point (m + n) ↦ last m n x ∈ P (fstCoord m n x))

/-- Lemma 2.37 (pre:cover), substitute a tuple into both arguments of a family. -/
theorem Fibers.test (hp : Fibers S P) (hn : 0 < n)
    (hk : 0 < k) {a : Point k → Point m} {b : Point k → Point n}
    (ha : Tuple a) (hb : Tuple b) : Test S (fun w ↦ b w ∈ P (a w)) := by
  have hh := (ha.cat hb).mem hk (Nat.add_pos_right _ hn) hp
  simpa only [mem_ofPred_eq, fstCoord_concat, last_concat] using hh

/-- Lemma 2.37 (pre:cover), refine each bounded fiber so that coordinate i
is uniquely determined, retaining previously fixed coordinates. -/
theorem Fibers.fix_one (hp : Fibers S P) (hn : 0 < n) (i : Fin n) :
    ∃ Q : Point m → Set (Point n), Fibers S Q ∧ ∀ u,
      (P u).Nonempty → Bornology.IsBounded (P u) →
      (Q u).Nonempty ∧ Q u ⊆ P u ∧ ∀ x ∈ Q u, ∀ y ∈ Q u, x i = y i := by
  let Q := fun u ↦ {x ∈ P u | Chosen ((fun z : Point n ↦ z i) '' P u) (x i)}
  refine ⟨Q, ?_, ?_⟩
  · refine Test.conj hp (chosen_test (Nat.add_pos_right m hn) (B := fun w ↦
      (fun z : Point n ↦ z i) '' P (fstCoord m n w)) (second m n i) ?_)
    intro l hl a t ha ht
    apply exists_point hl hn (P := fun w y ↦ y ∈ P (fstCoord m n (a w)) ∧ y i = t w)
    have hb : Tuple (fun w ↦ fstCoord m n (a w)) := fun j ↦ ha (j.castAdd n)
    exact (hp.test hn (Nat.add_pos_left hl n) (hb.lift n) (second _ _)).conj
      ((second l n i).eq (ht.lift n) S)
  · intro u hu hbd
    have hp' : Family S (fun _ ↦ P u) :=
      fun {_} hk {_ _} _ hy ↦ hp.test hn hk (a := fun _ ↦ u) (fun j ↦ Formula.const (u j)) hy
    exact ⟨hp'.thin_nonempty hn i (u := 0) hu hbd, fun _ hx ↦ hx.1,
      fun _ hx _ hy ↦ chosen_unique hx.2 hy.2⟩

/-- Lemma 2.37 (pre:cover), successive refinements as in Lemma 7.2. -/
theorem Fibers.refine_coordinates (hp : Fibers S P) (hn : 0 < n)
    (hne : ∀ u ∈ D, (P u).Nonempty) (hbd : ∀ u ∈ D, Bornology.IsBounded (P u))
    (r : ℕ) (hr : r ≤ n) :
    ∃ Q : Point m → Set (Point n), Fibers S Q ∧ ∀ u ∈ D, (Q u).Nonempty ∧ Q u ⊆ P u ∧
      ∀ x ∈ Q u, ∀ y ∈ Q u, ∀ i : Fin n, i.val < r → x i = y i := by
  induction r with
  | zero =>
    exact ⟨P, hp, fun u hu ↦ ⟨hne u hu, Subset.rfl,
      fun _ _ _ _ _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩⟩
  | succ r ih =>
    obtain ⟨Q, hQ, h⟩ := ih (Nat.le_of_succ_le hr)
    let i : Fin n := ⟨r, hr⟩
    obtain ⟨R, hR, h'⟩ := hQ.fix_one hn i
    refine ⟨R, hR, fun u hu ↦ ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := h u hu
    obtain ⟨h₄, h₅, h₆⟩ := h' u h₁ ((hbd u hu).subset h₂)
    refine ⟨h₄, h₅.trans h₂, ?_⟩
    intro x hx y hy j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | he
    · exact h₃ x (h₅ hx) y (h₅ hy) j hlt
    · rw [show j = i from Fin.ext he]
      exact h₆ x hx y hy

/-- Lemma 2.37 (pre:cover), the bounded-fiber selection over a definable
base. No assumption of closedness is needed. -/
theorem Fibers.bounded_choice (hp : Fibers S P) (hm : 0 < m) (hn : 0 < n)
    (hd : S.DefSet D) (hne : ∀ u ∈ D, (P u).Nonempty)
    (hbd : ∀ u ∈ D, Bornology.IsBounded (P u)) :
    ∃ f : Point m → Point n, S.DefMap D f ∧ ∀ u ∈ D, f u ∈ P u := by
  obtain ⟨Q, hQ, h⟩ := hp.refine_coordinates hn hne hbd n le_rfl
  have he (u : Point m) : ∃ x, u ∈ D → x ∈ Q u := by
    by_cases hu : u ∈ D
    · exact (h u hu).1.imp (fun _ hx _ ↦ hx)
    · exact ⟨0, fun hh ↦ (hu hh).elim⟩
  choose f hf using he
  refine ⟨f, ?_, fun u hu ↦ (h u hu).2.1 (hf u hu)⟩
  apply map_of_test
  apply iff_test (((first m n).mem (Nat.add_pos_left hm _) hm hd).conj hQ)
  intro w
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨hx, PiLp.ext fun i ↦ (h _ hx).2.2 _ hy _ (hf _ hx) i i.isLt⟩
  · rintro ⟨hx, hy⟩
    exact ⟨hx, hy.symm ▸ hf _ hx⟩

#print axioms Fibers
#print axioms Fibers.test
#print axioms Fibers.fix_one
#print axioms Fibers.refine_coordinates
#print axioms Fibers.bounded_choice

/-- Lemma 2.37 (pre:cover), retain points with squared norm within one
of the infimum. The comparison is definable without choosing a minimizer. -/
theorem Fibers.choice (hp : Fibers S P) (hm : 0 < m) (hn : 0 < n)
    (hd : S.DefSet D) (hne : ∀ u ∈ D, (P u).Nonempty) :
    ∃ f : Point m → Point n, S.DefMap D f ∧ ∀ u ∈ D, f u ∈ P u := by
  let Q := fun u ↦ {x ∈ P u | ∀ y ∈ P u, ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 + 1}
  have hQ : Fibers S Q := by
    refine Test.conj hp ?_
    apply all_points (Nat.add_pos_right m hn) hn
    exact both (hp.test hn (Nat.add_pos_right _ hn) ((first m n).lift n) (second _ _))
      (((second m n).lift n).sq.le ((second _ _).sq.add (Formula.const 1)) S)
  have hQne (u) (hu : u ∈ D) : (Q u).Nonempty := by
    let A := (fun x ↦ ‖x‖ ^ 2) '' P u
    have ha : A.Nonempty := (hne u hu).image _
    have hb : BddBelow A := by
      refine ⟨0, ?_⟩
      rintro _ ⟨x, _, rfl⟩
      exact sq_nonneg _
    obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt ha
      (show sInf A < sInf A + 1 from lt_add_one _)
    exact ⟨x, hx, fun y hy ↦ hlt.le.trans
      (add_le_add_left (csInf_le hb (mem_image_of_mem _ hy)) 1)⟩
  have hQbd (u) (hu : u ∈ D) : Bornology.IsBounded (Q u) := by
    obtain ⟨y, hy⟩ := hne u hu
    exact isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (‖y‖ ^ 2 + 1),
      fun x hx ↦ Real.le_sqrt_of_sq_le (hx.2 y hy)⟩
  obtain ⟨f, hf, hf'⟩ := hQ.bounded_choice hm hn hd hQne hQbd
  exact ⟨f, hf, fun u hu ↦ (hf' u hu).1⟩

#print axioms Fibers.choice

end DefinableGradient.Cover

