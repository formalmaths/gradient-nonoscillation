module

public import DefinableGradient.ScalarChoice

/-! # Bounded definable selection by successive coordinate projections -/

@[expose] public section
noncomputable section
open Set WithLp MvPolynomial
namespace DefinableGradient.Formula
open Minimum OMinimal
variable {S : OMinimal} {k n m : ℕ}

/-- Polynomial substitution in a scalar term. -/
theorem Term.comp {u : Point k → ℝ} {v : Point m → Point k}
    (hu : Term u) (hv : Tuple v) : Term (fun x ↦ u (v x)) := by
  obtain ⟨p, hp⟩ := hu
  simp_rw [← hp]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using (Formula.const (k := m) a)
  | add p q ih jh => simpa only [map_add] using ih.add jh
  | mul_X p i ih => simpa only [map_mul, eval_X] using ih.mul (hv i)

/-- Definability of a family of fibers, tested after every polynomial substitution. -/
def Family (S : OMinimal) (P : ℝ → Set (Point n)) : Prop :=
  ∀ {k : ℕ}, 0 < k → ∀ {u : Point k → ℝ} {y : Point k → Point n},
    Term u → Tuple y → Test S (fun w ↦ y w ∈ P (u w))

variable {P : ℝ → Set (Point n)} {I : Set ℝ}

/-- Lemma 7.2 (lem:open-cluster), one coordinate projection of a fiber. -/
theorem Family.proj (hp : Family S P) (hn : 0 < n) (i : Fin n)
    (hk : 0 < k) {u t : Point k → ℝ} (hu : Term u) (ht : Term t) :
    Test S (fun w ↦ t w ∈ (fun y : Point n ↦ y i) '' P (u w)) := by
  apply exists_point hk hn (P := fun w y ↦ y ∈ P (u w) ∧ y i = t w)
  exact (hp (Nat.add_pos_left hk _) (hu.lift n) (second _ _)).conj
    (((second k n) i).eq (ht.lift n) S)

/-- Lemma 7.2 (lem:open-cluster), retain exactly the vectors whose i-th coordinate
is the chosen value of the i-th projection. -/
def thin (P : ℝ → Set (Point n)) (i : Fin n) (u : ℝ) :=
  {y ∈ P u | Chosen ((fun z : Point n ↦ z i) '' P u) (y i)}

theorem Family.thin (hp : Family S P) (hn : 0 < n) (i : Fin n) :
    Family S (Formula.thin P i) := by
  intro k hk u y hu hy
  refine (hp hk hu hy).conj (chosen_test hk (B := fun w ↦
    (fun z : Point n ↦ z i) '' P (u w)) (hy i) ?_)
  intro m hm f t hf ht
  exact hp.proj hn i hm (hu.comp hf) ht

theorem Family.thin_nonempty (hp : Family S P) (hn : 0 < n) (i : Fin n)
    {u : ℝ} (hne : (P u).Nonempty) (hbd : Bornology.IsBounded (P u)) :
    (Formula.thin P i u).Nonempty := by
  let B := (fun z : Point n ↦ z i) '' P u
  have hf : FiniteConvexUnion B :=
    S.line ((S.defSet_pos one_pos _).mp (hp.proj hn i one_pos (Formula.const u) (coord 0)))
  have hb : Bornology.IsBounded B := by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbd
    refine isBounded_iff_forall_norm_le.mpr ⟨R, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (PiLp.norm_apply_le x i).trans (hR _ hx)
  obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := (choose_scalar (hne.image _) hb hf).1
  exact ⟨x, hx, h⟩

/-- Lemma 7.2 (lem:open-cluster), after r steps the first r coordinates
are uniquely determined and the fibers remain nonempty. -/
theorem Family.refine_coordinates (hp : Family S P) (hn : 0 < n)
    (hne : ∀ u ∈ I, (P u).Nonempty) (hbd : ∀ u ∈ I, Bornology.IsBounded (P u))
    (r : ℕ) (hr : r ≤ n) :
    ∃ Q : ℝ → Set (Point n), Family S Q ∧ ∀ u ∈ I, (Q u).Nonempty ∧ Q u ⊆ P u ∧
      ∀ x ∈ Q u, ∀ y ∈ Q u, ∀ i : Fin n, i.val < r → x i = y i := by
  induction r with
  | zero =>
    exact ⟨P, hp, fun u hu ↦ ⟨hne u hu, Subset.rfl,
      fun _ _ _ _ _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩⟩
  | succ r ih =>
    obtain ⟨Q, hQ, h⟩ := ih (Nat.le_of_succ_le hr)
    let i : Fin n := ⟨r, hr⟩
    refine ⟨Formula.thin Q i, hQ.thin hn i, fun u hu ↦ ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := h u hu
    refine ⟨hQ.thin_nonempty hn i h₁ ((hbd u hu).subset h₂), fun _ hx ↦ h₂ hx.1, ?_⟩
    intro x hx y hy j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | he
    · exact h₃ x hx.1 y hy.1 j hlt
    · have hj' : j = i := Fin.ext he
      subst j
      exact chosen_unique hx.2 hy.2

/-- Lemma 7.2 (lem:open-cluster), the bounded-fiber instance of definable
choice required for eq:cluster-selection. No closed-fiber assumption. -/
theorem Family.select (hp : Family S P) (hn : 0 < n) (hi : Convex ℝ I)
    (hne : ∀ u ∈ I, (P u).Nonempty) (hbd : ∀ u ∈ I, Bornology.IsBounded (P u)) :
    ∃ σ : ℝ → Point n, (∀ u ∈ I, σ u ∈ P u) ∧
      S.DefMap (singletonCoord '' I) (fun w ↦ σ (w 0)) := by
  obtain ⟨Q, hQ, h⟩ := hp.refine_coordinates hn hne hbd n le_rfl
  have he (u : ℝ) : ∃ x, u ∈ I → x ∈ Q u := by
    by_cases hu : u ∈ I
    · exact (h u hu).1.imp (fun _ hx _ ↦ hx)
    · exact ⟨0, fun hh ↦ (hu hh).elim⟩
  choose σ hσ using he
  refine ⟨σ, fun u hu ↦ (h u hu).2.1 (hσ u hu), ?_⟩
  apply map_of_test
  have hu := (first 1 n) 0
  apply iff_test ((hu.inSet S hi).conj (hQ (Nat.add_pos_left one_pos n) hu (second 1 n)))
  intro w
  let x := fstCoord 1 n w
  constructor
  · rintro ⟨hx, hy⟩
    refine ⟨⟨x 0, hx, PiLp.ext (fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl)⟩, ?_⟩
    exact PiLp.ext fun i ↦ (h _ hx).2.2 _ hy _ (hσ _ hx) i i.isLt
  · rintro ⟨⟨u, hu', he'⟩, hy⟩
    have hx : x 0 ∈ I := by
      change fstCoord 1 n w 0 ∈ I
      rw [← he']
      exact hu'
    exact ⟨hx, hy.symm ▸ hσ _ hx⟩

#print axioms Family.select
end DefinableGradient.Formula
