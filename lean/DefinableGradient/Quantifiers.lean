module

public import DefinableGradient.Formula

/-! # Projections, substitution and tests for function graphs -/

@[expose] public section
noncomputable section
open Set WithLp MvPolynomial
namespace DefinableGradient.Formula
open Minimum OMinimal
variable {S : OMinimal} {k n m : ℕ}

theorem iff_test {P Q : Point k → Prop} (h : Test S P) (he : ∀ x, P x ↔ Q x) : Test S Q :=
  (funext fun x ↦ propext (he x) : P = Q) ▸ h

theorem both {P Q : Point k → Prop} (hp : Test S P) (hq : Test S Q) :
    Test S (fun x ↦ P x → Q x) := by
  simpa only [not_and, not_not] using (hp.conj hq.neg).neg

/-- Definition 1.4 (definition:o-minimal-structure), block projection. -/
theorem exists_point (hk : 0 < k) (hn : 0 < n) {P : Point k → Point n → Prop}
    (h : Test S (fun x ↦ P (fstCoord k n x) (last k n x))) :
    Test S (fun y ↦ ∃ u, P y u) := by
  have e := Test.exists_mem hk hn
    (show S.DefSet (univ : Set (Point n)) from Test.true_test S _) h
  simpa only [mem_univ, true_and, fstCoord_concat, last_concat] using e

theorem all_points (hk : 0 < k) (hn : 0 < n) {P : Point k → Point n → Prop}
    (h : Test S (fun x ↦ P (fstCoord k n x) (last k n x))) :
    Test S (fun y ↦ ∀ u, P y u) := by
  simpa only [not_exists, not_not] using
    (exists_point hk hn (P := fun x y ↦ ¬P x y) h.neg).neg

theorem exists_real (hk : 0 < k) {P : Point k → ℝ → Prop}
    (h : Test S (fun x ↦ P (fstCoord k 1 x) (last k 1 x 0))) :
    Test S (fun y ↦ ∃ u, P y u) := by
  apply iff_test (exists_point hk one_pos (P := fun x y ↦ P x (y 0)) h)
  intro x
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y 0, hy⟩, fun ⟨y, hy⟩ ↦ ⟨singletonCoord y, hy⟩⟩

theorem all_reals (hk : 0 < k) {P : Point k → ℝ → Prop}
    (h : Test S (fun x ↦ P (fstCoord k 1 x) (last k 1 x 0))) :
    Test S (fun y ↦ ∀ u, P y u) := by
  simpa only [not_exists, not_not] using
    (exists_real hk (P := fun x y ↦ ¬P x y) h.neg).neg

/-- Definition 1.4 (definition:o-minimal-structure), substitute a tuple of
polynomial expressions into an arbitrary definable set. -/
theorem Tuple.mem {v : Point k → Point n} (hv : Tuple v) (hk : 0 < k) (hn : 0 < n)
    {A : Set (Point n)} (ha : S.DefSet A) : Test S (fun x ↦ v x ∈ A) := by
  have h := Test.exists_mem hk hn ha ((hv.lift n).eq (second k n) S)
  simp only [fstCoord_concat, last_concat] at h
  exact iff_test h fun x ↦ ⟨fun ⟨u, hu, he⟩ ↦ he.symm ▸ hu, fun hx ↦ ⟨_, hx, rfl⟩⟩

/-- Definition 1.5 (definition:definable-function), test the restricted graph. -/
theorem graph {A : Set (Point n)} {f : Point n → Point m} (hf : S.DefMap A f)
    {x : Point k → Point n} {y : Point k → Point m}
    (hk : 0 < k) (hn : 0 < n) (hx : Tuple x) (hy : Tuple y) :
    Test S (fun t ↦ x t ∈ A ∧ y t = f (x t)) := by
  apply iff_test ((hx.cat hy).mem hk (Nat.add_pos_left hn _) hf)
  intro t
  constructor
  · rintro ⟨v, hv, he⟩
    have ex := congrArg (fstCoord n m) he
    have ey := congrArg (last n m) he
    simp only [fstCoord_concat] at ex
    simp only [last_concat] at ey
    subst v
    exact ⟨hv, ey.symm⟩
  · exact fun h ↦ ⟨x t, h.1, by rw [h.2]⟩

theorem scalar {A : Set (Point n)} {f : Point n → ℝ} (hf : S.DefScalar A f)
    {x : Point k → Point n} {y : Point k → ℝ}
    (hk : 0 < k) (hn : 0 < n) (hx : Tuple x) (hy : Term y) :
    Test S (fun t ↦ x t ∈ A ∧ y t = f (x t)) := by
  apply iff_test (graph hf hk hn hx hy.single)
  intro t
  exact and_congr_right fun _ ↦ ⟨fun h ↦ congrArg (fun u : Point 1 ↦ u 0) h,
    fun h ↦ congrArg singletonCoord h⟩

theorem map_of_test {A : Set (Point n)} {f : Point n → Point m}
    (h : Test S (fun t ↦ fstCoord n m t ∈ A ∧ last n m t = f (fstCoord n m t))) :
    S.DefMap A f := by
  apply iff_test (Q := fun t ↦ t ∈ (fun x ↦ concatenate x (f x)) '' A) h
  intro t
  constructor
  · rintro ⟨ht, he⟩
    exact ⟨_, ht, by dsimp only; rw [← he, split_coords]⟩
  · rintro ⟨x, hx, rfl⟩
    simp only [fstCoord_concat, last_concat, hx, and_self]

theorem scalar_of_test {A : Set (Point n)} {f : Point n → ℝ}
    (h : Test S (fun t ↦ fstCoord n 1 t ∈ A ∧ last n 1 t 0 = f (fstCoord n 1 t))) :
    S.DefScalar A f := by
  apply map_of_test
  apply iff_test h
  intro t
  apply and_congr_right
  intro _
  exact ⟨fun he ↦ PiLp.ext (fun i ↦ by rw [Fin.fin_one_eq_zero i]; exact he),
    fun he ↦ congrArg (fun x : Point 1 ↦ x 0) he⟩

end DefinableGradient.Formula
