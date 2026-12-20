module

public import DefinableGradient.Weight
public import DefinableGradient.DefinableProjection
import DefinableGradient.WeightOriginal
public import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Semialgebraic graphs in an arbitrary o-minimal structure

This connects Definitions 1.4–1.5 and 2.9. In particular the semialgebraic map
of Lemma 2.11 is definable, as used in the proof of the polar comparison.
-/

@[expose] public section
noncomputable section

open Set MvPolynomial WithLp
namespace DefinableGradient.Weight

variable (S : OMinimal)

/-- Definitions 1.4(i) and 2.9 (`def:semialgebraic`).
One polynomial sign test is the inverse image of a convex subset of the line. -/
theorem sign_test {n : ℕ} (hn : 0 < n) (p : MvPolynomial (Fin n) ℝ) (s : SignType) :
    {x : Point n | SignType.sign (eval x.ofLp p) = s} ∈ S.sets n hn := by
  cases s with
  | zero =>
    simp only [SignType.zero_eq_zero, sign_eq_zero_iff]
    exact S.polynomial hn p {0} (convex_singleton 0)
  | neg =>
    simp only [SignType.neg_eq_neg_one, sign_eq_neg_one_iff]
    exact S.polynomial hn p (Iio 0) (convex_Iio 0)
  | pos =>
    simp only [SignType.pos_eq_one, sign_eq_one_iff]
    exact S.polynomial hn p (Ioi 0) (convex_Ioi 0)

/-- Definitions 1.4(i,ii) and 2.9 (`def:semialgebraic`).
Intersect the coordinate tests, then take the finite union over accepted sign vectors. -/
theorem sign_vectors {n : ℕ} (hn : 0 < n) {r : ℕ} (A : Set (Fin r → SignType))
    (p : Fin r → MvPolynomial (Fin n) ℝ) :
    {x : Point n | (fun i ↦ SignType.sign (eval x.ofLp (p i))) ∈ A} ∈ S.sets n hn := by
  classical
  let f (x : Point n) (i : Fin r) := SignType.sign (eval x.ofLp (p i))
  have hvec (σ : Fin r → SignType) (I : Finset (Fin r)) :
      {x | ∀ i ∈ I, f x i = σ i} ∈ S.sets n hn := by
    induction I using Finset.induction_on with
    | empty =>
      simpa using S.polynomial hn 0 univ convex_univ
    | @insert i I hi ih =>
      have he : {x | ∀ j ∈ insert i I, f x j = σ j} =
          {x | f x i = σ i} ∩ {x | ∀ j ∈ I, f x j = σ j} := by
        ext x
        simp
      rw [he]
      exact (S.boolean hn (sign_test S hn (p i) (σ i)) ih).1
  have hall (σ : Fin r → SignType) : {x | f x = σ} ∈ S.sets n hn := by
    simpa only [funext_iff, Finset.mem_univ, forall_const] using hvec σ Finset.univ
  have hsub (B : Finset (Fin r → SignType)) : {x | f x ∈ B} ∈ S.sets n hn := by
    induction B using Finset.induction_on with
    | empty =>
      simpa using S.polynomial hn 0 ∅ convex_empty
    | @insert σ B hσ ih =>
      have he : {x | f x ∈ insert σ B} = {x | f x = σ} ∪ {x | f x ∈ B} := by
        ext x
        simp
      rw [he]
      exact (S.boolean hn (hall σ) ih).2.1
  simpa only [Set.mem_toFinset] using hsub A.toFinset

/-- Definition 2.9 (`def:semialgebraic`) implies Definition 1.5(ii)
(`definition:definable-function`) for the same function on the same domain. -/
theorem definable_of_semialgebraic {m n : ℕ+} {E : Set (Point m)}
    (f : Point m → Point n) (hf : Semialgebraic (m := m) (n := n)
      (E := E) (fun y ↦ f y.val)) : S.DefMap E f := by
  obtain ⟨r, A, p, hp⟩ := hf
  let k := Sum.elim (Fin.castAdd n.val : Fin m → Fin (m.val + n.val))
    (Fin.natAdd m.val : Fin n → Fin (m.val + n.val))
  let P := fun i ↦ rename k (p i)
  let B := {x : Point (m.val + n.val) | (fun i ↦ SignType.sign (eval x.ofLp (P i))) ∈ A}
  have hb (y : Point m) (z : Point n) :
      concatenate y z ∈ B ↔ (∃ _hy : y ∈ E, f y = z) := by
    change (fun i ↦ SignType.sign (eval (Fin.append y.ofLp z.ofLp) (rename k (p i)))) ∈ A ↔ _
    simp only [eval_rename, k, Fin.append_comp_sumElim]
    exact (hp y z).symm
  have he : (fun y ↦ concatenate y (f y)) '' E = B := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (hb y (f y)).mpr ⟨hy,rfl⟩
    · intro hx
      let y : Point m := toLp 2 (fun i : Fin m ↦ x (i.castAdd n.val))
      let z : Point n := toLp 2 (fun i : Fin n ↦ x (i.natAdd m.val))
      have hc : concatenate y z = x := by
        apply PiLp.ext
        exact congrFun (Fin.append_castAdd_natAdd (f := x.ofLp))
      obtain ⟨hy,hz⟩ := (hb y z).mp (hc.symm ▸ hx)
      exact ⟨y,hy,(congrArg (concatenate y) hz).trans hc⟩
  have hmn : 0 < m.val + n.val := Nat.add_pos_left m.property _
  unfold OMinimal.DefMap
  rw [he]
  exact (S.defSet_pos hmn B).mpr (sign_vectors S hmn A P)

/-- Lemma 2.11(i) (`lem:weight`) in the graph convention of Definition 1.5(ii). -/
theorem psi_definable (q : ℕ+) (β : ℚ) (hβ : β ∈ Set.Ioc (0 : ℚ) 1) :
    S.DefMap (V q) (extend (psi β)) := by
  apply definable_of_semialgebraic S (m := q) (n := q)
  have he : (fun y : ↥(V q) ↦ extend (psi β) y.val) = psi β := by
    funext y
    rw [extend, dite_eq_left y.property]
  rw [he]
  exact psi_semialgebraic_original q β hβ

#print axioms sign_test
#print axioms sign_vectors
#print axioms definable_of_semialgebraic
#print axioms psi_definable

end DefinableGradient.Weight
