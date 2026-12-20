module

public import DefinableGradient.CoverRefine

/-! # Descent from codimension-one pieces in the finite graph cover -/

@[expose] public section
noncomputable section
open Set WithLp
namespace DefinableGradient.Cover
open Minimum
variable {S : OMinimal} {n m j : ℕ} {E : Set (Point n)}

/-- Lemma 2.37 (pre:cover), restrict each intermediate piece to the
original set before descending in dimension. The resulting family is
a finite union of the finite refinements of these restrictions. -/
theorem ProjectionPieces.refine (hj : j < m) {hm : m < n}
    (hp : ProjectionPieces S hm E) (hd : S.DefSet E) (he : dimension E ≤ (j : EReal))
    (hsmall : ∀ T : Set (Point m), S.DefSet T → dimension T ≤ (j : EReal) →
      ProjectionPieces S hj T) : ProjectionPieces S (hj.trans hm) E := by
  obtain ⟨P, hP, hc, hw⟩ := hp
  have h (W : P) : ProjectionPieces S (hj.trans hm) (E ∩ W.val) := by
    obtain ⟨hW, R, C, hC, hl⟩ := hw W W.property
    have hdef : S.DefSet (E ∩ W.val) :=
      (show Test S (fun z ↦ z ∈ E) from hd).conj (show Test S (fun z ↦ z ∈ W.val) from hW)
    have hdim : dimension (E ∩ W.val) ≤ dimension E := by
      apply sSup_le
      rintro _ ⟨k, i, rfl, h⟩
      exact le_sSup ⟨k, i, rfl, h.mono (interior_mono (image_mono inter_subset_left))⟩
    exact refine_projection hj hm hdef (R := R) hC
      (fun x hx y hy ↦ hl x hx.2 y hy.2) (hdim.trans he) hsmall
  unfold ProjectionPieces at h
  choose Q hQ hcover hpieces using h
  let := hP.to_subtype
  refine ⟨⋃ W, Q W, finite_iUnion hQ, ?_, ?_⟩
  · intro t ht
    obtain ⟨W, hW, htW⟩ := hc t ht
    obtain ⟨A, hA, htA⟩ := hcover ⟨W,hW⟩ t ⟨ht, htW⟩
    exact ⟨A, mem_iUnion.mpr ⟨⟨W,hW⟩,hA⟩, htA⟩
  · intro A hA
    obtain ⟨W, hW⟩ := mem_iUnion.mp hA
    exact hpieces W A hW

#print axioms ProjectionPieces.refine

/-- Lemma 2.37 (pre:cover), reduction for j ≥ 2. The open geometric input
is the one-coordinate reduction of definable sets with empty interior. -/
theorem projection_descent {S : OMinimal} {n j : ℕ} (hj : j < n) (hhigh : 2 ≤ j)
    {E : Set (Point n)} (hd : S.DefSet E) (he : dimension E ≤ (j : EReal))
    (hyp : ∀ (m : ℕ), 2 ≤ m → ∀ T : Set (Point (m + 1)), S.DefSet T → interior T = ∅ →
      ProjectionPieces S (Nat.lt_succ_self m) T) : ProjectionPieces S hj E := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ hj).elim
  | succ m ih =>
    have hlo := Nat.le_of_lt_succ hj
    have h0 := Boundary.small_interior E
      (he.trans_lt (show (j : EReal) < ((m + 1 : ℕ) : EReal) by exact_mod_cast hj))
    have hp := hyp m (hhigh.trans hlo) E hd h0
    rcases lt_or_eq_of_le hlo with hlt | rfl
    · exact hp.refine hlt hd he (fun T hT hT' ↦ ih hlt hT hT')
    · exact hp

#print axioms projection_descent

end DefinableGradient.Cover

