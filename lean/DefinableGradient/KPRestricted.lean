module

public import DefinableGradient.KPLiftSheet

/-! # Local restrictions of the projection to individual sheets -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
open scoped NNReal
namespace DefinableGradient.KP
open OMinimal Formula Minimum Cover

variable {S : OMinimal} {m n : ℕ} {E A : Set (Point n)}
  {i : Fin m ↪ Fin n} {K : ℝ} {F : Point m → Point n}

/-- Lemma 2.37 (pre:cover), external KP input. Intersect the set with
one graph. No full ambient cylinder is identified with this sheet. -/
def sheet (E : Set (Point n)) (i : Fin m ↪ Fin n) (F : Point m → Point n) :=
  {z ∈ E | F (select i z) = z}

/-- Lemma 2.37 (pre:cover), external KP input. Test a secant estimate
on the sheet using the distance between the projected points. -/
def controlled (K : ℝ) (i : Fin m ↪ Fin n) (A : Set (Point n)) :=
  {z ∈ A | ∃ r : ℝ, 0 < r ∧ ∀ w ∈ A, ‖select i (w - z)‖ < r →
    ‖w - z‖ ≤ K * ‖select i (w - z)‖}

/-- Lemma 2.37 (pre:cover), external KP input. All membership tests
for a scalar tuple take place in the given o-minimal structure. -/
theorem sheet_def (hm : 0 < m) (hd : S.DefSet E)
    (hf : ∀ a, S.DefScalar univ (fun x ↦ F x a)) : S.DefSet (sheet E i F) := by
  have hn := (i ⟨0,hm⟩).pos
  have hπ : Tuple (select i) := fun j ↦ coord (i j)
  apply Test.conj (show Test S (fun z ↦ z ∈ E) from hd)
  apply iff_test (Test.all _ (fun a ↦ scalar (hf a) hn hm hπ (coord a)))
  exact fun z ↦ ⟨fun h ↦ PiLp.ext (fun a ↦ (h a).2.symm),
    fun h a ↦ ⟨mem_univ _,congrArg (fun y : Point n ↦ y a) h.symm⟩⟩

/-- Lemma 2.37 (pre:cover), external KP input. The controlled part
of each sheet is definable by polynomial inequalities and quantification. -/
theorem controlled_def (hn : 0 < n) (hd : S.DefSet A) (hk : 0 ≤ K) :
    S.DefSet (controlled K i A) := by
  have h (z : Point n) : (∃ r : ℝ, 0 < r ∧ ∀ w ∈ A, ‖select i (w - z)‖ ^ 2 < r ^ 2 →
      ‖w - z‖ ^ 2 ≤ K ^ 2 * ‖select i (w - z)‖ ^ 2) ↔
      (∃ r : ℝ, 0 < r ∧ ∀ w ∈ A, ‖select i (w - z)‖ < r →
        ‖w - z‖ ≤ K * ‖select i (w - z)‖) := by
    apply exists_congr
    intro r
    apply and_congr_right
    intro hr
    simp only [sq_lt_sq₀ (norm_nonneg _) hr.le, ← mul_pow,
      sq_le_sq₀ (norm_nonneg _) (mul_nonneg hk (norm_nonneg _))]
  apply Test.conj (show Test S (fun z ↦ z ∈ A) from hd)
  apply iff_test _ h
  apply exists_real hn
  have hr := second n 1 0
  apply Test.conj ((Formula.const 0).lt hr S)
  apply all_points (Nat.succ_pos _) hn
  have hw := second (n + 1) n
  have ht := hw.sub ((first n 1).lift n)
  have hπ : Tuple (fun z ↦ select i
      (last (n + 1) n z - fstCoord n 1 (fstCoord (n + 1) n z))) :=
    fun j ↦ ht (i j)
  exact both (hw.mem (Nat.add_pos_right _ hn) hn hd)
    (both (hπ.sq.lt (hr.lift n).sq S)
      (ht.sq.le ((Formula.const (K ^ 2)).mul hπ.sq) S))

/-- Lemma 2.37 (pre:cover), external KP input. The inverse image of
a subset of the projected sheet is taken inside that sheet. -/
theorem sheet_image (hm : 0 < m) (hd : S.DefSet (sheet E i F))
    {W : Set (Point m)} (hw : S.DefSet W) (hs : W ⊆ select i '' sheet E i F) :
    S.DefSet (F '' W) := by
  have hπ : Tuple (select i) := fun j ↦ coord (i j)
  have he : F '' W = {z ∈ sheet E i F | select i z ∈ W} := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨y,hy,rfl⟩ := hs hx
      rw [hy.2]
      exact ⟨hy,hx⟩
    · exact fun h ↦ ⟨_,h.2,h.1.2⟩
  rw [he]
  exact (show Test S (fun z ↦ z ∈ sheet E i F) from hd).conj (hπ.mem (i ⟨0,hm⟩).pos hm hw)

#print axioms sheet
#print axioms controlled
#print axioms sheet_def
#print axioms controlled_def
#print axioms sheet_image

end DefinableGradient.KP
