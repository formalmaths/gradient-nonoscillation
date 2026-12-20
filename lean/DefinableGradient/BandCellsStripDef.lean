module

public import DefinableGradient.BandCellsPositions

/-! # Definable strips and the initial stack over a point -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.BandCells
open Matrix OMinimal Formula Minimum NormalChart Cover

open ScalarCounts Blocks

variable {S : OMinimal} {d q : ℕ} {ι : Type} [Finite ι]
  {U : Set (Point d)} {A : ι → Set (Point (d + 1))} {h : Fin q → Point d → ℝ}

/-- Lemma 3.24 (lem:band-cells). Definability of an entire strip in the
ambient space, including when the base is a point and either end is infinite. -/
theorem strip_def (hu : S.DefSet U) (hne : U.Nonempty)
    (hh : ∀ i, S.DefScalar univ (h i)) (k : Fin (q + 1)) : S.DefSet (stackBand U h k) := by
  let π := fstCoord d 1
  let t := fun z : Point (d + 1) ↦ z (Fin.last d)
  have hU : Test S (fun z ↦ π z ∈ U) := by
    rcases Nat.eq_zero_or_pos d with rfl|hd
    · exact iff_test (Test.true_test S _) (fun _ ↦ by simp [hne.eq_univ])
    · exact (first d 1).mem (Nat.succ_pos _) hd hu
  have hl (i : Fin q) : Test S (fun z ↦ h i (π z) < t z) := by
    have H : Test S (fun z ↦ ∃ r : ℝ, (π z ∈ univ ∧ r = h i (π z)) ∧ r < t z) := by
      apply exists_real (Nat.succ_pos _)
      exact (value_test (Nat.succ_pos _) (hh i) ((first d 1).lift 1) (second _ 1 0)).conj
        ((second _ 1 0).lt ((coord (Fin.last d)).lift 1) S)
    simpa using H
  have hr (i : Fin q) : Test S (fun z ↦ t z < h i (π z)) := by
    have H : Test S (fun z ↦ ∃ r : ℝ, (π z ∈ univ ∧ r = h i (π z)) ∧ t z < r) := by
      apply exists_real (Nat.succ_pos _)
      exact (value_test (Nat.succ_pos _) (hh i) ((first d 1).lift 1) (second _ 1 0)).conj
        (((coord (Fin.last d)).lift 1).lt (second _ 1 0) S)
    simpa using H
  have guard {P : Point (d + 1) → Prop} (Q : Prop) (hp : Test S P) :
      Test S (fun x ↦ Q → P x) := by
    by_cases hq : Q
    · simpa only [hq,true_implies] using hp
    · simpa only [hq,false_implies] using Test.true_test S (d + 1)
  have L := Test.all _ (fun i ↦ guard (i.val + 1 = k.val) (hl i))
  have R := Test.all _ (fun i ↦ guard (i.val = k.val) (hr i))
  exact iff_test (hU.conj (L.conj R)) (fun _ ↦ in_strip.symm)

/-- Lemma 3.24 (lem:band-cells). The smooth stack over the point U,
needed to start the decomposition in the first coordinate. -/
theorem point_stack {A : ι → Set (Point (0 + 1))} (ha : ∀ i, S.DefSet (A i)) :
    ∃ (q : ℕ) (h : Fin q → Point 0 → ℝ), (∀ i, S.DefScalar univ (h i)) ∧
      (∀ i, ContDiffOn ℝ 2 (h i) univ) ∧ (∀ x, StrictMono (fun i ↦ h i x)) ∧
      ∀ i, StackCompatible univ h (A i) := by
  classical
  have hf := (boundary_fibers ha).2.1 0
  let t := hf.toFinset
  let e : Fin t.card ↪o ℝ := t.orderEmbOfFin rfl
  let h := fun i (_ : Point 0) ↦ e i
  have hh (i) : S.DefScalar univ (h i) := RankAux.point_def S _ _
  have hs (x : Point 0) (_ : x ∈ univ) :
      StrictMono (fun i ↦ h i x) ∧ range (fun i ↦ h i x) = boundaries A x := by
    rw [Subsingleton.elim x 0]
    refine ⟨e.strictMono,?_⟩
    change range (t.orderEmbOfFin rfl) = _
    rw [Finset.range_orderEmbOfFin]
    exact hf.coe_toFinset
  obtain ⟨F,_,hp,hc⟩ := fixed_incidence (S.all_zero _) ha hh hs
  obtain ⟨W,⟨hw,hw0⟩,_⟩ := hp.2 0 (mem_univ _)
  have he := (hc W hw).2
  rw [show W = univ from (show W.Nonempty from ⟨0,hw0⟩).eq_univ] at he
  exact ⟨_,h,hh,fun _ ↦ contDiffOn_const,fun _ ↦ e.strictMono,he⟩

#print axioms strip_def
#print axioms point_stack

end DefinableGradient.Levels.BandCells
