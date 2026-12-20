module

public import DefinableGradient.ScalarStackCells
public import DefinableGradient.ScalarCompatibleTests

/-! # Cylindrical decomposition for scalar alternation -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.ScalarCounts
open Formula OMinimal Minimum

variable {S : OMinimal} {m p : ℕ} {U : Set (Point m)} {A : Set (Point (m + 1))}
    {h : Fin p → Point m → ℝ}

/-- Lemma 2.39 (lem:scalar-crossing). The interval between two points of
a vertical band remains in that band, including either unbounded band. -/
theorem in_band_interval {u : Point m} {a b : ℝ} {k : Fin (p + 1)}
    (ha : InBand h k u a) (hb : InBand h k u b) {v : ℝ} (hv : v ∈ uIcc a b) :
    InBand h k u v :=
  ⟨fun i hi ↦ (lt_min (ha.1 i hi) (hb.1 i hi)).trans_le hv.1,
   fun i hi ↦ hv.2.trans_lt (max_lt (ha.2 i hi) (hb.2 i hi))⟩

/-- Lemma 2.39 (lem:scalar-crossing). A strictly ordered section cannot
meet a band. For an end band only the finite neighboring endpoint is used. -/
theorem in_band_ne_height {u : Point m} {v : ℝ} {k : Fin (p + 1)}
    (ho : StrictMono (fun i ↦ h i u)) (hv : InBand h k u v) (i : Fin p) :
    h i u ≠ v := by
  by_cases hlow : i.val < k.val
  · let j : Fin p := ⟨k.val - 1, by omega⟩
    have hij : i ≤ j := show i.val ≤ k.val - 1 by omega
    exact (lt_of_le_of_lt (ho.monotone hij) (hv.1 j (by dsimp [j]; omega))).ne
  · let j : Fin p := ⟨k.val, by omega⟩
    have hji : j ≤ i := show k.val ≤ i.val by omega
    exact (lt_of_lt_of_le (hv.2 j rfl) (ho.monotone hji)).ne'

/-- Lemma 2.39 (lem:scalar-crossing). Covering the fiber frontier by the
sections makes membership constant throughout each interval cell. -/
theorem band_constancy {u : Point m} {a b : ℝ} {k : Fin (p + 1)}
    (ho : StrictMono (fun i ↦ h i u))
    (hf : ∀ v ∈ frontier {t : ℝ | concatenate u (singletonCoord t) ∈ A}, ∃ i, h i u = v)
    (ha : InBand h k u a) (hb : InBand h k u b) :
    concatenate u (singletonCoord a) ∈ A ↔ concatenate u (singletonCoord b) ∈ A := by
  apply interval_membership (E := {t : ℝ | concatenate u (singletonCoord t) ∈ A})
  intro v hv hfr
  obtain ⟨i,hi⟩ := hf v hfr
  exact in_band_ne_height ho (in_band_interval ha hb hv) i hi

/-- Lemma 2.39 (lem:scalar-crossing). Definability of the bases where a
section belongs to the given set. -/
theorem section_incidence_def (hd : S.DefSet A) (hh : ∀ i, S.DefScalar U (h i)) (i : Fin p) :
    S.DefSet {x ∈ U | concatenate x (singletonCoord (h i x)) ∈ A} := by
  by_cases hm : 0 < m
  · have ht : Test S (fun x : Point m ↦ ∃ v : ℝ, (x ∈ U ∧ v = h i x) ∧
        concatenate x (singletonCoord v) ∈ A) := by
      apply exists_real hm
      exact (value_test (Nat.succ_pos _) (hh i) (first m 1) (second m 1 0)).conj
        (((first m 1).cat (second m 1 0).single).mem (Nat.succ_pos _) (Nat.succ_pos _) hd)
    exact iff_test ht (fun x ↦ ⟨fun ⟨_,⟨hx,rfl⟩,hz⟩ ↦ ⟨hx,hz⟩,fun ⟨hx,hz⟩ ↦ ⟨_,⟨hx,rfl⟩,hz⟩⟩)
  · obtain rfl : m = 0 := by omega
    exact S.all_zero _

/-- Lemma 2.39 (lem:scalar-crossing). Test whether the open band meets
the given fiber, using strict inequalities for each finite endpoint. -/
theorem band_incidence_def (hd : S.DefSet A) (hu : S.DefSet U)
    (hh : ∀ i, S.DefScalar U (h i)) (k : Fin (p + 1)) :
    S.DefSet {x ∈ U | ∃ v, InBand h k x v ∧ concatenate x (singletonCoord v) ∈ A} := by
  by_cases hm : 0 < m
  · let π := fstCoord m 1
    let t := fun z : Point (m + 1) ↦ last m 1 z 0
    have hU := (first m 1).mem (Nat.succ_pos m) hm hu
    have left (i : Fin p) : Test S (fun z ↦ π z ∈ U ∧ h i (π z) < t z) := by
      have e : Test S (fun z ↦ ∃ r : ℝ, (π z ∈ U ∧ r = h i (π z)) ∧ r < t z) := by
        apply exists_real (Nat.succ_pos m)
        exact (value_test (Nat.succ_pos _) (hh i) ((first m 1).lift 1) (second _ 1 0)).conj
          ((second _ 1 0).lt ((second m 1 0).lift 1) S)
      exact iff_test e (fun _ ↦ ⟨fun ⟨_,⟨hx,rfl⟩,hz⟩ ↦ ⟨hx,hz⟩,fun ⟨hx,hz⟩ ↦ ⟨_,⟨hx,rfl⟩,hz⟩⟩)
    have right (i : Fin p) : Test S (fun z ↦ π z ∈ U ∧ t z < h i (π z)) := by
      have e : Test S (fun z ↦ ∃ r : ℝ, (π z ∈ U ∧ r = h i (π z)) ∧ t z < r) := by
        apply exists_real (Nat.succ_pos m)
        exact (value_test (Nat.succ_pos _) (hh i) ((first m 1).lift 1) (second _ 1 0)).conj
          (((second m 1 0).lift 1).lt (second _ 1 0) S)
      exact iff_test e (fun _ ↦ ⟨fun ⟨_,⟨hx,rfl⟩,hz⟩ ↦ ⟨hx,hz⟩,fun ⟨hx,hz⟩ ↦ ⟨_,⟨hx,rfl⟩,hz⟩⟩)
    have guarded {P : Point (m + 1) → Prop} (Q : Prop) (d : Test S P) :
        Test S (fun x ↦ Q → P x) := by
      by_cases q : Q
      · simpa only [q,true_implies] using d
      · simpa only [q,false_implies] using Test.true_test S (m + 1)
    have hband : Test S (fun z ↦ π z ∈ U ∧ InBand h k (π z) (t z)) := by
      have hl := Test.all _ (fun i ↦ guarded (i.val + 1 = k.val) (left i))
      have hr := Test.all _ (fun i ↦ guarded (i.val = k.val) (right i))
      apply iff_test (hU.conj (hl.conj hr))
      intro z
      exact ⟨fun ⟨hx,hl,hr⟩ ↦ ⟨hx,fun i hi ↦ (hl i hi).2,fun i hi ↦ (hr i hi).2⟩,
        fun ⟨hx,hl,hr⟩ ↦ ⟨hx,fun i hi ↦ ⟨hx,hl i hi⟩,fun i hi ↦ ⟨hx,hr i hi⟩⟩⟩
    have hd' : Test S (fun x : Point m ↦ ∃ v : ℝ, (x ∈ U ∧ InBand h k x v) ∧
        concatenate x (singletonCoord v) ∈ A) :=
      exists_real hm (hband.conj (((first m 1).cat (second m 1 0).single).mem
        (Nat.succ_pos _) (Nat.succ_pos _) hd))
    exact iff_test hd' (fun _ ↦ ⟨fun ⟨v,⟨hx,h⟩,hz⟩ ↦ ⟨hx,v,h,hz⟩,
      fun ⟨hx,v,h,hz⟩ ↦ ⟨v,⟨hx,h⟩,hz⟩⟩)
  · obtain rfl : m = 0 := by omega
    exact S.all_zero _

#print axioms in_band_interval
#print axioms in_band_ne_height
#print axioms band_constancy
#print axioms section_incidence_def
#print axioms band_incidence_def

end DefinableGradient.ScalarCounts
