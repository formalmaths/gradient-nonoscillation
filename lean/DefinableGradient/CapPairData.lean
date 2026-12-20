module

public import DefinableGradient.CapTraceOriginal
public import DefinableGradient.CapRecoveryOriginal
public import DefinableGradient.Comparison

/-! # Equal-energy pairs on the admissible sphere -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Control
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Levels.Choice WithLp
variable (B : Sections) {n : ℕ}
  {y : Point n → Point (B.C.m + 1)} {x : Point n → Point (B.C.k.val + B.C.k.val)}

/-- Lemma 5.8 (lem:cap-controls). The pairs P_y on the entire admissible sphere. -/
def pairs (y : Point (B.C.m + 1)) (x : Point (B.C.k.val + B.C.k.val)) : Prop :=
  let (z,w) := unpack B.C.k B.C.k x
  z ∈ B.dirs y ∧ w ∈ B.dirs y ∧ B.L.f (y,z) = B.L.f (y,w)

/-- Lemma 5.8 (lem:cap-controls, eq:cap-difference). Sum of angular norms. -/
def mass (y : Point (B.C.m + 1)) (x : Point (B.C.k.val + B.C.k.val)) :=
  let (z,w) := unpack B.C.k B.C.k x
  ‖B.L.p (y,z)‖ + ‖B.L.p (y,w)‖

/-- Lemma 5.8 (lem:cap-controls, eq:cap-difference). Difference of horizontal covectors. -/
def delta (y : Point (B.C.m + 1)) (x : Point (B.C.k.val + B.C.k.val)) :=
  let (z,w) := unpack B.C.k B.C.k x
  B.L.q (y,z) - B.L.q (y,w)

/-- Lemma 5.8 (lem:cap-controls, eq:cap-exceptional). The bad bases. -/
def exceptional := {y ∈ B.O | ∀ t ∈ Ioo (0 : ℝ) 1, ∃ x, pairs B y x ∧
    mass B y x < t * ‖delta B y x‖}

/-- Lemma 5.8 (lem:cap-controls). Eliminate the common energy. -/
theorem pairs_test (hn : 0 < n) (hy : Tuple y) (hx : Tuple x) :
    Test B.C.S (fun i ↦ pairs B (y i) (x i)) := by
  let k := B.C.k.val
  let D := Atlas.ambient B.toCapData
  have hz : Tuple (fun i ↦ (unpack k k (x i)).1) := fun j ↦ hx (j.castAdd k)
  have hw : Tuple (fun i ↦ (unpack k k (x i)).2) := fun j ↦ hx (j.natAdd k)
  have ht : Test B.C.S (fun i ↦ ∃ r : ℝ,
      ((y i,(unpack k k (x i)).1) ∈ D.DK ∧ B.L.f (y i,(unpack k k (x i)).1) = r) ∧
      ((y i,(unpack k k (x i)).2) ∈ D.DK ∧ B.L.f (y i,(unpack k k (x i)).2) = r)) := by
    apply exists_real hn
    exact (level_test D (Nat.succ_pos _) (hy.lift 1) (hz.lift 1) (second _ 1 0)).conj
      (level_test D (Nat.succ_pos _) (hy.lift 1) (hw.lift 1) (second _ 1 0))
  apply iff_test ht
  intro i
  constructor
  · rintro ⟨_,⟨hz,rfl⟩,hw,he⟩
    exact ⟨⟨hz.1,hz.2.2⟩,⟨hw.1,hw.2.2⟩,he.symm⟩
  · rintro ⟨ha,hb,he⟩
    exact ⟨_,⟨⟨ha.1,ha.1.1,ha.2⟩,he⟩,⟨hb.1,hb.1.1,hb.2⟩,rfl⟩

#print axioms pairs
#print axioms mass
#print axioms delta
#print axioms exceptional
#print axioms pairs_test

end DefinableGradient.Bands.Control
