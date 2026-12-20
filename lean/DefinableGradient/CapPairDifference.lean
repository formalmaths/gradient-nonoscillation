module

public import DefinableGradient.CapPairGradient

/-! # Definability of the mass and difference on pairs -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Control
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Levels.Choice WithLp
variable (B : Sections) {n : ℕ}
  {y : Point n → Point (B.C.m + 1)} {x : Point n → Point (B.C.k.val + B.C.k.val)}

/-- Lemma 5.8 (lem:cap-controls, eq:cap-difference). Test both data on the incidence set Q. -/
theorem difference_test {v : Point n → Point (B.C.m + 1)} {s : Point n → ℝ}
    (hn : 0 < n) (hy : Tuple y) (hx : Tuple x) (hv : Tuple v) (hs : Term s) :
    Test B.C.S (fun i ↦ pairs B (y i) (x i) ∧ delta B (y i) (x i) = v i ∧
      mass B (y i) (x i) = s i) := by
  let k := B.C.k.val
  let z := fun i ↦ (unpack k k (x i)).1
  let w := fun i ↦ (unpack k k (x i)).2
  have hz : Tuple z := fun j ↦ hx (j.castAdd k)
  have hw : Tuple w := fun j ↦ hx (j.natAdd k)
  have ht : Test B.C.S (fun i ↦ z i ∈ B.dirs (y i) ∧ w i ∈ B.dirs (y i) ∧
      B.L.q (y i,z i) - B.L.q (y i,w i) = v i ∧
      ‖B.L.p (y i,z i)‖ + ‖B.L.p (y i,w i)‖ = s i) := by
    apply with_blocks B (P := fun i q p ↦ w i ∈ B.dirs (y i) ∧
      q - B.L.q (y i,w i) = v i ∧ ‖p‖ + ‖B.L.p (y i,w i)‖ = s i) hn hy hz
    intro d q p hq hp
    apply with_blocks B (P := fun i a b ↦
      q i - a = v (fstCoord n d i) ∧ ‖p i‖ + ‖b‖ = s (fstCoord n d i))
      (Nat.add_pos_left hn _) (hy.lift d) (hw.lift d)
    intro e a b ha hb
    apply Test.conj (((hq.lift e).sub ha).eq ((hv.lift d).lift e) B.C.S)
    apply with_norm B (P := fun i r ↦ r + ‖b i‖ = s (fstCoord n d (fstCoord (n+d) e i)))
      (Nat.add_pos_left (Nat.add_pos_left hn _) _) (hp.lift e)
    apply with_norm B (P := fun i r ↦ last _ 1 i 0 + r =
      s (fstCoord n d (fstCoord (n+d) e (fstCoord _ 1 i)))) (Nat.succ_pos _) (hb.lift 1)
    exact (((second _ 1 0).lift 1).add (second _ 1 0)).eq
      ((((hs.lift d).lift e).lift 1).lift 1) B.C.S
  apply iff_test ((pairs_test B hn hy hx).conj ht)
  intro i
  exact and_congr_right fun h ↦ ⟨fun he ↦ he.2.2,fun he ↦ ⟨h.1,h.2.1,he⟩⟩

/-- Lemma 5.8 (lem:cap-controls, eq:cap-pair-choice). Strict-inequality fibers before selection. -/
theorem strict_test {t : Point n → ℝ} (hn : 0 < n) (hy : Tuple y) (hx : Tuple x) (ht : Term t) :
    Test B.C.S (fun i ↦ pairs B (y i) (x i) ∧
      mass B (y i) (x i) < t i * ‖delta B (y i) (x i)‖) := by
  let m := B.C.m+1
  have h : Test B.C.S (fun i ↦ ∃ v : Point m, ∃ s : ℝ,
      (pairs B (y i) (x i) ∧ delta B (y i) (x i) = v ∧ mass B (y i) (x i) = s) ∧
      s < t i * ‖v‖) := by
    apply exists_point hn (Nat.succ_pos _)
    apply exists_real (Nat.add_pos_left hn _)
    apply Test.conj (difference_test B (Nat.succ_pos _) ((hy.lift m).lift 1)
      ((hx.lift m).lift 1) ((second _ _).lift 1) (second _ 1 0))
    apply with_norm B (P := fun i r ↦ last _ 1 i 0 < t (fstCoord n m (fstCoord _ 1 i)) * r)
      (Nat.succ_pos _) ((second n m).lift 1)
    exact ((second _ 1 0).lift 1).lt ((((ht.lift m).lift 1).lift 1).mul (second _ 1 0)) B.C.S
  apply iff_test h
  intro i
  constructor
  · rintro ⟨_,_,⟨hp,rfl,rfl⟩,hh⟩
    exact ⟨hp,hh⟩
  · exact fun hp ↦ ⟨_,_,⟨hp.1,rfl,rfl⟩,hp.2⟩

#print axioms difference_test
#print axioms strict_test

end DefinableGradient.Bands.Control
