module

public import DefinableGradient.CapPairBound
public import DefinableGradient.RowsChoice

/-! # The definable family of normalized rows -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Control
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Levels.Choice WithLp
variable (B : Sections)
local notation "μ" => B.C.m + 1
local notation "κ" => B.C.k.val
local notation "ℓ" => (Subtype.mk μ (Nat.succ_pos _) : ℕ+)
local notation "κ₂" => (Subtype.mk (κ + κ) (Nat.add_pos_left B.C.k.pos _) : ℕ+)

open FrameCalc
variable {r n : ℕ}

/-- Lemma 5.8 (lem:cap-controls, eq:cap-pair-rows). Incidence of a row and its realizing pair. -/
def realizes (y : Point μ) (x : Point (κ + κ)) (v : Point μ) :=
  pairs B y x ∧ 0 < mass B y x ∧ mass B y x • v = delta B y x

/-- Lemma 5.8 (lem:cap-controls, eq:cap-pair-rows). Only positive masses are inverted. -/
def rows (y : Point μ) := {v | ∃ x, realizes B y x v}

/-- Lemma 5.8 (lem:cap-controls, eq:cap-realizing-pairs). Definability of the realizing relation. -/
theorem realizes_test {y v : Point n → Point μ} {x : Point n → Point (κ + κ)}
    (hn : 0 < n) (hy : Tuple y) (hx : Tuple x) (hv : Tuple v) :
    Test B.C.S (fun i ↦ realizes B (y i) (x i) (v i)) := by
  have ht : Test B.C.S (fun i ↦ ∃ s : ℝ,
      (pairs B (y i) (x i) ∧ delta B (y i) (x i) = s • v i ∧ mass B (y i) (x i) = s) ∧
      0 < s) := by
    apply exists_real hn
    exact (difference_test B (Nat.succ_pos _) (hy.lift _) (hx.lift _)
      (fun j ↦ (second n 1 0).mul ((hv.lift 1) j)) (second _ 1 0)).conj
        ((Formula.const 0).lt (second _ 1 0) B.C.S)
  apply iff_test ht
  intro i
  constructor
  · rintro ⟨_,⟨hp,he,rfl⟩,hs⟩
    exact ⟨hp,hs,he.symm⟩
  · exact fun h ↦ ⟨_,⟨h.1,h.2.2.symm,rfl⟩,h.2.1⟩

/-- Lemma 5.8 (lem:cap-controls, eq:cap-pair-volume). Definable tuples of rows. -/
theorem tuple_test {y : Point n → Point μ} {A : Point n → Matrix (Fin r) (Fin μ) ℝ}
    (hn : 0 < n) (hy : Tuple y) (ha : Terms A) :
    Test B.C.S (fun i ↦ A i ∈ Rows.tuples (rows B (y i)) r) := by
  refine Test.all _ (fun l ↦ ?_)
  apply exists_point hn (Nat.add_pos_left B.C.k.pos _)
  have hv : Tuple (fun i ↦ (toLp 2 (A i l) : Point μ)) := ha l
  exact realizes_test B (Nat.add_pos_left hn _) (hy.lift _) (second _ _) (hv.lift _)

/-- Lemma 5.8 (lem:cap-controls). Rank thresholds by positive Gram volume. -/
theorem rank_test (r : ℕ) :
    Test B.C.S (fun y ↦ r ≤ Module.finrank ℝ (Submodule.span ℝ (rows B y))) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact iff_test (Test.true_test B.C.S μ) (fun _ ↦ iff_of_true trivial (Nat.zero_le _))
  let d := r * (μ)
  have ha : Terms (fun i ↦ unflat r μ (last μ d i)) := Terms.unpack (second _ _)
  have h := exists_point (Nat.succ_pos _) (Nat.mul_pos hr (Nat.succ_pos _))
    (P := fun y p ↦ unflat r μ p ∈ Rows.tuples (rows B y) r ∧ 0 < Rows.volume (unflat r μ p))
    ((tuple_test B (Nat.add_pos_left (Nat.succ_pos _) d) (first μ d) ha).conj
      (Rows.positive_test ha B.C.S))
  apply iff_test h
  intro y
  rw [Rows.rank_iff]
  exact ⟨fun ⟨_,ha,hp⟩ ↦ ⟨_,ha,hp⟩,fun ⟨A,hA,hp⟩ ↦
    ⟨flatten A,by rw [unflat_flatten]; exact ⟨hA,hp⟩⟩⟩

#print axioms realizes
#print axioms rows
#print axioms realizes_test
#print axioms tuple_test
#print axioms rank_test

end DefinableGradient.Bands.Control
