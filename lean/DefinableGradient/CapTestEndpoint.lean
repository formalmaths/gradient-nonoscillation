module

public import DefinableGradient.CapTestDecode

/-! # Finite endpoint masses and their comparisons -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Decision
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Levels.Choice WithLp
variable (B : Sections)
local notation "μ" => B.C.m + 1
local notation "κ" => B.C.k.val
local notation "ℓ" => (Subtype.mk μ (Nat.succ_pos _) : ℕ+)

open Polar

variable {n : ℕ} {y : Point n → Point (B.C.m + 1)} {z : Point n → Point B.C.k}
    {t : Point n → ℝ}

variable {r : ℝ}

/-- Lemma 5.10(i) (lem:cap-tests, eq:cap-trace). Evaluate the
finite endpoint cost on the recovered vector and angular derivative. -/
theorem end_cost (hr : r ∈ ({0,B.radius} : Set ℝ)) :
    B.C.S.DefScalar (B.O \ B.infEnd r) (B.mEnd r) := by
  let d := (μ) + κ
  let y := fstCoord μ 1
  have hm := Nat.succ_pos B.C.m
  have hd : 0 < d := Nat.add_pos_left hm _
  have ht : Test B.C.S (fun i ↦ ∃ x : Point d,
      (y i ∈ B.O \ B.infEnd r ∧ x = concatenate (B.vEnd r (y i)) (B.pEnd r (y i))) ∧
      y i ∈ B.C.polarDomain ∧
      last μ 1 i 0 = B.cost (y i) (fstCoord μ κ x) (last μ κ x)) := by
    apply exists_point (Nat.succ_pos _) hd
    have hn := Nat.add_pos_left (Nat.succ_pos (μ)) d
    have hy := (first μ 1).lift d
    exact (graph (trace_def B hr) hn hm hy (second _ _)).conj
      (cost_test B hn hy (fun j ↦ second _ d (j.castAdd κ))
        (fun j ↦ second _ d (j.natAdd (μ))) ((second μ 1 0).lift d))
  apply scalar_of_test
  apply iff_test ht
  intro i
  constructor
  · rintro ⟨_,⟨hi,rfl⟩,_,he⟩
    rw [fstCoord_concat,last_concat] at he
    exact ⟨hi,he.trans (B.trace _ hr _ hi.1).2.2.symm⟩
  · rintro ⟨hi,he⟩
    refine ⟨_,⟨hi,rfl⟩,(B.base.2.2 hi.1).1,?_⟩
    rw [fstCoord_concat,last_concat]
    exact he.trans (B.trace _ hr _ hi.1).2.2

/-- Lemma 5.10(i) (lem:cap-tests). Zero finite endpoint cost. -/
theorem zero_def (hr : r ∈ ({0,B.radius} : Set ℝ)) : B.C.S.DefSet (B.zeroEnd r) := by
  have hm := Nat.succ_pos B.C.m
  apply iff_test (scalar (end_cost B hr) hm hm (identity _) (Formula.const 0))
  exact fun _ ↦ and_congr Iff.rfl eq_comm

/-- Lemma 5.10(i) (lem:cap-tests, eq:cap-end-test). Compare the
finite endpoint cost with the actual cost at any admissible direction. -/
theorem threshold_test (hr : r ∈ ({0,B.radius} : Set ℝ)) (hn : 0 < n)
    (hy : Tuple y) (hz : Tuple z) :
    Test B.C.S (fun i ↦ (y i ∈ B.O \ B.infEnd r ∧ z i ∈ B.dirs (y i)) ∧
      B.mEnd r (y i) ≤ B.mass (y i) (z i)) := by
  have ht : Test B.C.S (fun i ↦ ∃ a b : ℝ,
      (y i ∈ B.O \ B.infEnd r ∧ a = B.mEnd r (y i)) ∧
      (z i ∈ B.dirs (y i) ∧ b = B.mass (y i) (z i)) ∧ a ≤ b) := by
    apply exists_real hn
    apply exists_real (Nat.succ_pos _)
    have h := (hy.lift 1).lift 1
    have ha := (second n 1 0).lift 1
    have hb := second (n+1) 1 0
    exact (scalar (end_cost B hr) (Nat.succ_pos _) (Nat.succ_pos _) h ha).conj
      ((mass_test B (Nat.succ_pos _) h ((hz.lift 1).lift 1) hb).conj (ha.le hb B.C.S))
  apply iff_test ht
  intro i
  constructor
  · rintro ⟨_,_,⟨ha,rfl⟩,⟨hb,rfl⟩,hh⟩
    exact ⟨⟨ha,hb⟩,hh⟩
  · exact fun h ↦ ⟨_,_,⟨h.1.1,rfl⟩,⟨h.1.2,rfl⟩,h.2⟩

#print axioms end_cost
#print axioms zero_def
#print axioms threshold_test

end DefinableGradient.Bands.Decision
