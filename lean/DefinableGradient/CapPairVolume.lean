module

public import DefinableGradient.CapPairRank

/-! # Half the supremum Gram volume for pairs -/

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

/-- Lemma 5.8 (lem:cap-controls, eq:cap-pair-volume, eq:cap-realizing-pairs).
Tuples of pairs realizing a matrix of at least half the supremum volume,
expressed by comparison with every competing matrix. -/
def candidates (r : ℕ) (y : Point μ) :=
  {p : Point (r * (κ + κ)) | ∃ A : Matrix (Fin r) (Fin μ) ℝ,
    (∀ i, realizes B y (Rows.block p i) (toLp 2 (A i))) ∧
    0 < Rows.volume A ∧ ∀ R ∈ Rows.tuples (rows B y) r, Rows.volume R ≤ 2 * Rows.volume A}

/-- Lemma 5.8 (lem:cap-controls, eq:cap-pair-volume). The supremum need not be attained. -/
theorem candidates_nonempty {y : Point μ} (hb : Bornology.IsBounded (rows B y))
    (hr : Module.finrank ℝ (Submodule.span ℝ (rows B y)) = r) :
    (candidates B r y).Nonempty := by
  obtain ⟨A,ha,hm⟩ := Rows.half_volume hb hr
  have hx (i) : ∃ x, realizes B y x (toLp 2 (A i)) := ha i
  choose x h using hx
  let p := flatten (Matrix.of fun i j ↦ x i j)
  have he (i) : Rows.block p i = x i := by
    unfold Rows.block p
    rw [unflat_flatten]
    rfl
  exact ⟨p,A,fun i ↦ by rw [he]; exact h i,(Rows.half_iff hb ha).mp hm⟩

/-- Lemma 5.8 (lem:cap-controls, eq:cap-pair-volume). Test the matrix comparisons
in both quantified directions, for positive rank. -/
theorem candidates_def (hr : 0 < r) : Cover.Fibers B.C.S (candidates B r) := by
  let d := r * (μ)
  let k := (μ) + r * (κ + κ)
  let y := fstCoord μ (r * (κ + κ))
  let p := last μ (r * (κ + κ))
  have hk : 0 < k := Nat.add_pos_left (Nat.succ_pos _) _
  have hd : 0 < d := Nat.mul_pos hr (Nat.succ_pos _)
  have ht : Test B.C.S (fun w ↦ ∃ a : Point d,
      (∀ i, realizes B (y w) (Rows.block (p w) i) (toLp 2 (unflat r μ a i))) ∧
      0 < Rows.volume (unflat r μ a) ∧ ∀ b : Point d,
        unflat r μ b ∈ Rows.tuples (rows B (y w)) r →
        Rows.volume (unflat r μ b) ≤ 2 * Rows.volume (unflat r μ a)) := by
    apply exists_point hk hd
    have hk' := Nat.add_pos_left hk d
    have hA : Terms (fun w ↦ unflat r μ (last k d w)) := Terms.unpack (second _ _)
    have hy := (first μ (r * (κ + κ))).lift d
    refine Test.conj (Test.all _ fun i ↦ ?_) ((Rows.positive_test hA B.C.S).conj ?_)
    · exact realizes_test B hk' hy (Rows.block_terms ((second μ (r * (κ + κ))).lift d) i)
        (Rows.block_terms (second k d) i)
    apply all_points hk' hd
    have hR : Terms (fun w ↦ unflat r μ (last (k+d) d w)) := Terms.unpack (second _ _)
    exact both (tuple_test B (Nat.add_pos_right _ hd) (hy.lift d) hR)
      (Rows.comparison_test (Terms.unpack ((second k d).lift d)) hR B.C.S)
  apply iff_test ht
  intro w
  constructor
  · rintro ⟨a,ha,hp,hm⟩
    refine ⟨_,ha,hp,fun R hR ↦ ?_⟩
    simpa only [unflat_flatten] using hm (flatten R) (by rwa [unflat_flatten])
  · rintro ⟨A,ha,hp,hm⟩
    refine ⟨flatten A,?_⟩
    rw [unflat_flatten]
    exact ⟨ha,hp,fun b ↦ hm _⟩

#print axioms candidates
#print axioms candidates_nonempty
#print axioms candidates_def

end DefinableGradient.Bands.Control
