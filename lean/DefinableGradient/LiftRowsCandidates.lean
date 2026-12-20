module

public import DefinableGradient.LiftRowsTest

/-! # Definable joint selection at half the supremum -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Sample
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace
variable (C : DataLift) {b c : Point C.m} {y z v : Point (C.m + 1)}
    {Y : Mat (C.m + 1)} {i : Fin C.q}
open FrameCalc Rows
variable {k : ℕ} {x : Point k → Point C.m} {w r : Point k → Point (C.m + 1)}
    {M N : Point k → Mat (C.m + 1)}

/-- Lemma 4.11 (nri:pk:lift, eq:lift-select). Test the inequality
against every matrix, equivalently against the supremum. -/
theorem half_test (hk : 0 < k) (hx : Tuple x) (hm : Terms M) :
    Test C.S (fun y ↦ x y ∈ C.U ∧ maximumDet C (x y) ≤ 2 * |(M y).det|) := by
  let p := C.m + 1
  let d := p*p
  have hd : 0 < d := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have h : Test C.S (fun y ↦ ∀ w : Point d,
      (x y ∈ C.U ∧ unflat p p w ∈ matrices C (x y)) →
      |(unflat p p w).det| ≤ 2 * |(M y).det|) := by
    apply all_points hk hd
    have hN : Terms (fun z ↦ unflat p p (Formula.last k d z)) := Terms.unpack (second _ _)
    apply both (matrices_test C (Nat.add_pos_left hk _) (hx.lift _) hN)
    apply iff_test ((ProfileJet.det_term hN).sq.le
      ((Formula.const 2).sq.mul ((ProfileJet.det_term hm).lift d).sq) C.S)
    intro z
    conv_rhs => rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),mul_pow,sq_abs,sq_abs]
  apply iff_test ((hx.mem hk C.positiveDim C.base.2).conj h)
  intro y
  apply and_congr_right
  intro hu
  constructor
  · intro h'
    apply csSup_le ((positive C hu).1.image _)
    rintro _ ⟨Y,hY,rfl⟩
    have hh := h' (flatten Y)
    rw [unflat_flatten] at hh
    exact hh ⟨hu,hY⟩
  exact fun h' _ hh ↦ (le_csSup (det_bdd C hu)
    (mem_image_of_mem (fun Y ↦ |Y.det|) hh.2)).trans h'

/-- Lemma 4.11 (nri:pk:lift, eq:lift-select). For fixed indices,
quantify simultaneously over Y and the p sample points. The first
square block stores Y and the second stores the sample rows. -/
def choices (π : Fin (C.m + 1) → Fin C.q) (b : Point C.m) :=
  let p := C.m + 1
  let d := p * p
  {u : Point (d + d) |
    let Y := unflat p p (fstCoord d d u)
    let υ := block (n := p) (r := p) (Formula.last d d u)
    (b ∈ C.U ∧ maximumDet C b ≤ 2 * |Y.det|) ∧
    ∀ j, b ∈ C.U ∧ υ j ∈ C.O ∧ toLp 2 (Y j) = weighted C b (π j) (υ j)}

/-- Lemma 4.11 (nri:pk:lift, eq:lift-select). Definability of the
incidence set needed for the application of choice. -/
theorem choices_def (π : Fin (C.m + 1) → Fin C.q) :
    DefinableGradient.Cover.Fibers C.S (choices C π) := by
  let p := C.m + 1
  let d := p * p
  have hk := Nat.add_pos_left C.positiveDim (d+d)
  have h₁ : Tuple (fun y ↦ fstCoord d d (Formula.last C.m (d+d) y)) :=
    fun j ↦ second C.m (d+d) (j.castAdd d)
  have h₂ : Tuple (fun y ↦ Formula.last d d (Formula.last C.m (d+d) y)) :=
    fun j ↦ second C.m (d+d) (j.natAdd d)
  have hY := Terms.unpack (a := p) (b := p) h₁
  refine Test.conj (half_test C hk (first _ _) hY) (Test.all _ fun j ↦ ?_)
  have hr : Tuple (fun y ↦ (toLp 2 (unflat p p (fstCoord d d
      (Formula.last C.m (d+d) y)) j) : Point p)) := hY j
  exact weighted_test C hk (first _ _) (block_terms h₂ j) hr (π j)

#print axioms half_test
#print axioms choices
#print axioms choices_def

end DefinableGradient.Lift.Sample
