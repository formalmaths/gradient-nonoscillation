module

public import DefinableGradient.ObservationOriginalExtension
public import DefinableGradient.WorkOrderPolynomial
import Mathlib.Tactic.Linarith

/-! # Splitting each observation chart by derivative signs -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Observations.Pieces
open Matrix OMinimal Formula Minimum NormalChart Blocks

variable {n q : ℕ} {S : OMinimal} {D U V : Set (Point n)}
    {k f : Point n → Point q} {Y : Point n → Point n}

/-- Lemma 8.4 (lem:obs-pieces, eq:obs-split), with true representing
the sign +1 and false the sign −1. Zero belongs to the positive side. -/
def split (U : Set (Point n)) (k : Point n → Point q) (Y : Point n → Point n)
    (η : Fin q → Bool) :=
  {w ∈ U | ∀ i, η i = true ↔ 0 ≤ fderiv ℝ k w (Y w) i}

/-- Lemma 8.4 (lem:obs-pieces, eq:obs-split).
Multiply the definable Jacobian of the extension by the definable
field only on the original cell, and test all the signs there. -/
theorem split_def (hn : 0 < n) (hq : 0 < q) (hU : S.DefSet U)
    (hY : S.DefMap U Y) (ho : IsOpen V) (hu : U ⊆ V)
    (hd : S.DefMap V k) (hc : ContDiffOn ℝ 1 k V) (η : Fin q → Bool) :
    S.DefSet (split U k Y η) := by
  have hJ : FrameCalc.MDef S U (jacobian k) :=
    S.defMap_subset hn (Nat.mul_pos hq hn) (RankAux.jacobian_def hq ho hd hc) hU hu
  have hf : S.DefMap U (fun x ↦ fderiv ℝ k x (Y x)) := by
    simpa only [jacobian, LinearEquiv.apply_symm_apply] using!
      Levels.WorkOrder.action_def hn hq hn hJ hY
  have ht : Test S (fun x : Point n ↦ ∃ w : Point q,
      (x ∈ U ∧ w = fderiv ℝ k x (Y x)) ∧ ∀ i, η i = true ↔ 0 ≤ w i) := by
    apply exists_point hn hq
    apply (graph hf (Nat.add_pos_left hn _) hn (first _ _) (second _ _)).conj
    apply Test.all
    intro i
    have h := (Formula.const 0).le (second n q i) S
    cases e : η i
    · simpa only [e, Bool.false_eq_true, false_iff] using! h.neg
    · simpa only [e, true_iff] using! h
  apply iff_test ht
  intro x
  constructor
  · rintro ⟨_, ⟨hx, rfl⟩, hs⟩
    exact ⟨hx, hs⟩
  · exact fun h ↦ ⟨_, ⟨h.1, rfl⟩, h.2⟩

/-- Lemma 8.4 (lem:obs-pieces, eq:obs-split).
Every point of the cell belongs to exactly one sign vector. -/
theorem split_unique {x : Point n} (hx : x ∈ U) (k : Point n → Point q)
    (Y : Point n → Point n) : ∃! η, x ∈ split U k Y η := by
  classical
  let η := fun i ↦ decide (0 ≤ fderiv ℝ k x (Y x) i)
  refine ⟨η, ⟨hx, fun i ↦ decide_eq_true_iff⟩, ?_⟩
  intro σ hσ
  funext i
  exact Bool.eq_iff_iff.mpr ((hσ.2 i).trans decide_eq_true_iff.symm)

/-- Lemma 8.4 (lem:obs-pieces, eq:obs-split).
Convert the sign bits into the signed inequality for every coordinate. -/
theorem split_sign (U : Set (Point n)) (k : Point n → Point q) (Y : Point n → Point n)
    (η : Fin q → Bool) :
    ∃ σ : Fin q → ℝ, (∀ i, σ i = -1 ∨ σ i = 1) ∧ ∀ w ∈ split U k Y η,
      ∀ i, 0 ≤ σ i * fderiv ℝ k w (Y w) i := by
  let σ := fun i ↦ if η i then (1 : ℝ) else -1
  refine ⟨σ, fun i ↦ ?_, ?_⟩
  · cases e : η i <;> simp [σ, e]
  intro w hw i
  have h := hw.2 i
  by_cases hi : η i = true
  · simpa [σ, hi] using (h.mp hi)
  · have hneg := lt_of_not_ge (mt h.mpr hi)
    simp [σ, hi, hneg.le]

#print axioms split
#print axioms split_def
#print axioms split_unique
#print axioms split_sign

end DefinableGradient.Observations.Pieces
