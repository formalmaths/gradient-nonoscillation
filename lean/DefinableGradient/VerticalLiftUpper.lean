module

public import DefinableGradient.VerticalLiftSelection

/-! # The graph of the supremum in the cut envelope -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits.Vertical
open Matrix OMinimal Formula Minimum NormalChart Time ScalarCounts

variable {S : OMinimal} {m n : ℕ} {O : Set (Point m)} {α : Point m → ℝ}
  {x : Point n → Point m} {r u : Point n → ℝ}

/-- Lemma 3.33 (lem:s3-lift, eq:s3-cut-envelope), the precise set
over which the supremum is taken. -/
def values (O : Set (Point m)) (α : Point m → ℝ) (x : Point m) (r : ℝ) : Set ℝ :=
  insert 0 (α '' (Metric.closedBall x r ∩ O))

/-- Lemma 3.33 (lem:s3-lift, eq:s3-cut-envelope), testing upper
bounds in the original o-minimal structure. -/
theorem upper (hm : 0 < m) (hd : S.DefScalar O α) (hn : 0 < n)
    (hx : Tuple x) (hr : Term r) (hu : Term u) :
    Test S (fun z ↦ u z ∈ upperBounds (values O α (x z) (r z))) := by
  have h : Test S (fun z ↦ 0 ≤ u z ∧ ∀ b : Point m, ∀ a : ℝ, (b ∈ O ∧ a = α b) →
      (0 ≤ r z ∧ ‖b - x z‖ ^ 2 ≤ (r z)^2) → a ≤ u z) := by
    refine ((Formula.const 0).le hu S).conj ?_
    apply all_points hn hm
    apply all_reals (Nat.add_pos_right _ hm)
    have hb := (second n m).lift 1
    have ha := second (n + m) 1 0
    have hR := (hr.lift m).lift 1
    exact both (scalar hd (Nat.succ_pos _) hm hb ha)
      (both (((Formula.const 0).le hR S).conj
        ((hb.sub ((hx.lift m).lift 1)).sq.le hR.sq S)) (ha.le ((hu.lift m).lift 1) S))
  apply iff_test h
  intro z
  constructor
  · rintro ⟨h0,hb⟩ t ht
    rcases ht with rfl | ⟨b,⟨hv,ho⟩,rfl⟩
    · exact h0
    rw [Metric.mem_closedBall,dist_eq_norm] at hv
    exact hb b _ ⟨ho,rfl⟩ ⟨(norm_nonneg _).trans hv,pow_le_pow_left₀ (norm_nonneg _) hv _⟩
  · intro h
    refine ⟨h (mem_insert _ _),?_⟩
    rintro b _ ⟨ho,rfl⟩ ⟨hr',hb⟩
    exact h (mem_insert_of_mem _ (mem_image_of_mem α
      ⟨Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact
        (sq_le_sq₀ (norm_nonneg _) hr').mp hb),ho⟩))

/-- Lemma 3.33 (lem:s3-lift, eq:s3-cut-envelope), the graph of the
least upper bound before clipping. -/
theorem lub (hm : 0 < m) (hd : S.DefScalar O α) (hn : 0 < n)
    (hx : Tuple x) (hr : Term r) (hu : Term u) :
    Test S (fun z ↦ IsLUB (values O α (x z) (r z)) (u z)) := by
  change Test S (fun z ↦ u z ∈ upperBounds (values O α (x z) (r z)) ∧
    ∀ a : ℝ, a ∈ upperBounds (values O α (x z) (r z)) → u z ≤ a)
  apply (upper hm hd hn hx hr hu).conj
  apply all_reals hn
  exact both (upper hm hd (Nat.succ_pos _) (hx.lift 1) (hr.lift 1) (second n 1 0))
    ((hu.lift 1).le (second n 1 0) S)

#print axioms values
#print axioms upper
#print axioms lub

end DefinableGradient.Visits.Vertical
