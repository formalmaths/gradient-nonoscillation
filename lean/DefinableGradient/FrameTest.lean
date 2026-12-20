module

public import DefinableGradient.NormalChart
public import DefinableGradient.BoundedChoice

/-! # Comparing operator norms of rectangular definable frames -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart
open Formula Minimum OMinimal
variable {S : OMinimal} {a b m k : ℕ}

/-- Lemma 3.6 (lem:width-restriction), inverse to flattening a rectangular matrix. -/
def unflat (a b : ℕ) (v : Point (a * b)) : Matrix (Fin a) (Fin b) ℝ :=
  Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))

theorem unflat_flatten (M : Matrix (Fin a) (Fin b) ℝ) : unflat a b (flatten M) = M := by
  ext i j
  exact congrArg (fun v : Fin a × Fin b ↦ M v.1 v.2) (finProdFinEquiv.symm_apply_apply (i, j))

/-- Lemma 3.6 (lem:width-restriction). Coordinates of the matrix action are polynomial. -/
theorem action_terms {v : Point k → Point (a * b)} {w : Point k → Point b}
    (hv : Tuple v) (hw : Tuple w) :
    Tuple (fun t ↦ Matrix.toEuclideanLin (unflat a b (v t)) (w t)) := by
  intro i
  exact Term.sum (p := fun j t ↦ v t (finProdFinEquiv (i, j)) * w t j)
    (fun j ↦ (hv _).mul (hw j))

/-- Lemma 3.6 (lem:width-restriction), testing an operator norm by squared lengths. -/
theorem op_bound_test (hk : 0 < k) (hb : 0 < b)
    {v : Point k → Point (a * b)} {r : Point k → ℝ} (hv : Tuple v) (hr : Term r) (S : OMinimal) :
    Test S (fun t ↦ ‖unflat a b (v t)‖ ≤ r t) := by
  have h : Test S (fun t ↦ ∀ w : Point b,
      ‖Matrix.toEuclideanLin (unflat a b (v t)) w‖ ^ 2 ≤ r t ^ 2 * ‖w‖ ^ 2) := by
    apply all_points hk hb
    exact (action_terms (a := a) (b := b) (hv.lift b) (second _ _)).sq.le
      ((hr.lift b).sq.mul (second _ _).sq) S
  apply iff_test (((Formula.const 0).le hr S).conj h)
  intro t
  rw [Matrix.l2_opNorm_def]
  constructor
  · rintro ⟨hr', h'⟩
    apply ContinuousLinearMap.opNorm_le_bound _ hr'
    intro x
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr' (norm_nonneg _))).mp
      (by rw [mul_pow]; exact h' x)
  · intro h'
    have h0 := (norm_nonneg _).trans h'
    refine ⟨h0, fun x ↦ ?_⟩
    rw [← mul_pow, sq_le_sq₀ (norm_nonneg _) (mul_nonneg h0 (norm_nonneg _))]
    exact ((Matrix.toEuclideanLin (unflat a b (v t))).toContinuousLinearMap.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right h' (norm_nonneg x))

variable {U : Set (Point m)} {N : Point m → Matrix (Fin a) (Fin b) ℝ}

theorem frame_bound_test (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hd : S.DefMap U (flatten ∘ N)) (hk : 0 < k)
    {u : Point k → Point m} {r : Point k → ℝ} (hu : Tuple u) (hr : Term r) :
    Test S (fun t ↦ u t ∈ U ∧ ‖N (u t)‖ ≤ r t) := by
  let P := fun t (v : Point (a * b)) ↦
    (u t ∈ U ∧ v = (flatten ∘ N) (u t)) ∧ ‖unflat a b v‖ ≤ r t
  have ht := Nat.add_pos_left hk (a * b)
  have h : Test S (fun t ↦ ∃ v, P t v) :=
    exists_point hk (Nat.mul_pos ha hb) (P := P)
      ((graph hd ht hm (hu.lift _) (second _ _)).conj
       (op_bound_test ht hb (a := a) (second _ _) (hr.lift _) S))
  apply iff_test h
  intro t
  constructor
  · rintro ⟨v, ⟨h₁, rfl⟩, h₂⟩
    exact ⟨h₁, by simpa only [Function.comp_apply, unflat_flatten] using h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨_, ⟨h₁, rfl⟩, by simpa only [Function.comp_apply, unflat_flatten] using h₂⟩

/-- Lemma 3.6 (lem:width-restriction), comparison at two points of U. -/
theorem frame_compare (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hu : S.DefSet U) (hd : S.DefMap U (flatten ∘ N)) (hk : 0 < k)
    {x y : Point k → Point m} (hx : Tuple x) (hy : Tuple y) :
    Test S (fun t ↦ x t ∈ U ∧ y t ∈ U ∧ ‖N (x t)‖ ≤ ‖N (y t)‖) := by
  have h : Test S (fun t ↦ ∀ r : ℝ, (y t ∈ U ∧ ‖N (y t)‖ ≤ r) →
      x t ∈ U ∧ ‖N (x t)‖ ≤ r) := by
    apply all_reals hk
    exact both (frame_bound_test hm ha hb hd (Nat.succ_pos _) (hy.lift 1) (second _ 1 0))
      (frame_bound_test hm ha hb hd (Nat.succ_pos _) (hx.lift 1) (second _ 1 0))
  apply iff_test ((hy.mem hk hm hu).conj h)
  intro t
  constructor
  · rintro ⟨hy', h'⟩
    obtain ⟨hx', hxy⟩ := h' _ ⟨hy', le_rfl⟩
    exact ⟨hx', hy', hxy⟩
  · exact fun h' ↦ ⟨h'.2.1, fun _ h'' ↦ ⟨h'.1, h'.2.2.trans h''.2⟩⟩

#print axioms frame_compare
end DefinableGradient.NormalChart
