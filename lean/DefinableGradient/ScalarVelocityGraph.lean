module
public import DefinableGradient.ScalarVelocity

/-! # Cylindrical decomposition for alternation over a scalar fiber -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.ScalarCounts
open OMinimal Formula Minimum

open scoped RealInnerProductSpace
open WithLp
variable {S : OMinimal} {m k : ℕ} {U : Set (Point m)} {h : Point m → ℝ}
  {Y : Point (m + 1) → Point (m + 1)} {u : Point k → Point m} {r : Point k → ℝ}

/-- Lemma 2.39 (lem:scalar-crossing), evaluating the scalar expression
after specifying the vector field and the gradient. -/
theorem difference_value_test (S : OMinimal) {w g : Point k → Point (m + 1)}
    (hw : Tuple w) (hg : Tuple g) {v : Point k → ℝ} (hv : Term v) :
    Test S (fun t ↦ v t = height m (w t) - ⟪base m (g t), base m (w t)⟫) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  exact hv.eq ((hw _).sub (Term.sum
    (p := fun i : Fin m ↦ fun t ↦ w t (i.castAdd 1) * g t (i.castAdd 1))
    (fun i ↦ (hw _).mul (hg _)))) S

/-- Lemma 2.39 (lem:scalar-crossing), definability of the velocity value
in eq:scalar-velocity under arbitrary polynomial substitutions. -/
theorem velocity_value_test (hk : 0 < k) (hY : S.DefMap univ Y) (ho : IsOpen U)
    (hc : ContDiffOn ℝ 1 h U) (hf : S.DefScalar U h) (hu : Tuple u) (hr : Term r)
    {v : Point k → ℝ} (hv' : Term v) :
    Test S (fun t ↦ u t ∈ U ∧ v t = velocity Y h (u t) (r t)) := by
  have ht : Test S (fun t ↦ ∃ a : ℝ, (u t ∈ U ∧ a = h (u t)) ∧
      ∃ w : Point (m + 1), (concatenate (u t) (singletonCoord (a + r t)) ∈ univ ∧
        w = Y (concatenate (u t) (singletonCoord (a + r t)))) ∧
      ∃ g : Point (m + 1), (u t ∈ U ∧ base m g = gradient h (u t)) ∧
        v t = height m w - ⟪base m g, base m w⟫) := by
    apply exists_real hk
    have ha := second k 1 0
    apply (value_test (Nat.succ_pos _) hf (hu.lift 1) ha).conj
    apply exists_point (Nat.succ_pos _) (Nat.succ_pos _)
    have hw := second (k + 1) (m + 1)
    have hv := (hu.lift 1).cat (ha.add (hr.lift 1)).single
    apply (graph hY (Nat.succ_pos _) (Nat.succ_pos _) (hv.lift (m + 1)) hw).conj
    apply exists_point (Nat.succ_pos _) (Nat.succ_pos _)
    have hg := second (k + 1 + (m + 1)) (m + 1)
    have hbase : Tuple (fun t ↦ base m (last (k + 1 + (m + 1)) (m + 1) t)) :=
      fun i ↦ hg (i.castAdd 1)
    exact (gradient_test (Nat.succ_pos _) ho hc hf
      (((hu.lift 1).lift (m + 1)).lift (m + 1)) hbase).conj
      (difference_value_test S (hw.lift (m + 1)) hg (((hv'.lift 1).lift (m + 1)).lift (m + 1)))
  apply iff_test ht
  intro t
  constructor
  · rintro ⟨_, ⟨hU, rfl⟩, _, ⟨_, rfl⟩, g, ⟨_, hg⟩, hs⟩
    rw [hg, inner_gradient_left] at hs
    exact ⟨hU, hs⟩
  · rintro ⟨hU, hsign⟩
    have hg : base m (concatenate (gradient h (u t)) (0 : Point 1)) = gradient h (u t) :=
      fstCoord_concat _ _
    refine ⟨_, ⟨hU, rfl⟩, _, ⟨mem_univ _, rfl⟩, _, ⟨hU, hg⟩, ?_⟩
    rw [hg, inner_gradient_left]
    exact hsign


/-- Lemma 2.39 (lem:scalar-crossing), the definable map Φ on U × ℝ,
using the first m coordinates and the final height coordinate. -/
theorem velocity_def (hY : S.DefMap univ Y) (ho : IsOpen U)
    (hc : ContDiffOn ℝ 1 h U) (hf : S.DefScalar U h) :
    S.DefScalar (fstCoord m 1 ⁻¹' U)
      (fun w ↦ velocity Y h (fstCoord m 1 w) (last m 1 w 0)) := by
  apply scalar_of_test
  exact velocity_value_test (Nat.succ_pos _) hY ho hc hf ((first m 1).lift 1)
    ((second m 1 0).lift 1) (second (m + 1) 1 0)

#print axioms difference_value_test
#print axioms velocity_value_test
#print axioms velocity_def

end DefinableGradient.ScalarCounts
