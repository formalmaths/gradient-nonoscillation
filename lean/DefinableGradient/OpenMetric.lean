module

public import DefinableGradient.AmbientMetric
public import DefinableGradient.Quantifiers

/-!
# The translated metric on a smaller ball

Lemma 7.1 (lem:open-limit). Pull the restricted graph back by translation
and lower the exponent at radii at most one.
-/

@[expose] public section
noncomputable section
open Set
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient.OpenTime
open Formula OMinimal Minimum

/-- Lemma 7.1 (lem:open-limit), translation maps the smaller ball into
the domain of the given metric extension. -/
theorem translate_ball {n : ℕ} (p : Point n) {r ε : ℝ} (hr : r ≤ ε) :
    MapsTo (fun z ↦ p + z) (Metric.ball 0 r) (Metric.ball p ε) := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
  exact hz.trans_le hr

/-- Lemma 7.1 (lem:open-limit), substitution of a translation in a
definable graph, with the input restricted to a definable subset. -/
theorem translate_def (S : OMinimal) {n : ℕ+} {m : ℕ}
    {U D : Set (Point n)} {f : Point n → Point m} (hf : S.DefMap U f)
    (hd : S.DefSet D) (p : Point n) (hm : MapsTo (fun z ↦ p + z) D U) :
    S.DefMap D (fun z ↦ f (p + z)) := by
  have hk := Nat.add_pos_left n.pos m
  have hx := first n.val m
  have hp : Tuple (fun z ↦ p + fstCoord n.val m z) :=
    fun i ↦ (Formula.const (p i)).add (hx i)
  apply map_of_test
  apply iff_test ((hx.mem hk n.pos hd).conj (graph hf hk n.pos hp (second n.val m)))
  exact fun _ ↦ ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hm h.1, h.2⟩⟩

/-- Lemma 7.1 (lem:open-limit), the metric data on B. The annular
inequality itself implies nonnegativity of the factor L times the
pairwise distance whenever the first radius is positive. -/
theorem metric (S : OMinimal) {n : ℕ+} {p : Point n} {L ε α r : ℝ} {β : ℚ}
    (hr : r ≤ ε) (hr1 : r ≤ 1) (hβ : (β : ℝ) ≤ α) {N : Point n → Mat n}
    (hc : ContinuousOn N (Metric.ball p ε)) (hd : S.DefMatrix (Metric.ball p ε) N)
    (hm : MetricValues (Metric.ball p ε) N)
    (ha : AnnularBound (d := n) (U := Metric.ball p ε) (fun z ↦ N z.val) p L ε α) :
    let G := fun z ↦ N (p + z)
    let B := Metric.ball (0 : Point n) r
    ContinuousOn G B ∧ S.DefMatrix B G ∧ MetricValues B G ∧
      AnnularBound (d := n) (U := B) (fun z ↦ G z.val) 0 L r (β : ℝ) := by
  have ht := translate_ball p hr
  refine ⟨hc.comp (continuous_const.add continuous_id).continuousOn ht, ?_,
    fun _ hz ↦ hm _ (ht hz), ?_⟩
  · have hb : S.DefSet (Metric.ball (0 : Point n) r) := by
      by_cases hp : 0 < r
      · exact S.defBall (n := n) 0 hp
      · rw [Metric.ball_eq_empty.mpr (le_of_not_gt hp)]
        simpa [Test] using (Test.true_test S n.val).neg
    exact translate_def S (n := n) hd hb p ht
  · intro z w hz hzr hzw
    rw [sub_zero] at hz hzr hzw
    have hh := ha ⟨p + z.val, ht z.property⟩ ⟨p + w.val, ht w.property⟩
    simp only [add_sub_cancel_left, add_sub_add_left_eq_sub] at hh
    have h := hh hz (hzr.trans_le hr) hzw
    rw [mul_right_comm] at h
    have hp : 0 ≤ L * ‖z.val - w.val‖ :=
      nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) (Real.rpow_pos_of_pos hz _)
    rw [sub_zero, mul_right_comm]
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hz (hzr.le.trans hr1) (sub_le_sub_right hβ 1)) hp)

#print axioms translate_ball
#print axioms translate_def
#print axioms metric

end DefinableGradient.OpenTime

