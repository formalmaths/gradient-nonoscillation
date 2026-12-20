module

public import DefinableGradient.LocalEnd

/-!
# The metric and the sign of the potential in the ambient reduction

Theorem 1.3 (nri:unified). A locally Lipschitz extension on a ball has an
annular estimate with exponent one on a smaller concentric ball.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient

/-- Theorem 1.3 (nri:unified). Restrict a definable graph to a definable
subset of its domain by intersection with a cylinder. -/
theorem OMinimal.defMap_subset (S : OMinimal) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {U V : Set (Point n)} {f : Point n → Point m} (hf : S.DefMap U f)
    (hv : S.DefSet V) (hsub : V ⊆ U) : S.DefMap V f := by
  let G := fun x ↦ concatenate x (f x)
  let B := Set.image2 concatenate V (univ : Set (Point m))
  have hu : S.DefSet (univ : Set (Point m)) := Minimum.Test.true_test S m
  have hnm := Nat.add_pos_left hn m
  have hb : B ∈ S.sets _ hnm := S.product hn hm ((S.defSet_pos hn _).mp hv)
    ((S.defSet_pos hm _).mp hu)
  have he : G '' V = G '' U ∩ B := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hsub hx, rfl⟩, mem_image2.mpr ⟨x, hx, f x, trivial, rfl⟩⟩
    · rintro ⟨⟨x, _, rfl⟩, hw⟩
      obtain ⟨y, hy, v, _, he⟩ := mem_image2.mp hw
      have hxy := congrArg (fstCoord n m) he
      simp only [G, fstCoord_concat] at hxy
      exact ⟨x, hxy ▸ hy, rfl⟩
  change S.DefSet (G '' V)
  rw [he, S.defSet_pos hnm]
  exact (S.boolean hnm ((S.defSet_pos hnm _).mp hf) hb).1

/-- Theorem 1.3 (nri:unified). Changing from the positive gradient convention
to the negative one preserves definability of the potential. -/
theorem ambient_neg (S : OMinimal) {n : ℕ+} {U : Set (Point n)} {F : Point n → ℝ}
    (hd : S.DefScalar U F) : S.DefScalar U (-F) := by
  simpa only [neg_one_mul, Pi.neg_def] using S.defScaled (n := n) hd (-1)

/-- Theorem 1.3 (nri:unified). Shrink the ball inside a Lipschitz neighborhood
of zero. The resulting metric is continuous, definable and satisfies the
annular estimate of Definition 2.4 with exponent one. -/
theorem ambient_metric (S : OMinimal) {n : ℕ+} {ε : ℝ} (he : 0 < ε)
    (N : Point n → Mat n) (hd : S.DefMatrix (Metric.ball 0 ε) N)
    (hl : LocallyLipschitzOn (Metric.ball 0 ε) N) :
    ∃ δ ∈ Ioo 0 ε, ∃ L : ℝ, 0 < L ∧ ContinuousOn N (Metric.ball 0 δ) ∧
      S.DefMatrix (Metric.ball 0 δ) N ∧
      AnnularBound (d := n) (U := Metric.ball 0 δ) (fun y ↦ N y.val) 0 L δ 1 := by
  obtain ⟨K, W, hw, hK⟩ := hl (Metric.mem_ball_self he)
  have h0 : (0 : Point n) ∈ Metric.ball 0 ε := Metric.mem_ball_self he
  rw [nhdsWithin_eq_nhds.mpr (Metric.isOpen_ball.mem_nhds h0)] at hw
  obtain ⟨r, hr, hrw⟩ := Metric.mem_nhds_iff.mp hw
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min he hr)
  obtain ⟨hδε, hδr⟩ := lt_min_iff.mp hδ'
  have hlip := hK.mono ((Metric.ball_subset_ball hδr.le).trans hrw)
  refine ⟨δ, ⟨hδ, hδε⟩, (K : ℝ) + 1, by positivity, hlip.continuousOn, ?_, ?_⟩
  · exact S.defMap_subset n.pos (Nat.mul_pos n.pos n.pos) hd (S.defBall (n := n) 0 hδ)
      (Metric.ball_subset_ball hδε.le)
  · intro y w _ _ _
    have h := hlip.dist_le_mul y.val y.property w.val w.property
    rw [dist_eq_norm, dist_eq_norm] at h
    rw [sub_self, Real.rpow_zero, mul_one]
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

#print axioms OMinimal.defMap_subset
#print axioms ambient_neg
#print axioms ambient_metric

end DefinableGradient
