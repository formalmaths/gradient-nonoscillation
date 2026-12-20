module

public import DefinableGradient.Unary
public import DefinableGradient.ArcDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-!
# The scaled derivative at a finite right limit

Lemma 2.54 (nri:s2:unary). The scalar estimate follows from the mean value
theorem and one-dimensional definability. This argument avoids assuming the
general parameterized conclusion of Lemma 2.53.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient
namespace Unary
open Minimum OMinimal

/-- Lemma 2.54 (nri:s2:unary). Intersect the graph of the derivative with
the polynomial constraint on its product with time, then project. -/
theorem scale_sublevel (S : OMinimal) (f : ℝ → ℝ)
    (hf : S.DefScalar (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ f (x 0))) (ε : ℝ) :
    FiniteConvexUnion {t ∈ Icc (0 : ℝ) 1 | |t * deriv f t| < ε} := by
  have hg : Test S (fun z : Point 2 ↦ z ∈ Arc.tag (deriv f) '' Icc (0 : ℝ) 1) :=
    Arc.tag_def S _ (Arc.deriv_def S f hf)
  have hi : Test S (fun z : Point 2 ↦ |z 0 * z 1| < ε) := by
    apply (S.defSet_pos (by decide : 0 < 2) _).mpr
    let p : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 * MvPolynomial.X 1
    have he (x : Point 2) : MvPolynomial.eval x.ofLp p = x 0 * x 1 := by
      unfold p
      rw [map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X]
    simpa only [he, abs_lt, mem_Ioo] using
      S.polynomial (by decide : 0 < 2) p _ (convex_Ioo (-ε) ε)
  have hp := S.project (n := 1) (m := 1) (hg.conj hi)
  convert S.line ((S.defSet_pos one_pos _).mp hp) using 1
  ext t
  constructor
  · rintro ⟨ht, hn⟩
    exact ⟨Arc.tag (deriv f) t, ⟨mem_image_of_mem _ ht, hn⟩, fstCoord_concat _ _⟩
  · rintro ⟨_, ⟨⟨s, hs, rfl⟩, hn⟩, he⟩
    have hst : s = t := congrArg (fun z : Point 1 ↦ z 0) he
    subst s
    exact ⟨hs, hn⟩

/-- Lemma 2.54 (nri:s2:unary). The mean value theorem on the interval from
half the time to the whole time gives the desired estimate at an interior point. -/
theorem scale_mean_value {f : ℝ → ℝ} {b s : ℝ} (hc : ContDiffOn ℝ 1 f (Ioo 0 b))
    (hs : s ∈ Ioo 0 b) :
    ∃ y ∈ Ioo (s / 2) s, |y * deriv f y| ≤ 2 * |f s - f (s / 2)| := by
  have hi := Icc_subset_Ioo (half_pos hs.1) hs.2
  obtain ⟨y, hy, hd⟩ := exists_deriv_eq_slope f (half_lt_self hs.1)
    (hc.continuousOn.mono hi)
    ((hc.differentiableOn one_ne_zero).mono (Ioo_subset_Icc_self.trans hi))
  have hpos := sub_pos.mpr (half_lt_self hs.1)
  have he : |f s - f (s / 2)| = |deriv f y| * (s - s / 2) := by
    rw [← (eq_div_iff hpos.ne').mp hd, abs_mul, abs_of_pos hpos]
  refine ⟨y, hy, ?_⟩
  rw [abs_mul, abs_of_pos ((half_pos hs.1).trans hy.1), he]
  calc
    _ ≤ s * |deriv f y| := mul_le_mul_of_nonneg_right hy.2.le (abs_nonneg _)
    _ = _ := by ring

#print axioms scale_sublevel
#print axioms scale_mean_value


/-- Lemma 2.54 (nri:s2:unary). Convergence makes the oscillation between
s and s / 2 small, so each strict sublevel meets every right neighborhood. -/
theorem scale_frequent {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hc : ContDiffOn ℝ 1 f (Ioo 0 b)) {z : ℝ} (hz : Tendsto f (𝓝[>] 0) (𝓝 z))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Icc (0 : ℝ) 1 ∧ |t * deriv f t| < ε := by
  apply frequently_iff.mpr
  intro U hU
  obtain ⟨u, hu, hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  obtain ⟨δ, hδ, hclose⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hz (Metric.ball_mem_nhds z (show 0 < ε / 4 by positivity)))
  obtain ⟨s, hs, hs'⟩ := exists_between (lt_min hb (lt_min (show 0 < u from hu)
    (lt_min zero_lt_one (show 0 < δ from hδ))))
  simp only [lt_min_iff] at hs'
  obtain ⟨hsb, hsu, hs1, hsδ⟩ := hs'
  obtain ⟨y, hy, he⟩ := scale_mean_value hc ⟨hs, hsb⟩
  have hypos := (half_pos hs).trans hy.1
  refine ⟨y, hu' ⟨hypos, hy.2.trans hsu⟩, ⟨hypos.le, (hy.2.trans hs1).le⟩, he.trans_lt ?_⟩
  have hnear (x : ℝ) (hx : x ∈ Ioo 0 δ) : |f x - z| < ε / 4 := by
    rw [← Real.dist_eq]
    exact Metric.mem_ball.mp (hclose hx)
  have ha := hnear s ⟨hs, hsδ⟩
  have hd := hnear (s / 2) ⟨half_pos hs, (half_lt_self hs).trans hsδ⟩
  rw [abs_sub_comm] at hd
  linarith [abs_sub_le (f s) z (f (s / 2))]

/-- Lemma 2.54 (nri:s2:unary), scalar scaled derivative. A finite union of
convex sets frequent to the right of zero contains a right interval. -/
theorem scale_limit (S : OMinimal) (f : ℝ → ℝ)
    (hf : S.DefScalar (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ f (x 0)))
    {b : ℝ} (hb : 0 < b) (hc : ContDiffOn ℝ 1 f (Ioo 0 b))
    {z : ℝ} (hz : Tendsto f (𝓝[>] 0) (𝓝 z)) :
    Tendsto (fun s : ℝ ↦ s * deriv f s) (𝓝[>] 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h := right_interval (scale_sublevel S f hf ε) (scale_frequent hb hc hz hε)
  filter_upwards [h] with t ht
  rw [Real.dist_eq, sub_zero]
  exact ht.2

#print axioms scale_frequent
#print axioms scale_limit

end Unary
end DefinableGradient
