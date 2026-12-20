module

public import DefinableGradient.AnnularDifferential
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The reoriented trajectory in Proposition 7.3

The chart preserves incidence and carries the lower-limit hypothesis
to the origin. The scalar clock is continuous and positive on the tail.
-/

@[expose] public section
noncomputable section
open Set Filter Topology InnerProductSpace
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.AnnularEnd
variable {S : OMinimal} {n : ℕ+} {U : Set (Point n)} {M : Point n → Mat n}
  {J : Set ℝ} {θ : ℝ → Point n} {z : ℝ} (d : AnnularEnd S (n := n) U M J θ z)

/-- Proposition 7.3 (nri:annular), return from the oriented time to J. -/
theorem time_mem (hz : IsSign z) {r : ℝ} (hr : r ∈ d.O) : z * r ∈ J := by
  obtain ⟨t, ht, rfl⟩ := hr.1
  rwa [sign_twice hz]

/-- Proposition 7.3 (nri:annular), eq:end-incidence, the inverse chart
and the norm of the transformed trajectory. -/
theorem incidence (_hz : IsSign z) (r : ℝ) (hr : r ∈ d.O) :
    d.j (d.Y r) = θ (z * r) ∧ ‖d.Y r‖ = ‖θ (z * r) - d.p‖ ^ d.v := by
  refine ⟨?_, d.φ_norm (d.inChart r hr)⟩
  rw [j, Y, d.φ_invol (d.inChart r hr), add_sub_cancel]

/-- Proposition 7.3 (nri:annular), the whole transformed trajectory lies in V. -/
theorem Y_maps (hz : IsSign z) (hmap : MapsTo θ J U) : MapsTo d.Y d.O d.V := by
  intro r hr
  refine ⟨d.chartRange (d.inChart r hr), ?_⟩
  rw [(d.incidence hz r hr).1]
  exact hmap (d.time_mem hz hr)

/-- Proposition 7.3 (nri:annular), eq:end-incidence for the indicator. -/
theorem hit_eq (hz : IsSign z) (hmap : MapsTo θ J U) (A : Set (Point n))
    (r : ℝ) (hr : r ∈ d.O) :
    Blocks.hit d.Y (d.E A) r = Blocks.hit θ A (z * r) := by
  classical
  simp only [Blocks.hit, Set.indicator, E, mem_inter_iff, d.Y_maps hz hmap hr,
    true_and, mem_preimage, (d.incidence hz r hr).1]

/-- Proposition 7.3 (nri:annular), the lower limit in the chart is zero. -/
theorem Y_cluster (hz : IsSign z) :
    LowerLimitZero d.O 1 (fun r ↦ ‖d.Y r - 0‖) := by
  intro ε hε s hs
  obtain ⟨r, hr, hrs, h⟩ := d.cluster ε hε s hs
  refine ⟨r, hr, hrs, ?_⟩
  simpa only [sub_zero, (d.incidence hz r (interior_subset hr)).2] using h

/-- Proposition 7.3 (nri:annular), smoothness of the trajectory in V. -/
theorem Y_regular (hz : IsSign z) (hθ : ContDiffOn ℝ 1 θ J) :
    ContDiffOn ℝ 1 d.Y d.O := by
  have ht : MapsTo (fun r ↦ z * r) d.O J := fun _ hr ↦ d.time_mem hz hr
  have hc := hθ.comp (contDiffOn_id.const_smul z) ht
  exact d.chart_regular.1.comp (hc.sub (contDiffOn_const (c := d.p)))
    (fun r hr ↦ d.inChart r hr)

/-- Proposition 7.3 (nri:annular), continuity of the positive time factor in
eq:end-speed. At the origin in the translation chart the exponent is zero. -/
theorem clock_cont (hz : IsSign z) (hθ : ContDiffOn ℝ 1 θ J) (hmap : MapsTo θ J U)
    (hsc : ContinuousOn d.scale d.V) : ContinuousOn d.clock d.O := by
  have hc := (d.Y_regular hz hθ).continuousOn
  have he : 0 ≤ 2 * (1 - d.v) := by
    rcases d.hv with hv | hv <;> rw [hv] <;> norm_num
  exact (hc.norm.rpow_const (fun _ _ ↦ Or.inr he)).mul (hsc.comp hc (d.Y_maps hz hmap))

/-- Proposition 7.3 (nri:annular), positivity of the clock. -/
theorem clock_pos (hz : IsSign z) (hmap : MapsTo θ J U)
    (hsp : ∀ y ∈ d.V, 0 < d.scale y) (r : ℝ) (hr : r ∈ d.O) : 0 < d.clock r := by
  have hy := d.Y_maps hz hmap hr
  refine mul_pos ?_ (hsp _ hy)
  rcases hy.1 with hv | hne
  · simp [hv]
  · exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) _

/-- Proposition 7.3 (nri:annular), the factor in the derivative expressed
using the radius of the image. -/
theorem radial_swap {x : Point n} (hx : x ∈ d.W) :
    ‖x‖ ^ (d.v - 1) = ‖d.φ x‖ ^ (1 - d.v) := by
  rw [d.φ_norm hx, ← Real.rpow_mul (norm_nonneg _)]
  rcases d.hv with hv | hv <;> rw [hv] <;> norm_num

/-- Proposition 7.3 (nri:annular), first equality of eq:end-speed. -/
theorem Y_deriv {r : ℝ} (hr : r ∈ d.O)
    {w : Point n} (hd : HasDerivAt θ w (z * r)) :
    HasDerivAt d.Y ((z * ‖d.Y r‖ ^ (1 - d.v)) •
      Matrix.toEuclideanLin (d.Q (d.Y r)) w) r := by
  have hlin : HasDerivAt (fun t : ℝ ↦ z * t) z r := by
    simpa only [mul_one] using (hasDerivAt_id' r).const_mul z
  have hx : θ (z * r) - d.p ∈ d.W := d.inChart r hr
  have h := (d.φ_deriv hx).comp_hasDerivAt r ((hd.scomp r hlin).sub_const d.p)
  change HasDerivAt d.Y (‖θ (z * r) - d.p‖ ^ (d.v - 1) •
    Matrix.toEuclideanLin (d.Q (θ (z * r) - d.p)) (z • w)) r at h
  rw [d.radial_swap hx, map_smul, smul_smul, mul_comm] at h
  unfold Y
  rw [d.Q_φ hx]
  exact h

#print axioms time_mem
#print axioms incidence
#print axioms Y_maps
#print axioms hit_eq
#print axioms Y_cluster
#print axioms Y_regular
#print axioms clock_cont
#print axioms clock_pos
#print axioms radial_swap
#print axioms Y_deriv

end DefinableGradient.AnnularEnd
