module

public import DefinableGradient.BlockOrigin
public import DefinableGradient.ClusterLength
public import DefinableGradient.Frontier
public import DefinableGradient.FrameMax
import DefinableGradient.DimensionOriginal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The normal correction vanishes

Lemma 3.6(i) (lem:width-restriction), eq:width-frame.
The increasing inner regions are sampled along a definable maximizing curve.
Its length controls the growth of the frame near the boundary.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory intervalIntegral
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient.NormalChart
open Time

/-- Lemma 3.6 (lem:width-restriction), the base is in the open unit ball. -/
theorem Normal.base_unit (C : Normal) : C.U ⊆ Metric.ball 0 1 := by
  intro y hy
  have hp := C.position.1 hy
  rw [Metric.mem_ball, dist_zero_right, C.position.2 _ hy] at hp
  rw [Metric.mem_ball, dist_zero_right]
  exact (Fourth.norm_first _ _).trans_lt (hp.trans_le C.flow.hε.2)

/-- Lemma 3.6 (eq:width-frame), integrate the chain rule along the
maximizing curve on a compact subinterval away from zero. -/
theorem Normal.integrate_frame (C : Normal) {δ : Point C.m → ℝ} {H : ℝ}
    (hH : 1 ≤ H) (hN : ∀ y ∈ C.U, δ y * ‖fderiv ℝ C.N y‖ ≤ H)
    {z : ℝ → Point C.m} {s t d : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t < d)
    (hmap : MapsTo z (Ioo 0 d) C.U) (hδ : ∀ u ∈ Icc s t, u ≤ δ (z u))
    (hcont : ContinuousOn δ C.U) (hc : ContDiffOn ℝ 1 z (Ioo 0 d))
    (hi : IntervalIntegrable (fun u ↦ ‖deriv z u‖) volume 0 d)
    (hl : (∫ u in (0 : ℝ)..d, ‖deriv z u‖) ≤ 2 * (C.m : ℝ)) :
    let A := s * ‖C.N (z t)‖ +
      ∫ u in s..t, s * H * (δ (z u))⁻¹ * ‖deriv z u‖
    s * ‖C.N (z s)‖ ≤ A ∧ A ≤ t * ‖C.N (z t)‖ + H * (2 * (C.m : ℝ)) := by
  intro A
  let f := s • (C.N ∘ z)
  have hsub : Icc s t ⊆ Ioo 0 d := fun u hu ↦ ⟨hs.trans_le hu.1, hu.2.trans_lt ht⟩
  have hd (u : ℝ) (hu : u ∈ Icc s t) :
      HasDerivAt f (s • fderiv ℝ C.N (z u) (deriv z u)) u := by
    have hz := ((hc.differentiableOn one_ne_zero) u (hsub hu)).differentiableAt
      (isOpen_Ioo.mem_nhds (hsub hu))
    have hn := ((C.frame.1.differentiableOn one_ne_zero) (z u) (hmap (hsub hu))).differentiableAt
      (C.base.1.mem_nhds (hmap (hsub hu)))
    exact (hn.hasFDerivAt.comp_hasDerivAt u hz.hasDerivAt).const_smul s
  have hfi : IntervalIntegrable (fun u ↦ H * ‖deriv z u‖) volume s t := by
    apply (hi.const_mul H).mono_set
    rw [uIcc_of_le hst, uIcc_of_le ((hs.le.trans hst).trans ht.le)]
    exact Icc_subset_Icc hs.le ht.le
  let G := fun u ↦ s * H * (δ (z u))⁻¹ * ‖deriv z u‖
  have hpos (u : ℝ) (hu : u ∈ Icc s t) : 0 < δ (z u) :=
    hs.trans_le (hu.1.trans (hδ u hu))
  have hG : IntervalIntegrable G volume s t := by
    have hδc : ContinuousOn (fun u ↦ δ (z u)) (Icc s t) :=
      (hcont.comp hc.continuousOn hmap).mono hsub
    have hg : ContinuousOn G (Icc s t) :=
      (continuousOn_const.mul (hδc.inv₀ fun u hu ↦ (hpos u hu).ne')).mul
        ((hc.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).norm.mono hsub)
    exact hg.intervalIntegrable_of_Icc hst
  have hder (u : ℝ) (hu : u ∈ Ioo s t) : ‖deriv f u‖ ≤ G u := by
    have hu' := Ioo_subset_Icc_self hu
    rw [(hd u hu').deriv, norm_smul, Real.norm_of_nonneg hs.le]
    refine le_trans (mul_le_mul_of_nonneg_left
      ((fderiv ℝ C.N (z u)).le_opNorm (deriv z u)) hs.le) ?_
    have hle : ‖fderiv ℝ C.N (z u)‖ ≤ H / δ (z u) := by
      rw [le_div_iff₀ (hpos u hu'), mul_comm]
      exact hN _ (hmap (hsub hu'))
    unfold G
    rw [← mul_assoc, mul_assoc s H, ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hs.le) (norm_nonneg _)
  have hlen := norm_sub_le_integral_of_norm_deriv_le_of_le (f := f) hst
    (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hd u (Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt)
    (ae_of_all _ hder) hG
  constructor
  · have he := norm_sub_norm_le (f s) (f t)
    rw [norm_sub_rev] at he
    have he' := he.trans hlen
    simp only [f, Pi.smul_apply, Function.comp_apply, norm_smul, Real.norm_of_nonneg hs.le] at he'
    exact sub_le_iff_le_add'.mp he'
  · have hle := intervalIntegral.integral_mono_on hst hG hfi (by
      intro u hu
      unfold G
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [← div_eq_mul_inv, div_le_iff₀ (hpos u hu), mul_comm H]
      exact mul_le_mul_of_nonneg_right (hu.1.trans (hδ u hu)) (zero_le_one.trans hH))
    rw [intervalIntegral.integral_const_mul] at hle
    have hi' := integral_mono_interval hs.le hst ht.le (ae_of_all _ fun u ↦ norm_nonneg _) hi
    exact add_le_add (mul_le_mul_of_nonneg_right hst (norm_nonneg _))
      (hle.trans (mul_le_mul_of_nonneg_left (hi'.trans hl) (zero_le_one.trans hH)))

#print axioms Normal.base_unit
#print axioms Normal.integrate_frame

/-- Lemma 3.6 (eq:width-max and eq:width-frame), the definable selection
has length at most twice the base dimension on a sufficiently short interval.
Its derivative estimate gives the uniform distance-weighted frame bound. -/
theorem Normal.weighted_frame (C : Normal) (hm : 1 ≤ C.m) (h0 : 0 ∉ C.U)
    {δ : Point C.m → ℝ} {η H : ℝ} (hH : 1 ≤ H) (hc : Collar C δ η)
    (hN : ∀ y ∈ C.U, δ y * ‖fderiv ℝ C.N y‖ ≤ H) :
    ∃ t > (0 : ℝ), ∃ K > (0 : ℝ), ∀ y ∈ C.U, δ y ≤ t → δ y * ‖C.N y‖ ≤ K := by
  obtain ⟨z, hz, hzdef, b, hb, hmax⟩ := C.frame_max hm h0 hc
  have hbd : Bornology.IsBounded (z '' Ioo 0 1) := C.base_bounded.subset hz.image_subset
  have hempty : FiniteConvexUnion ∅ := ⟨∅, finite_empty, by simp, by simp⟩
  obtain ⟨d, hd, _, c, _, _, hsmooth, _, hsign⟩ :=
    Cluster.unary_control C.S (n := ⟨C.m, hm⟩) hempty z hbd hzdef
  have hmap : MapsTo z (Ioo 0 d) C.U :=
    fun _ hu ↦ hz ⟨hu.1, hu.2.trans hd.2⟩
  have hball : MapsTo z (Ioo 0 d) (Metric.ball 0 1) := fun _ hu ↦ C.base_unit (hmap hu)
  obtain ⟨hi, hl, hlen⟩ := Cluster.cluster_length (n := ⟨C.m, hm⟩) hd.1 zero_lt_one
    hsmooth hball hsign (w := fun u ↦ ‖deriv z u‖) (fun _ _ ↦ rfl)
  rw [mul_one] at hlen
  obtain ⟨t, ht, htb⟩ := exists_between (lt_min hd.1 hb.1)
  obtain ⟨htd, htb⟩ := lt_min_iff.mp htb
  refine ⟨t, ht, t * ‖C.N (z t)‖ + H * (2 * (C.m : ℝ)), ?_, ?_⟩
  · have hpos : 0 < C.m := hm
    have hHp : 0 < H := zero_lt_one.trans_le hH
    positivity
  · intro y hy hyt
    have hp := (hc.1 y hy).1
    have hdom := (hmax (δ y) ⟨hp, hyt.trans_lt htb⟩).2 y hy le_rfl
    refine (mul_le_mul_of_nonneg_left hdom hp.le).trans ?_
    have hcont : ContinuousOn δ C.U :=
      (Metric.continuous_infDist_pt C.Uᶜ).continuousOn.congr (fun x hx ↦ (hc.1 x hx).2)
    have hsteps := C.integrate_frame hH hN hp hyt htd hmap
      (fun u hu ↦ (hmax u ⟨hp.trans_le hu.1, hu.2.trans_lt htb⟩).1)
      hcont hsmooth hi (hl.trans hlen)
    exact hsteps.1.trans hsteps.2

#print axioms Normal.weighted_frame

/-- Lemma 3.6 (lem:width-restriction), the frontier of the nonempty
proper open base is a wall. -/
theorem Normal.frontier_wall (C : Normal) (h0 : 0 ∉ C.U) :
    IsWall C.S (frontier C.U) := by
  have hne : C.𝓙.Nonempty := ne_empty_iff_nonempty.mp fun he ↦ C.time.proper (he ▸ C.visits.1)
  obtain ⟨t, ht⟩ := hne
  have hBt : C.B t ∈ C.U := (C.tube.1 (C.coords t ht).1).1
  have hnu : C.U ≠ univ := fun he ↦ h0 (he.symm ▸ mem_univ _)
  obtain ⟨y, hy, _⟩ := exists_mem_frontier_infDist_compl_eq_dist hBt hnu
  exact ⟨⟨y, hy⟩, isClosed_frontier, OMinimal.frontier_def C.base.2,
    (Boundary.dimension_original C.S C.m C.U C.base.2).1⟩

/-- Lemma 3.6 (lem:width-restriction), the distance to the complement
agrees with the distance to the frontier, and is bounded by the norm. -/
theorem Normal.distance_frontier (C : Normal) (h0 : 0 ∉ C.U)
    {δ : Point C.m → ℝ} {η : ℝ} (hc : Collar C δ η) {y : Point C.m} (hy : y ∈ C.U) :
    δ y = Metric.infDist y (frontier C.U) ∧ δ y ≤ ‖y‖ := by
  rw [(hc.1 y hy).2]
  have hnu : C.U ≠ univ := fun he ↦ h0 (he.symm ▸ mem_univ _)
  obtain ⟨v, hv, he⟩ := exists_mem_frontier_infDist_compl_eq_dist hy hnu
  have hsub : frontier C.U ⊆ C.Uᶜ := by
    intro x hx
    exact fun h ↦ hx.2 (C.base.1.interior_eq.symm ▸ h)
  refine ⟨le_antisymm (Metric.infDist_le_infDist_of_subset hsub ⟨v, hv⟩)
    ((Metric.infDist_le_dist_of_mem hv).trans_eq he.symm), ?_⟩
  exact (Metric.infDist_le_dist_of_mem (show (0 : Point C.m) ∈ C.Uᶜ from h0)).trans_eq
    (dist_zero_right y)

/-- Lemma 3.6 (lem:width-restriction), clearance at the frontier and
eq:width-frame imply that the normal correction tends to zero. -/
theorem Normal.frame_vanish (C : Normal) (hm : 1 ≤ C.m) (h0 : 0 ∉ C.U)
    {δ : Point C.m → ℝ} {η H : ℝ} (hH : 1 ≤ H) (hc : Collar C δ η)
    (hN : ∀ y ∈ C.U, δ y * ‖fderiv ℝ C.N y‖ ≤ H) :
    HasLimit C.𝓓 C.𝓙 (fun t ↦ Matrix.toEuclideanLin (C.N (C.B t)) (C.n t)) 0 := by
  obtain ⟨s, hs, K, hK, hbound⟩ := C.weighted_frame hm h0 hH hc hN
  intro ε hε
  have hsmall := C.clearance _ (C.frontier_wall h0) (ε / K) (div_pos hε hK)
  refine C.time.upward (C.time.inter (C.vanishing s hs) hsmall) ?_
    (fun _ ht ↦ C.time.domain C.visits.1 ht.1)
  rintro t ⟨⟨ht, hvan⟩, _, hlt⟩
  have hBt : C.B t ∈ C.U := (C.tube.1 (C.coords t ht).1).1
  obtain ⟨he, hle⟩ := C.distance_frontier h0 hc hBt
  rw [← he] at hlt
  rw [sub_zero] at hvan
  have hd := (hc.1 _ hBt).1
  have hn := hbound _ hBt (hle.trans ((Fourth.norm_first _ _).trans hvan.le))
  have hNle : ‖C.N (C.B t)‖ ≤ K / δ (C.B t) := (le_div_iff₀ hd).mpr (by rwa [mul_comm])
  refine ⟨ht, ?_⟩
  rw [sub_zero]
  calc
    _ ≤ ‖C.N (C.B t)‖ * ‖C.n t‖ := by
      rw [Matrix.l2_opNorm_def]
      exact (Matrix.toEuclideanLin (C.N (C.B t))).toContinuousLinearMap.le_opNorm (C.n t)
    _ ≤ K / δ (C.B t) * ‖C.n t‖ := mul_le_mul_of_nonneg_right hNle (norm_nonneg _)
    _ < K / δ (C.B t) * (ε / K * δ (C.B t)) := mul_lt_mul_of_pos_left hlt (div_pos hK hd)
    _ = ε := by field_simp

#print axioms Normal.frontier_wall
#print axioms Normal.distance_frontier
#print axioms Normal.frame_vanish

end DefinableGradient.NormalChart
