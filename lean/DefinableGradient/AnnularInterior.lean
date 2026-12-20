module

public import DefinableGradient.AmbientMetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

/-!
# Interior incidence in Proposition 7.3

At an interior time c, approach c from either side by increasing the oriented
time coordinate up to ηc. Lemma 7.1 is the only external proof input.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient
namespace Annular

variable {S : OMinimal} {n : ℕ+} {U A : Set (Point n)} {F : Point n → ℝ}
    {M : Point n → Mat n} {I : Set ℝ} {θ : ℝ → Point n} {η c : ℝ}

/-- Proposition 7.3(iii) (nri:annular). The oriented time interval S of
eq:end-interior, writing ηJ as the preimage by its own inverse. -/
def approach (I : Set ℝ) (c η : ℝ) := orientedInterior I η ∩ Iio (η * c)

/-- Proposition 7.3(iii) (nri:annular). Each neighborhood of ηc contains a
terminal part of S, beginning at a point of S. -/
theorem approach_tail (hc : c ∈ interior I) (hη : IsSign η)
    {V : Set ℝ} (hv : V ∈ 𝓝 (η * c)) :
    ∃ u ∈ approach I c η, ∀ r ∈ approach I c η, u < r → r ∈ V := by
  have hm : η * c ∈ orientedInterior I η := by
    change η * (η * c) ∈ interior I
    rwa [sign_twice hη]
  have hn : orientedInterior I η ∩ V ∈ 𝓝[<] (η * c) :=
    nhdsWithin_le_nhds (inter_mem ((orientedInterior_open _ _).mem_nhds hm) hv)
  obtain ⟨s, hs, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hn
  obtain ⟨u, hu, hu'⟩ := exists_between (show s < η * c from hs)
  exact ⟨u, ⟨(hsub ⟨hu, hu'⟩).1, hu'⟩, fun _ hr h ↦ (hsub ⟨hu.trans h, hr.2⟩).2⟩

/-- Proposition 7.3(iii) (nri:annular). The oriented path converges to θ(c)
at this terminal end. -/
theorem approach_limit (hc : c ∈ interior I) (hη : IsSign η) (hθ : ContinuousOn θ I) :
    RightLimitZero (approach I c η) (fun r ↦ ‖θ (η * r) - θ c‖) := by
  have hcont : ContinuousAt θ (η * (η * c)) := by
    rw [sign_twice hη]
    exact hθ.continuousAt (mem_interior_iff_mem_nhds.mp hc)
  have ht : Tendsto (fun r : ℝ ↦ θ (η * r)) (𝓝 (η * c)) (𝓝 (θ c)) := by
    have h : ContinuousAt (fun r : ℝ ↦ θ (η * r)) (η * c) :=
      hcont.comp (f := fun r : ℝ ↦ η * r) (continuous_const.mul continuous_id).continuousAt
    simpa only [sign_twice hη] using h.tendsto
  intro ε hε
  obtain ⟨u, hu, hr⟩ := approach_tail hc hη (ht (Metric.ball_mem_nhds _ hε))
  refine ⟨u, hu, fun r hrc hlt ↦ ?_⟩
  change ‖θ (η * r) - θ c‖ < ε
  rw [← dist_eq_norm]
  exact Metric.mem_ball.mp (hr r hrc hlt)

/-- Proposition 7.3(iii) (nri:annular), eq:end-interior. The unit clock and
the potential ηF give the required differential equation by the chain rule. -/
theorem approach_flow (hi : Convex ℝ I) (hc : c ∈ interior I) (hη : IsSign η)
    (hθ : ContDiffOn ℝ 1 θ I) (hu : MapsTo θ I U)
    (hd : ∀ t ∈ interior I, HasDerivAt θ (-metricGradient M F (θ t)) t) :
    OpenClockFlow (approach I c η) U (fun x ↦ η * F x) M (fun _ ↦ 1)
      (fun r ↦ θ (η * r)) := by
  obtain ⟨u, hu', _⟩ := approach_tail hc hη (V := univ) univ_mem
  have hi' : Convex ℝ (orientedInterior I η) :=
    hi.interior.linear_preimage (LinearMap.mul ℝ ℝ η)
  have hmap : MapsTo (fun r : ℝ ↦ η * r) (approach I c η) I :=
    fun _ hr ↦ interior_subset (show _ ∈ interior I from hr.1)
  refine ⟨⟨u, hu'⟩, (orientedInterior_open _ _).inter isOpen_Iio,
    (hi'.inter (convex_Iio _)).ordConnected, continuousOn_const, fun _ _ ↦ one_pos,
    hθ.comp (contDiffOn_id.const_smul η) hmap, hu.comp hmap, ?_⟩
  intro r hr
  have hlin : HasDerivAt (fun t : ℝ ↦ η * t) η r := by
    rcases hη with rfl | rfl
    · simpa only [neg_one_mul] using hasDerivAt_neg r
    · simpa only [one_mul] using hasDerivAt_id' r
  have hchain := (hd (η * r) hr.1).scomp r hlin
  have hg (x : Point n) : gradient (fun y ↦ η * F y) x = η • gradient F x := by
    rcases hη with rfl | rfl
    · have hneg : gradient (-F) = -gradient F := by
        funext y
        simp only [gradient, fderiv_neg, map_neg, Pi.neg_apply]
      simp only [neg_one_mul, neg_one_smul]
      exact congrFun hneg _
    · simp
  rw [neg_one_smul, metricGradient, hg, map_smul]
  rw [smul_neg] at hchain
  exact hchain

#print axioms approach
#print axioms approach_tail
#print axioms approach_limit
#print axioms approach_flow


/-- Proposition 7.3(iii) (nri:annular). Restrict the metric to a ball with
center p inside U, using a Lipschitz neighborhood for the exponent-one bound. -/
theorem interior_metric (ho : IsOpen U) (hm : S.DefMatrix U M)
    (hl : LocallyLipschitzOn U M) {p : Point n} (hp : p ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball p δ ⊆ U ∧
      ∃ L : ℝ, 0 < L ∧ ContinuousOn M (Metric.ball p δ) ∧ S.DefMatrix (Metric.ball p δ) M ∧
      AnnularBound (d := n) (U := Metric.ball p δ) (fun y ↦ M y.val) p L δ 1 := by
  obtain ⟨K, W, hw, hK⟩ := hl hp
  rw [nhdsWithin_eq_nhds.mpr (ho.mem_nhds hp)] at hw
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (ho.mem_nhds hp) hw)
  have hU := hsub.trans inter_subset_left
  have hlip := hK.mono (hsub.trans inter_subset_right)
  refine ⟨δ, hδ, hU, (K : ℝ) + 1, by positivity, hlip.continuousOn,
    S.defMap_subset n.pos (Nat.mul_pos n.pos n.pos) hm (S.defBall (n := n) p hδ) hU, ?_⟩
  intro y w _ _ _
  have h := hlip.dist_le_mul y.val y.property w.val w.property
  rw [dist_eq_norm, dist_eq_norm] at h
  rw [sub_self, Real.rpow_zero, mul_one]
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

/-- Proposition 7.3(iii) (nri:annular), eq:end-side. Lemma 7.1 at θ(c)
gives a constant indicator on a punctured side of c inside the interval. -/
theorem interior_side (hlim : OpenLimitStatement) (ho : IsOpen U) (hu : S.DefSet U)
    (hf : ContDiffOn ℝ 1 F U) (hdf : S.DefScalar U F) (hAU : A ⊆ U) (ha : S.DefSet A)
    (hm : MetricValues U M) (hmdef : S.DefMatrix U M) (hl : LocallyLipschitzOn U M)
    (hi : Convex ℝ I) (hθ : ContDiffOn ℝ 1 θ I) (hmap : MapsTo θ I U)
    (hd : ∀ t ∈ interior I, HasDerivAt θ (-metricGradient M F (θ t)) t)
    (hc : c ∈ interior I) (hη : IsSign η) :
    ∃ b : ℝ, 0 < b ∧ ∃ e ∈ ({0, 1} : Set ℕ), ∀ t : ℝ,
      0 < η * (c - t) → η * (c - t) < b → t ∈ interior I ∧ Blocks.hit θ A t = e := by
  obtain ⟨δ, hδ, hδU, L, hL, hcM, hdM, hann⟩ :=
    interior_metric ho hmdef hl (hmap (interior_subset hc))
  have hmetric : MetricValues (Metric.ball (θ c) δ) M := fun p hp ↦ hm p (hδU hp)
  have hflow := approach_flow hi hc hη hθ hmap hd
  have hzero := approach_limit hc hη hθ.continuousOn
  obtain ⟨u, hu', e, he, heq⟩ := hlim S n (θ c) L δ 1 hL hδ ⟨one_pos, le_rfl⟩
    U ho hu (fun x ↦ η * F x) (hf.const_smul η) (S.defScaled (n := n) hdf η) A hAU ha
    M M hcM hdM hm hmetric (fun _ _ ↦ rfl) hann _ _ _ hflow hzero
  have huc : u < η * c := hu'.2
  refine ⟨η * c - u, sub_pos.mpr huc, e, he, ?_⟩
  intro t ht htb
  rw [mul_sub] at ht htb
  have htu : u ≤ η * t := by linarith
  have htc := sub_pos.mp ht
  have hconv : Convex ℝ (orientedInterior I η) :=
    hi.interior.linear_preimage (LinearMap.mul ℝ ℝ η)
  have hmc : η * c ∈ orientedInterior I η := by
    change η * (η * c) ∈ interior I
    rwa [sign_twice hη]
  have hmt := hconv.ordConnected.out hu'.1 hmc (show η * t ∈ Icc u (η * c) from ⟨htu, htc.le⟩)
  have hti : η * (η * t) ∈ interior I := hmt
  have hte : Blocks.hit θ A (η * (η * t)) = e := heq _ ⟨⟨hmt, htc⟩, htu⟩
  rw [sign_twice hη] at hti hte
  exact ⟨hti, hte⟩

#print axioms interior_metric
#print axioms interior_side

end Annular
end DefinableGradient
