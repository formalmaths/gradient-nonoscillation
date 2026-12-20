module

public import DefinableGradient.OpenTail
public import DefinableGradient.PointReference
public import DefinableGradient.AnnularLimit

/-! # Incidence at a finite endpoint via the point reference -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient
open Blocks Cluster OpenTime

/-- Lemma 7.1 (lem:open-limit), conditional only on Corollary 2.25. -/
theorem open_limit_of_point (hp : PointReferenceStatement) : OpenLimitStatement := by
  intro S n p L ε α hL hε hα U ho hu F hf hF A _ ha V M N hc hd _ hm he hann J ρ θ h hl
  let r := min ε 1
  have hr : 0 < r := lt_min hε one_pos
  have hrε : r ≤ ε := min_le_left _ _
  have hr1 : r ≤ 1 := min_le_right _ _
  obtain ⟨β, hβ, hβα⟩ := exists_rat_btwn hα.1
  have hβ1 : (β : ℝ) ≤ 1 := hβα.le.trans hα.2
  have hβ' : β ∈ Ioc (0 : ℚ) 1 := ⟨by exact_mod_cast hβ, by exact_mod_cast hβ1⟩
  let G := fun z ↦ N (p + z)
  let Ω := {z ∈ Metric.ball (0 : Point n) r | p + z ∈ U}
  let D := {z ∈ Ω | p + z ∈ A}
  let H' := fun z ↦ H F (p + z)
  obtain ⟨hGc, hGd, hGm, hGa⟩ := OpenTime.metric S hrε hr1 hβα.le hc hd hm hann
  obtain ⟨hΩo, hΩ, hreg, hb, hdef⟩ := shift_domain ho hu hf hF p hr
  have hD : S.DefSet D := shift_set hΩ ha p
  obtain ⟨_, hJ, hj, hρ, hpos, hθ, hmap, hde⟩ := h
  obtain ⟨a, haJ, hsmall⟩ := hl r hr
  let I := J ∩ Ioi a
  have ht (t : ℝ) (hti : t ∈ I) : θ t - p ∈ Ω := by
    refine ⟨Metric.mem_ball.mpr ?_, ?_⟩
    · rw [dist_zero_right]
      exact hsmall t hti.1 hti.2
    · rw [add_sub_cancel]
      exact hmap hti.1
  let f := fun t ↦ ρ t * (weight F (θ t))⁻¹
  obtain ⟨hw, hwp⟩ := weight_data hf hθ.continuousOn hmap
  have hfc : ContinuousOn f J := hρ.mul (hw.inv₀ (fun _ ht' ↦ (hwp _ ht').ne'))
  have hfp : ∀ t ∈ J, 0 < f t := fun t ht' ↦ mul_pos (hpos _ ht') (inv_pos.mpr (hwp _ ht'))
  obtain ⟨τ, σ, _, hk, hko, hkc, hτ, _, _, hσ, hi⟩ := clock haJ hJ hj hfc hfp
  let K := τ '' I
  let x := fun u ↦ θ (σ u) - p
  let X := fun z ↦ -metricGradient G H' z
  have his (t : ℝ) (hti : t ∈ I) := (hi t hti).1
  have hσI : MapsTo σ K I := by
    rintro _ ⟨t, ht', rfl⟩
    rwa [his _ ht']
  have hlocal : LocalFlow S n L r β G Ω H' X K x := by
    refine ⟨hL, ⟨hr, hr1⟩, hβ', hGc, hGd, hGm, hGa, fun _ hz ↦ hz.1, hΩo, hΩ,
      hreg, hb, hdef, fun _ _ ↦ rfl, ⟨hk, hko, hkc.ordConnected⟩, ?_, ?_, ?_,
      shifted_limit haJ hJ hτ his hl⟩
    · exact (hθ.comp hσ (fun _ hu' ↦ (hσI hu').1)).sub contDiffOn_const
    · exact fun u hu' ↦ ht _ (hσI hu')
    · rintro _ ⟨t, ht', rfl⟩
      have hv : θ t ∈ Metric.ball p ε :=
        Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact (hsmall t ht'.1 ht'.2).trans_le hrε)
      have hinv := (hi t ht').2
      have heq : (f t)⁻¹ = (ρ t)⁻¹ * weight F (θ t) := by
        simp [f, mul_comm]
      rw [heq] at hinv
      exact shift_flow ho hf he ⟨hmap ht'.1, hv⟩ (hpos _ ht'.1) (hde _ ht'.1)
        (his t ht') hinv
  have htail := hp S n K x Ω ⟨L, r, β, G, H', X, hlocal⟩ D hD
  refine transfer hko hτ ?_ htail
  intro t ht'
  have hx : x (τ t) = θ t - p := by simp only [x, his t ht']
  have hiff : x (τ t) ∈ D ↔ θ t ∈ A := by
    rw [hx]
    change θ t - p ∈ Ω ∧ p + (θ t - p) ∈ A ↔ _
    rw [add_sub_cancel, and_iff_right (ht t ht')]
  by_cases hm' : θ t ∈ A
  · rw [hit, hit, Set.indicator_of_mem hm', Set.indicator_of_mem (hiff.mpr hm')]
  · rw [hit, hit, Set.indicator_of_notMem hm', Set.indicator_of_notMem (mt hiff.mp hm')]

/-- Lemma 7.1 (lem:open-limit), remaining input Theorem 2.22. -/
theorem open_limit_of_block (hb : BlockAssertionStatement) : OpenLimitStatement :=
  open_limit_of_point (block_implies_point hb)

/-- Proposition 7.3 (nri:annular), remaining input Theorem 2.22. -/
theorem annular_of_block (hb : BlockAssertionStatement) : AnnularIncidenceStatement :=
  annular_of_limit (open_limit_of_block hb)

/-- Theorem 1.3 (nri:unified), remaining input Theorem 2.22. -/
theorem ambient_of_block (hb : BlockAssertionStatement) : AmbientIncidenceStatement :=
  ambient_of_annular (annular_of_block hb)

/-- Theorem 1.1 (thm:finite-union), remaining input Theorem 2.22. -/
theorem euclidean_of_block (hb : BlockAssertionStatement) : EuclideanIncidenceStatement :=
  euclidean_of_ambient (ambient_of_block hb)

/-- Corollary 1.2 (cor:locally-definable), remaining input Theorem 2.22. -/
theorem local_of_block (hb : BlockAssertionStatement) : LocalIncidenceStatement :=
  local_of_cluster_euclidean open_cluster (euclidean_of_block hb)

#print axioms open_limit_of_point
#print axioms open_limit_of_block
#print axioms annular_of_block
#print axioms ambient_of_block
#print axioms euclidean_of_block
#print axioms local_of_block
end DefinableGradient
