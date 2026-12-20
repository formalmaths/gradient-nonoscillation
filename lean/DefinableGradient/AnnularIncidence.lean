module

public import DefinableGradient.AnnularDef
public import DefinableGradient.AnnularMetric
public import DefinableGradient.AnnularFlow
public import DefinableGradient.AnnularUnion
public import DefinableGradient.MainTheorems

/-! # Proposition 7.3, assembly from the two open-domain lemmas -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient
namespace AnnularEnd
variable {S : OMinimal} {n : ℕ+} {U : Set (Point n)} {M : Point n → Mat n}
  {I : Set ℝ} {θ : ℝ → Point n} {z : ℝ} (d : AnnularEnd S (n := n) U M (interior I) θ z)

/-- Proposition 7.3 (nri:annular), the new time domain is a nonempty open interval. -/
theorem time_domain (hi : Convex ℝ I) (hz : IsSign z) :
    d.O.Nonempty ∧ IsOpen d.O ∧ d.O.OrdConnected := by
  obtain ⟨t, ht, hlt⟩ := oriented_later d.hT hz
  refine ⟨⟨z * t, ⟨t, ht, rfl⟩, hlt⟩, ?_⟩
  have he : d.O = orientedInterior I z ∩ Ioi (z * d.T) := by
    ext r
    apply and_congr_left
    intro _
    constructor
    · rintro ⟨s, hs, rfl⟩
      change z * (z * s) ∈ interior I
      rwa [sign_twice hz]
    · intro hr
      exact ⟨z * r, hr, sign_twice hz r⟩
  have hcv : Convex ℝ (orientedInterior I z) :=
    hi.interior.linear_preimage (LinearMap.mul ℝ ℝ z)
  rw [he]
  exact ⟨(orientedInterior_open _ _).inter isOpen_Ioi, (hcv.inter (convex_Ioi _)).ordConnected⟩

/-- Proposition 7.3 (nri:annular), eq:end-speed through parts (i) and (ii).
Only part (ii) requires Lemma 7.1. -/
theorem cluster_and_tail (hc : OpenClusterStatement) (hz : IsSign z)
    (ho : IsOpen U) {F : Point n → ℝ} (hf : ContDiffOn ℝ 1 F U) (hF : S.DefScalar U F)
    (hm : MetricValues U M) (hm' : ContinuousOn M U) (hi : Convex ℝ I)
    (hθ : ContDiffOn ℝ 1 θ I) (hmap : MapsTo θ I U)
    (hd : ∀ t ∈ interior I, HasDerivAt θ (-metricGradient M F (θ t)) t) :
    RightLimitZero d.O (fun r ↦ ‖θ (z * r) - d.p‖ ^ d.v) ∧
    (OpenLimitStatement → ∀ A : Set (Point n), A ⊆ U → S.DefSet A →
      ∃ s ∈ d.O, ∃ e ∈ ({0, 1} : Set ℕ), ∀ r ∈ d.O ∩ Ici s, Blocks.hit θ A (z * r) = e) := by
  have hoff := d.open_V ho
  have hG := d.G_def hF
  have hreg := d.G_regular hf
  have hD := S.restrictBall (n := n) hG 0 (half_pos d.hε)
  obtain ⟨hne, hop, hoc⟩ := d.time_domain hi hz
  have hmap' := hmap.mono_left interior_subset
  obtain ⟨hsc, hsp, hfield, heq, k, hk, hb⟩ := d.metric_data ho hm' hm
  have hflow := d.flow hz ho hf hm (hθ.mono interior_subset) hmap' hd hne hop hoc hsc hsp
  have hlim := hc S n 0 (d.ε / 2) k (half_pos d.hε) hk d.V hoff (d.G F)
    hreg (S.domain hD) hD d.field hfield hb d.O d.clock d.Y hflow (d.Y_cluster hz)
  constructor
  · intro δ hδ
    obtain ⟨s, hs, ht⟩ := hlim δ hδ
    refine ⟨s, hs, fun r hr hsr ↦ ?_⟩
    dsimp only
    rw [← (d.incidence hz r hr).2]
    simpa only [sub_zero] using ht r hr hsr
  · intro hl A hau ha
    obtain ⟨hN, hdN, hmN, hbN⟩ := d.small_data
    obtain ⟨s, hs, e, he, h⟩ := hl S n 0 d.L (d.ε / 2) d.β d.hL (half_pos d.hε) d.hβ
      d.V hoff (S.domain hG) (d.G F) hreg hG (d.E A) inter_subset_left (d.E_def hau ha)
      d.field d.N hN hdN hfield hmN heq hbN d.O d.clock d.Y hflow hlim
    exact ⟨s, hs, e, he, fun r hr ↦ (d.hit_eq hz hmap' A r hr.1).symm.trans (h r hr)⟩

end AnnularEnd

/-- Proposition 7.3 (nri:annular). The proof conditional precisely on Lemmas 7.1 and 7.2. -/
theorem annular_of_open (hl : OpenLimitStatement) (hc : OpenClusterStatement) :
    AnnularIncidenceStatement := by
  intro S n U ho hu F hf hF A hau ha M hm' hm I hi J θ hθ hmap hd Z _ hz D
  have he (z : Z) := (D z).cluster_and_tail hc (hz _ z.property) ho hf hF hm hm' hi hθ hmap hd
  have htail (z : Z) := (he z).2 hl A hau ha
  exact ⟨fun z ↦ (he z).1, htail,
    annular_union hl S n U ho hu F hf hF A hau ha M hm I hi θ hθ hmap hd Z hz D htail⟩

#print axioms AnnularEnd.time_domain
#print axioms AnnularEnd.cluster_and_tail
#print axioms annular_of_open

end DefinableGradient
