module

public import DefinableGradient.ClusterSelection
public import DefinableGradient.ClusterEnergy
public import DefinableGradient.ClusterUnary
public import DefinableGradient.ClusterSlope
public import DefinableGradient.ClusterDistance
public import DefinableGradient.ClusterExit

/-! # Convergence at a finite cluster point on an open domain -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient
open Cluster

/-- Lemma 7.2 (lem:open-cluster). The energy estimate uses the positive
definite form directly. The integrated length argument uses the original
nonincreasing substitution and the first exit from a small ball. -/
theorem open_cluster : OpenClusterStatement := by
  intro S n p R K hR hK U ho D F hf hD hd M hm hbound J ρ θ hflow hlim
  let g := gap F θ J
  let ℓ := level F θ J
  obtain ⟨hgc, hgn, hga, hglim, hz, hang⟩ :=
    dissipation ho hf hm hflow (p := p) (R := R) hK hbound
  obtain ⟨⟨s, hs⟩, hJ, hconn, _, _, hθ, hmap, _⟩ := hflow
  have hne : D.Nonempty := by
    have hc := hlim
    unfold LowerLimitZero at hc
    rw [hJ.interior_eq] at hc
    obtain ⟨t, ht, _, he⟩ := hc R hR s hs
    exact ⟨θ t, hmap ht, Metric.mem_ball.mpr (by rwa [dist_eq_norm])⟩
  have hop : IsOpen D := ho.inter Metric.isOpen_ball
  have hbd : Bornology.IsBounded D := Metric.isBounded_ball.subset inter_subset_right
  have hreg : ContDiffOn ℝ 1 (H F) D := (regular F hf).mono inter_subset_left
  have hdef : S.DefScalar D (H F) := H_def hd
  obtain ⟨σ, hσD, hσb, hσ, hsel⟩ := selection hop hne hbd hD hreg hdef ℓ
  obtain ⟨b, hb, l, c, _, ha, hc, hu, hsign⟩ :=
    unary_control S (n := n) (levels_finite hdef ℓ) σ hσb hσ
  have hsl := slope hop hreg hb hσD hsel ha hc hu
  let w := fun u : ℝ ↦ if u = 0 then (0 : ℝ) else ‖deriv σ u‖
  have hw : w 0 = 0 := ite_eq_left rfl
  have hw' : ∀ u ∈ Ioo 0 b, w u = ‖deriv σ u‖ := fun _ h ↦ ite_eq_right h.1.ne'
  have hn : ∀ u ∈ Ico 0 b, 0 ≤ w u := by
    intro u _
    unfold w
    split
    · exact le_rfl
    · exact norm_nonneg _
  have hσR : MapsTo σ (Ioo 0 b) (Metric.ball p R) :=
    fun _ h ↦ (hσD (show _ ∈ Ioo (0 : ℝ) 1 from ⟨h.1, h.2.trans hb.2⟩)).2
  have hi := (cluster_length hb.1 hR hc hσR hsign hw').1
  have hspeed (t : ℝ) (ht : t ∈ J) (hp : θ t ∈ Metric.ball p R) (hg : g t ∈ Ico 0 b) :
      ‖deriv θ t‖ ≤ 2 * K ^ 2 * w (g t) * (-deriv g t) := by
    have htD : θ t ∈ D := ⟨hmap ht, hp⟩
    have he : H F (θ t) = ℓ + g t := (add_sub_cancel _ _).symm
    exact speed_nonneg hsl htD hg he (hang t ht htD) (hz t ht) hw hw'
  obtain ⟨hB, h0, hdist⟩ := distance_budget K hb.1 hi hn hθ hga hgc hgn hconn hJ hspeed
  exact of_budget hR hJ hconn hθ.continuousOn hlim hgn hglim hb.1 hB h0 hdist

#print axioms open_cluster
end DefinableGradient
