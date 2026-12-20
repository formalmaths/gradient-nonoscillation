module

public import DefinableGradient.OpenClusterOriginalSpectral
public import DefinableGradient.OpenClusterOriginalUnary
public import DefinableGradient.ClusterSelection
public import DefinableGradient.ClusterSlope
public import DefinableGradient.ClusterDistance
public import DefinableGradient.ClusterExit

/-! # Convergence from a finite cluster point by the original spectral argument -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient
open Cluster

/-- Lemma 7.2 (lem:open-cluster).
Compress the energy, use the spectral theorem on the local metric
and apply Lemma 2.54 to a definable near-minimizer on the levels.
The integrated speed bound rules out a first exit from a small ball. -/
theorem open_cluster_original : OpenClusterStatement := by
  intro S n p R K hR hK U ho D F hf hD hd M hm hbound J ρ θ hflow hlim
  let ℓ := level F θ J
  let g := gap F θ J
  -- Equations cluster-potential, cluster-dissipation and cluster-angle.
  have hgn (t) (ht : t ∈ J) : 0 ≤ g t := gap_nonneg ht
  obtain ⟨hgc, hga⟩ := gap_antitone ho hf hm hflow
  have hglim := gap_limit hflow.1 hga
  have hz (t) (ht : t ∈ J) (h : g t = 0) :=
    stationary ho hf hm hflow ht h
  have hang (t) (ht : t ∈ J) (htD : θ t ∈ D) :=
    angle_original ho hf hm hflow hK ht (hbound _ htD)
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
  -- Equations cluster-selection, cluster-unary and cluster-slope.
  obtain ⟨σ, hσD, hσb, hσ, hsel⟩ := selection hop hne hbd hD hreg hdef ℓ
  obtain ⟨b, hb, ha, hc, hu, _, c, hsign⟩ :=
    unary_control_original S (n := n) (levels_finite hdef ℓ) σ hσb hσ
  have hsl := slope hop hreg hb hσD hsel ha hc hu
  -- Equations cluster-length and cluster-speed, including the stationary case.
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
  obtain ⟨hi, _, _⟩ := cluster_length hb.1 hR hc hσR hsign hw'
  have hspeed (t : ℝ) (ht : t ∈ J) (hp : θ t ∈ Metric.ball p R) (hg : g t ∈ Ico 0 b) :
      ‖deriv θ t‖ ≤ 2 * K ^ 2 * w (g t) * (-deriv g t) := by
    have htD : θ t ∈ D := ⟨hmap ht, hp⟩
    have he : H F (θ t) = ℓ + g t := (add_sub_cancel _ _).symm
    obtain ⟨h₁, h₂⟩ := hang t ht htD
    exact speed_nonneg hsl htD hg he (h₁.trans h₂) (fun h ↦ (hz t ht h).2) hw hw'
  -- Equations cluster-distance and cluster-entry. Use the antitone
  -- substitution and continuity of the integral at zero, then first exit.
  obtain ⟨hB, h0, hdist⟩ := distance_budget K hb.1 hi hn hθ hga hgc hgn hconn hJ hspeed
  exact of_budget hR hJ hconn hθ.continuousOn hlim hgn hglim hb.1 hB h0 hdist

#print axioms open_cluster_original

end DefinableGradient
