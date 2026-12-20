module

public import DefinableGradient.OpenCluster
public import DefinableGradient.AnnularIncidence

/-! # Convergence at each oriented end -/

@[expose] public section
noncomputable section
open Set
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient

/-- Proposition 7.3(i) (nri:annular), for an arbitrary selected end. Only
the assumptions needed for convergence are used. -/
theorem annular_limit {S : OMinimal} {n : ℕ+} {U : Set (Point n)}
    {M : Point n → Mat n} {I : Set ℝ} {θ : ℝ → Point n} {z : ℝ}
    (d : AnnularEnd S (n := n) U M (interior I) θ z) (hz : IsSign z)
    (ho : IsOpen U) {F : Point n → ℝ} (hf : ContDiffOn ℝ 1 F U) (hF : S.DefScalar U F)
    (hm : MetricValues U M) (hm' : ContinuousOn M U) (hi : Convex ℝ I)
    (hθ : ContDiffOn ℝ 1 θ I) (hmap : MapsTo θ I U)
    (hd : ∀ t ∈ interior I, HasDerivAt θ (-metricGradient M F (θ t)) t) :
    RightLimitZero (OrientedTail (interior I) z d.T)
      (fun r ↦ ‖θ (z * r) - d.p‖ ^ d.v) :=
  (d.cluster_and_tail open_cluster hz ho hf hF hm hm' hi hθ hmap hd).1

/-- Proposition 7.3 (nri:annular), after discharging Lemma 7.2. -/
theorem annular_of_limit (hl : OpenLimitStatement) : AnnularIncidenceStatement :=
  annular_of_open hl open_cluster

#print axioms annular_limit
#print axioms annular_of_limit
end DefinableGradient
