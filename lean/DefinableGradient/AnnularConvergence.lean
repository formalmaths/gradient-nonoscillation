module

public import DefinableGradient.AnnularLimit
public import DefinableGradient.MainTheorems

/-! # The first conclusion with the full quantifiers of the proposition -/

@[expose] public section
open Set
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient

/-- Proposition 7.3(i) (nri:annular), with all the input data,
including the target and the entire family of chosen signs. -/
theorem annular_convergence :
    ∀ (S : OMinimal) (n : ℕ+) (U : Set (Point n)), IsOpen U → S.DefSet U →
    ∀ F : Point n → ℝ, ContDiffOn ℝ 1 F U → S.DefScalar U F →
    ∀ A : Set (Point n), A ⊆ U → S.DefSet A →
    ∀ M : Point n → Mat n, ContinuousOn M U → MetricValues U M →
    ∀ I : Set ℝ, Convex ℝ I →
    let J := interior I
    ∀ θ : ℝ → Point n, ContDiffOn ℝ 1 θ I → MapsTo θ I U →
    (∀ t ∈ J, HasDerivAt θ (-metricGradient M F (θ t)) t) →
    ∀ Z : Set ℝ, Z.Nonempty → (∀ z ∈ Z, IsSign z) →
    ∀ D : ∀ z : Z, AnnularEnd S (n := n) U M J θ z.val,
      ∀ z : Z, RightLimitZero (OrientedTail J z.val (D z).T)
        (fun r ↦ ‖θ (z.val * r) - (D z).p‖ ^ (D z).v) := by
  intro S n U ho _ F hf hF A _ _ M hm' hm I hi J θ hθ hmap hd Z _ hz D z
  exact annular_limit (D z) (hz _ z.property) ho hf hF hm hm' hi hθ hmap hd

/-- Corollary 1.2 (cor:locally-definable), the step from Theorem 1.1,
using the verified Lemma 7.2. -/
theorem local_of_euclidean (h : EuclideanIncidenceStatement) : LocalIncidenceStatement :=
  local_of_cluster_euclidean open_cluster h

/-- Corollary 1.2 (cor:locally-definable), conditional on Proposition 7.3 only. -/
theorem local_of_annular (h : AnnularIncidenceStatement) : LocalIncidenceStatement :=
  local_of_euclidean (euclidean_of_annular h)

#print axioms annular_convergence
#print axioms local_of_euclidean
#print axioms local_of_annular
end DefinableGradient
