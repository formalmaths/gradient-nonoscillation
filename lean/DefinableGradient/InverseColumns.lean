module

public import DefinableGradient.RankTube

/-! # The two coordinate blocks in Lemma 2.45 -/

@[expose] public section
noncomputable section
open Set WithLp Matrix
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient.NormalChart

/-- Lemma 2.45 (eq:chart:bounds), action of the horizontal juxtaposition. -/
theorem columns_action {m k d : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (N : Matrix (Fin d) (Fin k) ℝ) (u : Point m) (v : Point k) :
    toEuclideanLin (columns A N) (concatenate u v) =
      toEuclideanLin A u + toEuclideanLin N v := by
  ext i
  change (columns A N).mulVec (concatenate u v).ofLp i = A.mulVec u.ofLp i + N.mulVec v.ofLp i
  simp [mulVec, dotProduct, Fin.sum_univ_add, columns, concatenate,
    Fin.append_left, Fin.append_right]

#print axioms columns_action

end DefinableGradient.NormalChart
