module

public import DefinableGradient.DiskMetricSource
public import DefinableGradient.QuadraticFieldSplit

/-! # Block diagonal action and the padded graph derivative -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

/-- Lemma 3.16 (lem:disk-metric, eq:disk:remainder), the action of the
block diagonal in the prescribed order of Euclidean coordinates. -/
theorem diagonal {m k : ℕ} (G : Mat m) (H : Mat k) (u : Point m) (v : Point k) :
    toEuclideanLin (diskDiag G H) (concatenate u v) =
      concatenate (toEuclideanLin G u) (toEuclideanLin H v) := by
  ext i
  change (diskDiag G H *ᵥ (concatenate u v).ofLp) i =
    Fin.append (G *ᵥ u.ofLp) (H *ᵥ v.ofLp) i
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;>
    simp [mulVec,dotProduct,Fin.sum_univ_add,diskDiag,concatenate,Fin.append_left,Fin.append_right]

/-- Lemma 3.16 (lem:disk-metric), evaluate a transpose by pairing. -/
theorem pair_transpose {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (b : Point m) (q : Point d) :
    ⟪b,toEuclideanLin Aᵀ q⟫ = ⟪toEuclideanLin A b,q⟫ := by
  rw [← conjTranspose_eq_transpose_of_trivial,toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right]

/-- Lemma 3.16 (lem:disk-metric, eq:disk:remainder), the tangent block
of 𝒬 before the rank-one term is added. -/
theorem pad {d m k : ℕ} (J : Matrix (Fin d) (Fin m) ℝ) (c : Point m) :
    toEuclideanLin (NormalChart.columns Jᵀ (0 : Matrix (Fin m) (Fin k) ℝ))ᵀ c =
      concatenate (toEuclideanLin J c) (0 : Point k) := by
  ext i
  change ((NormalChart.columns Jᵀ (0 : Matrix (Fin m) (Fin k) ℝ))ᵀ *ᵥ c.ofLp) i =
    Fin.append (J *ᵥ c.ofLp) (0 : Fin k → ℝ) i
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;>
    simp [mulVec,dotProduct,NormalChart.columns,Fin.append_left,Fin.append_right]

#print axioms diagonal
#print axioms pair_transpose
#print axioms pad

end DefinableGradient.NormalChart.DiskMetric
