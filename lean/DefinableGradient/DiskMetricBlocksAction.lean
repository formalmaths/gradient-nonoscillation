module

public import DefinableGradient.DiskMetricMixed

/-! # The auxiliary matrix and its two normalization factors -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

/-- Lemma 3.16 (lem:disk-metric, eq:disk:aux-rows), transpose of a
two-block derivative evaluated on a single vector. -/
theorem transpose_columns {m k d : ℕ} (B : Matrix (Fin d) (Fin m) ℝ)
    (H : Matrix (Fin d) (Fin k) ℝ) (p : Point d) :
    toEuclideanLin (NormalChart.columns B H)ᵀ p =
      concatenate (toEuclideanLin Bᵀ p) (toEuclideanLin Hᵀ p) := by
  apply ext_inner_left ℝ
  intro x
  obtain ⟨⟨b,h⟩,rfl⟩ := (unpack m k).symm.surjective x
  change ⟪concatenate b h,_⟫ = ⟪concatenate b h,_⟫
  rw [pair_transpose,columns_action,inner_add_left,Barrier.inner_concat,
    pair_transpose,pair_transpose]

/-- Lemma 3.16 (lem:disk-metric), the diagonal normalization 𝔏. -/
def scale (C : Anchored) (y : Point C.m) : Mat (C.m + C.k.val) :=
  diskDiag ((C.a y)⁻¹ • (1 : Mat C.m)) (((C.a y)^2)⁻¹ • (1 : Mat C.k))

/-- Lemma 3.16 (lem:disk-metric), the comparison matrix 𝔊. -/
def baseline (C : Anchored) (y : Point C.m) : Mat (C.m + C.k.val) :=
  diskDiag (C.G y) ((C.a y)^2 • (1 : Mat C.k))

/-- Lemma 3.16 (lem:disk-metric, eq:disk:aux-rows), 𝔇 in its
two column blocks, with one factor of the width on each derivative. -/
def auxiliary (C : Anchored) (y : Point C.m) (z : Point C.k) :=
  NormalChart.columns
    (Q C y z + C.a y • jacobian (fun x ↦ v C (x,z)) y)
    (C.a y • jacobian (fun r ↦ v C (y,r)) z)

/-- Lemma 3.16 (lem:disk-metric, eq:disk:aux-rows), subtract
the baseline and apply the two diagonal factors. -/
theorem normalize (C : Anchored) {y : Point C.m} (hy : y ∈ C.U)
    (c u : Point C.m) (Z t : Point C.k) :
    toEuclideanLin (scale C y)
      (concatenate (toEuclideanLin (C.G y) c + C.a y • u) (C.a y ^ 2 • (Z + t)) -
        toEuclideanLin (baseline C y) (concatenate c Z)) = concatenate u t := by
  have ha := (C.width.2.1 y hy).ne'
  rw [baseline,diagonal,map_smul,LinearMap.smul_apply,Rotation.act_one,Fourth.cat_sub,
    add_comm (toEuclideanLin (C.G y) c),add_sub_cancel_right,smul_add,add_comm (_ • Z),
    add_sub_cancel_right,scale,diagonal,map_smul toEuclideanLin,
    map_smul toEuclideanLin,LinearMap.smul_apply,
    LinearMap.smul_apply,Rotation.act_one,Rotation.act_one,inv_smul_smul₀ ha,
    inv_smul_smul₀ (pow_ne_zero _ ha)]

#print axioms transpose_columns
#print axioms scale
#print axioms baseline
#print axioms auxiliary
#print axioms normalize

end DefinableGradient.NormalChart.DiskMetric
