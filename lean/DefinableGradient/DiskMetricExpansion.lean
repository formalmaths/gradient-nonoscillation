module

public import DefinableGradient.DiskMetricBlocksAction
public import Mathlib.Tactic.Module

/-! # Expansion of the two column products -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

/-- Lemma 3.16 (lem:disk-metric, eq:disk:aux-rows), expand the two
column blocks of the quadratic product before applying 𝔏. -/
theorem expansion {d m k : ℕ} {X Y : Matrix (Fin d) (Fin m) ℝ} {H : Matrix (Fin d) (Fin k) ℝ}
    {B : Mat d} {G S R : Mat m} (a : ℝ) (c : Point m) (Z : Point k)
    (hG : Xᵀ * B * X = G) (hY : Xᵀ * B * Y = S + R)
    (hY' : Yᵀ * B * X = S + Rᵀ) (hH : Xᵀ * B * H = 0) (hH' : Hᵀ * B * X = 0) :
    let T := NormalChart.columns (X + a • Y) (a • H)
    let e := toEuclideanLin Y c + toEuclideanLin H Z
    toEuclideanLin (Tᵀ * B * T) (concatenate c Z) =
      concatenate (toEuclideanLin G c + a •
        (toEuclideanLin ((2 : ℝ) • S + R + Rᵀ) c +
          a • toEuclideanLin Yᵀ (toEuclideanLin B e)))
        (a^2 • toEuclideanLin Hᵀ (toEuclideanLin B e)) := by
  intro T e
  have ht : toEuclideanLin T (concatenate c Z) = toEuclideanLin X c + a • e := by
    unfold T e
    rw [columns_action,map_add toEuclideanLin,LinearMap.add_apply,map_smul toEuclideanLin,
      map_smul toEuclideanLin,LinearMap.smul_apply,LinearMap.smul_apply,add_assoc,← smul_add]
  have h₁ : toEuclideanLin Xᵀ (toEuclideanLin B (toEuclideanLin X c)) =
      toEuclideanLin G c := by rw [← hG,rectangular_action,rectangular_action]
  have h₂ : toEuclideanLin Yᵀ (toEuclideanLin B (toEuclideanLin X c)) =
      toEuclideanLin (S + Rᵀ) c := by rw [← hY',rectangular_action,rectangular_action]
  have h₃ : toEuclideanLin Hᵀ (toEuclideanLin B (toEuclideanLin X c)) = 0 := by
    rw [← rectangular_action,← rectangular_action,hH',map_zero,
      LinearMap.zero_apply]
  have h₄ : toEuclideanLin Xᵀ (toEuclideanLin B e) = toEuclideanLin (S + R) c := by
    unfold e
    rw [map_add,map_add,← rectangular_action,← rectangular_action,hY,
      ← rectangular_action,← rectangular_action,hH,map_zero,
      LinearMap.zero_apply,add_zero]
  rw [rectangular_action,ht,rectangular_action]
  unfold T
  rw [transpose_columns,transpose_add,transpose_smul,transpose_smul,
    map_add toEuclideanLin,LinearMap.add_apply,map_smul toEuclideanLin,
    map_smul toEuclideanLin,LinearMap.smul_apply,LinearMap.smul_apply]
  simp only [map_add,map_smul,h₁,h₂,h₃,h₄,LinearMap.add_apply,LinearMap.smul_apply,zero_add]
  congr 1 <;> module

#print axioms expansion

end DefinableGradient.NormalChart.DiskMetric
