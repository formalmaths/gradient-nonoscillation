module

public import DefinableGradient.ReturnDiskComparison
public import DefinableGradient.ReturnCentralOriginal

/-! # The pulled product metric -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.DiskWork
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

open Visits Visits.DiskWork
variable (C : DiskVisits) {W E U : Set (Point C.m)} {q p : ℕ+}
    {Z : Point C.m → Point q} {ψ : Point C.m → Point p}
    {κ ε K : ℝ} {y : Point C.m} {R : ℝ} {O : Set (Point C.m × ℝ)}
    {L : Point C.m × ℝ → Mat (C.m + 1)}
local notation "𝓘" => Icc (1 / 2 : ℝ) 1
local notation "b₀" => diskFoot C.toAnchored
local notation "u₀" => (fun x : Point C.m × ℝ ↦ (C.a (Prod.fst x))⁻¹ * Prod.snd x)
local notation "B₀" => Set.ofPred (fun z ↦ z ∈ O ∧ u₀ z ∈ Icc (3 / 5) (9 / 10))

/-- Lemma 6.5 (lem:return-work, eq:return-aux, eq:return-lifted).
Undo the inverse product metric in the radial and base components. -/
theorem unlift {Y : Point C.m × ℝ} (hy : Y.1 ∈ C.U)
    {F : (Point C.m × ℝ) × ℝ → ℝ} {s : ℝ} {v : Point C.m × ℝ}
    (hv : Cap.pair v = -liftedField C.g F Y s) :
    (toEuclideanLin (C.g Y.1) v.1, v.2) =
      (-gradient (fun u ↦ F ((u, Y.2), s)) Y.1, -deriv (fun r ↦ F ((Y.1, r), s)) Y.2) := by
  have hg := (Bands.graph_metric_pos C.toNormal hy).det_pos.ne'
  have he := congrArg (toEuclideanLin (diskDiag (C.g Y.1) (1 : Mat 1))) hv
  rw [Cap.pair, DiskMetric.diagonal, Rotation.act_one, map_neg, liftedField,
    heightGradient, DiskMetric.diagonal, Rotation.act_one, DiskMetric.diagonal, Rotation.act_one,
    ← Rotation.act_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg), Rotation.act_one] at he
  have hcat (x : Point C.m) (r : ℝ) :
      -concatenate x (singletonCoord r) = Cap.pair (-x, -r) := by
    exact (map_neg (Cover.patchSplit C.m).symm (x, r)).symm
  rw [hcat] at he
  exact (show Function.Injective (@Cap.pair C.m) from
    Function.LeftInverse.injective read_pair) he

#print axioms unlift

end DefinableGradient.Return.DiskWork
