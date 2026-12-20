module

public import DefinableGradient.WorkOrderAmplify
public import DefinableGradient.WorkSquareOriginal

/-! # The full-level reserve from the amplified observation -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Comparison) {V W : Set (Point C.m)} {M : ℝ} {r s : ℕ}

/-- Theorem 3.32 (nri:tilted:order, eq:work-state).
The level variables and the state square of Setting 3.27, constructed
from the comparison and its dominating observation. -/
def reserve (Y : Set (Point C.m)) (hY : Y ∈ C.T) (ho : IsOpen Y)
    (n : ℕ+) (j : Point C.m → Point n)
    (hj : Bornology.IsBounded (j '' Y) ∧ C.S.DefMap Y j ∧ ContDiffOn ℝ 2 j Y)
    (hd : ∀ y ∈ Y, ∀ c, ‖fderiv ℝ C.ψ y c‖ ≤ ‖fderiv ℝ j y c‖) : Reserve := by
  let X := fun z : Point C.m × ℝ ↦ -toEuclideanLin (C.G z.1)⁻¹ (C.qstar z)
  let P := fun z : Point C.m × ℝ ↦ ‖fderiv ℝ j z.1 (X z)‖
  let μ := fun z : Point C.m × ℝ ↦ Real.sqrt (‖C.Astar z‖^2 + (C.a z.1 * P z)^2)
  let b := fun z : Point C.m × Point C.k ↦ C.q z - C.qstar (z.1, C.H z)
  let Q := fun z ↦ -⟪b z, C.Y z⟫ - C.a z.1 * ⟪C.A z, C.Z z⟫
  let S := fun z ↦ Real.sqrt (⟪b z,toEuclideanLin (C.G z.1)⁻¹ (b z)⟫ +
    ‖C.A z‖^2 + ‖C.Astar (z.1, C.H z)‖^2)
  refine ⟨C,Y,⟨hY,ho⟩,n,j,⟨hj.2.2,hj.1,hj.2.1,hd⟩,C.E ∩ (Y ×ˢ univ),rfl,
    X,P,μ,fun _ _ ↦ ⟨rfl,rfl,rfl⟩,S,Q,b,?_⟩
  rintro z hz _ rfl
  have hu := (C.family.members _ hY).1
  rw [C.restriction _ hu] at hz
  have hl := Choice.spectral C.toLevel (hu hz.2.1) (b z)
  have hn := (mul_nonneg (inv_nonneg.mpr (zero_le_one.trans C.bound)) (sq_nonneg _)).trans hl
  exact ⟨Real.sqrt_nonneg _,rfl,
    Real.sq_sqrt (add_nonneg (add_nonneg hn (sq_nonneg _)) (sq_nonneg _)),rfl⟩

#print axioms reserve

end DefinableGradient.Levels.WorkOrder
