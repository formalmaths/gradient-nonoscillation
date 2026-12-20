module

public import DefinableGradient.LiftBallTransition

/-! # Triangular transitions and the differentiated entries -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Sample
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace
variable (C : DataLift) {b c : Point C.m} {y z v : Point (C.m + 1)}
    {Y : Mat (C.m + 1)} {i : Fin C.q}
    {U S : Set (Point C.m)}
    {E : Point C.m → Mat (C.m + 1)} {l : Fin C.m} {i' j : Fin (C.m + 1)}

/-- Lemma 4.11 (nri:pk:lift, eq:lift-transition). Triangularity,
positivity and the inverse bound give the diagonal lower estimate. -/
theorem transition_triangle (hb : (E b).IsUpperTriangular) (hb' : ∀ i, 0 < E b i i)
    (hc : (E c).IsUpperTriangular) (hc' : ∀ i, 0 < E c i i)
    (hh : ‖(transition C E b c)⁻¹‖ ≤ mu C) :
    (transition C E b c).IsUpperTriangular ∧ ∀ j, (mu C)⁻¹ ≤ transition C E b c j j := by
  have hm : 0 < mu C := by unfold mu; positivity
  obtain ⟨hi,hii⟩ := Cholesky.inverse hb hb'
  have ht : (transition C E b c).IsUpperTriangular := BlockTriangular.mul hc hi
  have hp (i) : 0 < transition C E b c i i := by
    have he := congrFun (IsUpperTriangular.diag_mul hc hi) i
    change transition C E b c i i = E c i i * (E b)⁻¹ i i at he
    rw [he,hii]
    exact mul_pos (hc' i) (inv_pos.mpr (hb' i))
  refine ⟨ht,fun j ↦ ?_⟩
  have h := (Matrix.norm_apply_le_l2_opNorm (transition C E b c)⁻¹ j j).trans hh
  rw [(Cholesky.inverse ht hp).2,Real.norm_of_nonneg (inv_pos.mpr (hp j)).le] at h
  exact (inv_anti₀ (inv_pos.mpr (hp j)) h).trans_eq (inv_inv _)

/-- Lemma 4.11 (nri:pk:lift, eq:lift-transition-derivative). The
linear readout of a scalar matrix coordinate. -/
def readEntry {p : ℕ} (i j : Fin p) : Mat p →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Lemma 4.11 (nri:pk:lift, eq:lift-triangular). Below the diagonal
the entry is identically zero in a neighborhood. Its derivative is
zero, and multiplication by the inverse preserves triangularity. -/
theorem delta_triangle (ho : IsOpen U) (hc : ContDiffOn ℝ 1 E U)
    (ht : ∀ x ∈ U, (E x).IsUpperTriangular) (hb : b ∈ U) (hp : ∀ i, 0 < E b i i) (l : Fin C.m) :
    (delta C E l b).IsUpperTriangular := by
  let R := fderiv ℝ E b (EuclideanSpace.single l 1)
  have hd := ((hc.contDiffAt (ho.mem_nhds hb)).differentiableAt one_ne_zero).hasFDerivAt
  have hR : R.IsUpperTriangular := by
    intro i j hij
    have hh := (readEntry i j).hasFDerivAt.comp b hd
    have hz : (readEntry i j ∘ E) =ᶠ[𝓝 b] fun _ ↦ (0 : ℝ) := by
      filter_upwards [ho.mem_nhds hb] with x hx using ht x hx hij
    have he := hh.unique ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) b).congr_of_eventuallyEq hz)
    exact DFunLike.congr_fun he (EuclideanSpace.single l 1)
  have h : (R * (E b)⁻¹).IsUpperTriangular :=
    BlockTriangular.mul hR (Cholesky.inverse (ht b hb) hp).1
  intro i j hij
  change C.a b * (R * (E b)⁻¹) i j = 0
  rw [h hij,mul_zero]

#print axioms transition_triangle
#print axioms readEntry
#print axioms delta_triangle

end DefinableGradient.Lift.Sample
