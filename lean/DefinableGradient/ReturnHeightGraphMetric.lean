module

public import DefinableGradient.ReturnHeightGraphDerivatives

/-! # The definable covector norm and absolute values -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.Height
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands
open WithLp Central

open FrameCalc Barrier.NoReturn
variable {S : OMinimal} {d : ℕ} {Q : Set (Point d)} {f : Point d → ℝ}

/-- Lemma 6.6 (nri:height, eq:height-regular). The absolute value is
the nonnegative solution of the squared equality. -/
theorem abs_def (hf : S.DefScalar Q f) : S.DefScalar Q (fun x ↦ |f x|) := by
  apply combine hf hf (fun u _ t ↦ 0 ≤ t ∧ t ^ 2 = u ^ 2)
    (fun u _ t ↦ ((Formula.const 0).le t S).conj (t.sq.eq u.sq S))
  intro x _ r
  exact ⟨fun h ↦ (sq_eq_sq₀ h.1 (abs_nonneg _)).mp (h.2.trans (sq_abs _).symm),
    fun h ↦ h.symm ▸ ⟨abs_nonneg _,sq_abs _⟩⟩

/-- Lemma 6.6 (nri:height, eq:height-regular). The nonnegative square
root, with its total real convention, has a definable graph. -/
theorem sqrt_def (hf : S.DefScalar Q f) : S.DefScalar Q (fun x ↦ Real.sqrt (f x)) := by
  apply combine hf hf (fun u _ t ↦ (0 ≤ t ∧ t ^ 2 = u) ∨ (u ≤ 0 ∧ t = 0))
    (fun u _ t ↦ (((Formula.const 0).le t S).conj (t.sq.eq u S)).disj
      ((u.le (Formula.const 0) S).conj (t.eq (Formula.const 0) S)))
  intro x _ r
  constructor
  · rintro (⟨hr,he⟩|⟨hu,rfl⟩)
    · rw [← he,Real.sqrt_sq hr]
    · exact (Real.sqrt_eq_zero_of_nonpos hu).symm
  rintro rfl
  exact (le_total 0 (f x)).imp (fun h ↦ ⟨Real.sqrt_nonneg _,Real.sq_sqrt h⟩)
    (fun h ↦ ⟨h,Real.sqrt_eq_zero_of_nonpos h⟩)

variable (C : Width)

/-- Lemma 6.6 (nri:height, eq:height-regular). The inverse product metric
uses the inverse of the graph metric and a final unit block. -/
theorem inverse_product_def :
    MDef C.S C.U (fun x ↦ diskDiag (C.g x)⁻¹ (1 : Mat 1)) := by
  have hm : 0 < C.m := C.positiveDim
  have hd := (dim C.m C.k).pos
  obtain ⟨hc,hp⟩ := position C.toNormal
  have hM := RankAux.compose_def hd hp (F := flatten ∘ C.M) C.flow.definableM C.position.1
  have hg : MDef C.S C.U C.g := by
    have h := RankAux.pullback_def hd C.base.1 hp (hc.of_le (by norm_num)) (M := C.M ∘ C.P) hM
    unfold MDef OMinimal.DefMap
    unfold OMinimal.DefMatrix OMinimal.DefMap at h
    convert h using 1
    apply Set.image_congr
    intro x hx
    simp only [C.metric x hx,Function.comp_apply,flatten]
  have hi := hg.inv hm hm fun _ hx ↦ (Bands.graph_metric_pos C.toNormal hx).det_pos.ne'
  apply MDef.combine hi (MDef.const hm C.base.2 (1 : Mat 1)) hm (Nat.mul_pos hm hm)
    (by decide) diskDiag
  intro k X Y hx hy i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [diskDiag,finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd,
      fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂]
  · exact hx _ _
  · exact Formula.const 0
  · exact Formula.const 0
  · exact hy _ _

/-- Lemma 6.6 (nri:height, eq:height-regular). Evaluate the dual norm
of any definable row on a definable base in U. -/
theorem dual_def {y : Point d → Point C.m} {w : Point d → Point (C.m + 1)}
    (hd : 0 < d) (hy : C.S.DefMap Q y) (hm : MapsTo y Q C.U) (hw : C.S.DefMap Q w) :
    C.S.DefScalar Q (fun x ↦ dual C (y x) (w x)) := by
  have hp := Nat.succ_pos C.m
  have hA : MDef C.S Q (fun x ↦ diskDiag (C.g (y x))⁻¹ (1 : Mat 1)) :=
    RankAux.compose_def C.positiveDim hy (inverse_product_def C) hm
  have hv := WorkOrder.action_def hd hp hp hA hw
  exact sqrt_def (WorkOrder.binary_map hd hp hp hw hv (fun a b ↦ singletonCoord ⟪a,b⟫)
    (fun a b ↦ (ProfileJet.inner_term a b).single))

#print axioms abs_def
#print axioms sqrt_def
#print axioms inverse_product_def
#print axioms dual_def

end DefinableGradient.Return.Height
