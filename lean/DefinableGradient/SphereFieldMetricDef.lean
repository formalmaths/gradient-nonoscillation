module

public import DefinableGradient.SphereFieldMetric

/-! # Definability of the extended metric -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Comparison
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C)
  {n : ℕ} {u : Point n → Point (C.m + 1)} {z : Point n → Point C.k}
  {p : Point (C.m + 1) × Point C.k}

open FrameCalc

/-- Lemma 4.7 (lem:sphere-field, it:sphere-data). Definability of
the graph metric with an additional unit block. Over a point this
block matrix is constant. -/
theorem metric_def : C.S.DefMatrix C.polarDomain L.gbar := by
  let f := fun y ↦ C.g (fstCoord C.m 1 y)
  let G := fun y ↦ diskDiag (f y) (1 : Mat 1)
  have hn := Nat.succ_pos C.m
  have hd := (PolarTests.domain_data C).2
  have hG : MDef C.S C.polarDomain G := by
    rcases Nat.eq_zero_or_pos C.m with hz|hm
    · have h : Subsingleton (Point C.m) := by rw [hz]; infer_instance
      have hconst : G = fun _ ↦ diskDiag (C.g 0) (1 : Mat 1) := by
        funext y
        unfold G f
        rw [Subsingleton.elim (fstCoord C.m 1 y) 0]
      rw [hconst]
      exact MDef.const hn hd _
    have hπ : C.S.DefMap C.polarDomain (fstCoord C.m 1) := by
      apply map_of_test
      exact ((first (C.m + 1) C.m).mem (Nat.add_pos_left hn _) hn hd).conj
        ((second _ _).eq ((first C.m 1).lift _) C.S)
    have hF : MDef C.S C.polarDomain f :=
      RankAux.compose_def hm hπ (F := flatten ∘ C.g) (base_metric C).2 (fun _ h ↦ h.1)
    apply MDef.combine hF (MDef.const hn hd (1 : Mat 1)) hn (Nat.mul_pos hm hm)
      (by decide) diskDiag
    intro k X Y hx hy i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [diskDiag,finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd,
        fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂]
    · exact hx _ _
    · exact Formula.const 0
    · exact Formula.const 0
    · exact hy _ _
  change MDef C.S C.polarDomain L.gbar
  unfold MDef OMinimal.DefMap at hG ⊢
  convert hG using 1
  apply Set.image_congr
  intro y hy
  exact congrArg (fun A ↦ concatenate y (flatten A)) (diagonal_eq C L hy)

#print axioms metric_def

end DefinableGradient.Polar.Comparison
