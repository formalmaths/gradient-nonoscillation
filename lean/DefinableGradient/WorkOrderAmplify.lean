module

public import DefinableGradient.WorkOrderDerivative

/-! # Amplifying the position derivatives in the complete family -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Comparison) {V W : Set (Point C.m)} {M : ℝ} {r s : ℕ}

/-- Theorem 3.32 (nri:tilted:order, eq:work-second-packet).
Adjoin the square roots to ρ, with exactly twice its dimension.
The same j dominates Dρ outright and with arbitrarily small factor
after restriction in the complete family. -/
theorem amplify {p : ℕ+} {ρ : Point C.m → Point p} (hw : W ∈ C.T) (ho : IsOpen W)
    (hρ : Bornology.IsBounded (ρ '' W) ∧ C.S.DefMap W ρ ∧ ContDiffOn ℝ 2 ρ W) :
    ∃ Y ∈ C.T, IsOpen Y ∧ Y ⊆ W ∧ ∃ (n : ℕ+) (j : Point C.m → Point n),
      n.val = 2 * p.val ∧
      (Bornology.IsBounded (j '' Y) ∧ C.S.DefMap Y j ∧ ContDiffOn ℝ 2 j Y) ∧
      (∀ y ∈ Y, ∀ c, ‖fderiv ℝ ρ y c‖ ≤ ‖fderiv ℝ j y c‖) ∧
      ∀ ε : ℝ, 0 < ε → ∃ A ∈ C.T, A ⊆ Y ∧
        ∀ y ∈ A, ∀ c, ‖fderiv ℝ ρ y c‖ ≤ ε * ‖fderiv ℝ j y c‖ := by
  obtain ⟨ζ,hζ,Y,hY,hy,hs,hz⟩ := root_domain C (p := p) hw ho hρ.1 hρ.2.1
  have hf := And.intro (hρ.1.subset (image_mono hs))
    (And.intro (C.S.defMap_subset C.m.pos p.pos hρ.2.1 (C.family.members _ hY).2 hs)
      (hρ.2.2.mono hs))
  have hg := roots_data (p := p) hf hz
  have df (y) (h : y ∈ Y) :=
    (hf.2.2.contDiffAt (hy.mem_nhds h)).differentiableAt (by norm_num)
  have dg (y) (h : y ∈ Y) :=
    (hg.2.2.contDiffAt (hy.mem_nhds h)).differentiableAt (by norm_num)
  refine ⟨Y,hY,hy,hs,⟨_,Nat.add_pos_left p.pos p.val⟩,
    fun y ↦ concatenate (ρ y) (roots ζ (ρ y)),(two_mul _).symm,
    DiskMetric.concat_data C.m.pos hf hg,
    fun y h c ↦ (DiskMetric.concat_derivative (df y h) (dg y h) c).1,?_⟩
  intro ε he
  obtain ⟨A,ha,hA⟩ := hζ ((ε/2)^2) (by positivity)
  refine ⟨Y ∩ A,C.family.inter_mem hY ha,inter_subset_left,?_⟩
  intro y h c
  have e : fstCoord C.m 0 y = y := by
    ext i
    exact congrArg (fun j ↦ y j) (Fin.ext rfl)
  exact root_small hy h.1 (df y h.1) (dg y h.1) hz he
    ((hA y (hs h.1) (by rw [e]; exact h.2)).trans_eq (mul_one _)) c

#print axioms amplify

end DefinableGradient.Levels.WorkOrder
