module

public import DefinableGradient.WorkOrderPrimitives

/-! # The final observation controlling the primitive derivatives -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Reserve) {M : ℝ} {r : ℕ} {V Z : Set (Point C.m)}
    {f : Fin r → Point C.m × ℝ → ℝ}

/-- Theorem 3.32 (nri:tilted:order, eq:work-last-packet).
Append the scaled integral rows to j. The case r = 0 gives j itself. -/
theorem last_packet (hv : V ∈ C.T) (ho : IsOpen V) (hs : V ⊆ C.V)
    (p : Fin r → ℕ+) (L : Fin r → ℝ) (g : ∀ i, Point C.m → Point (p i))
    (hg : ∀ i, 1 ≤ L i ∧ (Bornology.IsBounded (g i '' V) ∧ C.S.DefMap V (g i) ∧
      ContDiffOn ℝ 2 (g i) V) ∧
      ∀ y ∈ V, ∀ c, IntervalIntegrable (fun v ↦ |fderiv ℝ (fun x ↦ f i (x, v)) y c|) volume 0 1 ∧
        (∫ v in (0 : ℝ)..1, |fderiv ℝ (fun x ↦ f i (x, v)) y c|) ≤
          L i * ‖fderiv ℝ (g i) y c‖) :
    ∃ (q : ℕ+) (l : Point C.m → Point q), q.val = C.n.val + ∑ i, (p i).val ∧
      (Bornology.IsBounded (l '' V) ∧ C.S.DefMap V l ∧ ContDiffOn ℝ 2 l V) ∧
      ∀ y ∈ V, ∀ c,
        ‖fderiv ℝ C.j y c‖ + ∑ i, (∫ v in (0 : ℝ)..1, |fderiv ℝ (fun x ↦ f i (x, v)) y c|) ≤
          ‖fderiv ℝ l y c‖ := by
  let F := fun i y ↦ L i • g i y
  have hF (i : Fin r) := scale_block ho (p := p i) (hg i).2.1 (zero_le_one.trans (hg i).1)
  have hj := And.intro (C.rows.2.1.subset (image_mono hs))
    (And.intro (C.S.defMap_subset C.m.pos C.n.pos C.rows.2.2.1 (C.family.members _ hv).2 hs)
      (C.rows.1.mono hs))
  obtain ⟨q,u,hq,hu,eu⟩ := append_blocks C.m.pos ho (p := C.n) hj p F (fun i ↦ (hF i).1)
  let A := Real.sqrt (1 + (r : ℝ))
  obtain ⟨hl,el⟩ := scale_block ho (p := q) hu (show 0 ≤ A from Real.sqrt_nonneg _)
  refine ⟨q,fun x ↦ A • u x,hq,hl,?_⟩
  intro y hy c
  rw [el y hy c]
  have hsum : ‖fderiv ℝ C.j y c‖ + ∑ i, ‖fderiv ℝ (F i) y c‖ ≤ A * ‖fderiv ℝ u y c‖ := by
    have h := position_sum ‖fderiv ℝ C.j y c‖ (fun _ : Fin 0 ↦ 0)
      (fun i ↦ ‖fderiv ℝ (F i) y c‖) (norm_nonneg (fderiv ℝ u y c)) (by simpa using eu y hy c)
    simpa [A] using h
  refine le_trans (add_le_add le_rfl (Finset.sum_le_sum ?_)) hsum
  intro i _
  exact ((hg i).2.2 y hy c).2.trans_eq ((hF i).2 y hy c).symm

#print axioms last_packet

end DefinableGradient.Levels.WorkOrder
