module

public import DefinableGradient.WorkOrderGridCells

/-! # Simultaneous grid barriers and primitive errors -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Reserve) {V W : Set (Point C.m)} {r : ℕ} {M : ℝ}
    {e f v : Fin r → Point C.m × ℝ → ℝ} {d : Fin r → ℝ → ℝ}

/-- Theorem 3.32 (nri:tilted:order, eq:work-grid).
The active cells of the finite grid. The second index is j′−1. -/
def grid (d : Fin r → ℝ → ℝ) (N : ℕ+) : Set (Fin r × Fin N) :=
  {p | d p.1 (node N p.2.val) < d p.1 (node N (p.2.val + 1))}

/-- Theorem 3.32 (nri:tilted:order, eq:work-grid-sign).
Choose one strict barrier in each increasing grid cell and restrict
once for all those signs and all errors of the primitives. -/
theorem grid_sign (hv : V ∈ C.T) (ho : IsOpen V) (hM : 1 ≤ M) (N : ℕ+)
    (hd : ∀ i, ContinuousOn (d i) (Icc 0 1) ∧
      ContinuousOn (Function.uncurry (primitive (f i))) (C.V ×ˢ Icc 0 1) ∧
      Uniform C.T C.V (primitive (f i)) (d i))
    (hcontact : ∀ i, ∀ s ∈ Icc 0 1, ∀ t ∈ Icc 0 1, s < t → d i s < d i t →
    ∃ l ∈ Ioo s t, ∃ h ∈ Ioo s t, ∃ W ∈ C.T, l < h ∧ W ⊆ V ∧
      ∀ z ∈ C.visits W, ∀ v ∈ Icc l h, C.H z = e i (z.1, v) →
        contact C.toComparison (e i) z v ≤ -‖C.Astar (z.1, e i (z.1, v))‖ ^ 2 / 4 ∧
          -‖C.Astar (z.1, e i (z.1, v))‖ ^ 2 / 4 < 0) :
    ∃ W ∈ C.T, W ⊆ V ∧
    (∀ i, ∀ y ∈ W, ∀ t ∈ Icc 0 1, |primitive (f i) y t - d i t| ≤ M / N.val) ∧
    ∃ θ : grid d N → ℝ, ∀ p : grid d N,
      θ p ∈ Ioo (node N p.val.2.val) (node N (p.val.2.val + 1)) ∧
      ∀ z ∈ C.visits W, C.H z = e p.val.1 (z.1, θ p) →
        contact C.toComparison (e p.val.1) z (θ p) < 0 := by
  have h (p : grid d N) :
      ∃ t ∈ Ioo (node N p.val.2.val) (node N (p.val.2.val + 1)),
      ∃ A ∈ C.T, ∀ z ∈ C.visits A, C.H z = e p.val.1 (z.1,t) →
        contact C.toComparison (e p.val.1) z t < 0 := by
    obtain ⟨hl,hr,hle,_⟩ := node_bounds N p.val.2.isLt
    obtain ⟨a,ha,b,_,B,hB,hab,_,hh⟩ := hcontact _ _ hl _ hr hle p.property
    refine ⟨a,ha,B,hB,?_⟩
    intro z hz he
    obtain ⟨h₁,h₂⟩ := hh z hz a (left_mem_Icc.mpr hab.le) he
    exact h₁.trans_lt h₂
  choose θ hθ hA using h
  choose A ha hA' using hA
  have hm := zero_lt_one.trans_le hM
  have he : 0 < M / N.val := by positivity
  choose D hD hd' using fun i ↦
    StrictBarrier.evaluation C (hd i).1 (hd i).2.1 (hd i).2.2 he
  obtain ⟨B,hB,hbo,hbv,hba⟩ := common C.toComparison hv ho ha
  obtain ⟨W,hW,_,hwb,hwd⟩ := common C.toComparison hB hbo hD
  exact ⟨W,hW,hwb.trans hbv,fun i y hy ↦ (hd' i).2 y (hwd i hy),
    θ,fun p ↦ ⟨hθ p,fun z hz ↦ hA' p z (visit_mono C (ha p) (hwb.trans (hba p)) hz)⟩⟩

#print axioms grid
#print axioms grid_sign

end DefinableGradient.Levels.WorkOrder
