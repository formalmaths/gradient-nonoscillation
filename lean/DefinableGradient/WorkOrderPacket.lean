module

public import DefinableGradient.WorkOrderBlocks

/-! # The full position packet on one common restriction -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Comparison) {V W : Set (Point C.m)} {M : ℝ} {r s : ℕ}

/-- Theorem 3.32 (nri:tilted:order, eq:work-position-packet and
eq:work-first-packet). Assemble ψ, the graph positions, and the
scaled band rows, in this order, and scale the entire stack. -/
theorem position_packet (hv : V ∈ C.T) (ho : IsOpen V)
    (hm : M = 1 + C.k.val * Metric.diam C.K)
    (σ : Fin r → Point C.m × ℝ → Point C.k) (τ : Fin s → Point C.m → Point C.k)
    (hc : ∀ i, ContDiffOn ℝ 2 (σ i) (V ×ˢ Ioo 0 1) ∧ MapsTo (σ i) (V ×ˢ Ioo 0 1) C.K ∧
      Cap.DefGraph C.S (V ×ˢ Ioo 0 1) (σ i))
    (ht : ∀ i, ContDiffOn ℝ 2 (τ i) V ∧ MapsTo (τ i) V C.K ∧ C.S.DefMap V (τ i))
    (hb : ∀ i, ∀ y ∈ V, ∀ t ∈ Ioo (0 : ℝ) 1, ‖deriv (fun u ↦ σ i (y, u)) t‖ ≤
      C.k.val * Metric.diam C.K) :
    ∃ W ∈ C.T, IsOpen W ∧ W ⊆ V ∧ ∃ (p : ℕ+) (ρ : Point C.m → Point p),
      (Bornology.IsBounded (ρ '' W) ∧ C.S.DefMap W ρ ∧ ContDiffOn ℝ 2 ρ W) ∧
      ∀ y ∈ W, ∀ c, ∀ v ∈ Ioo (0 : ℝ) 1,
        ‖fderiv ℝ C.ψ y c‖ + ∑ i, ‖fderiv ℝ (τ i) y c‖ +
          ∑ i, ‖fderiv ℝ (fun x ↦ σ i (x, v)) y c‖ ≤ ‖fderiv ℝ ρ y c‖ := by
  obtain ⟨W,hW,hw,hs,d,φ,hφ⟩ := position_rows C hv ho hm σ hc hb
  obtain ⟨hu,hd⟩ := C.family.members _ hW
  have hψ := And.intro (C.packet.2.1.subset (image_mono hu))
    (And.intro (C.S.defMap_subset C.m.pos C.pDim.pos C.packet.2.2 hd hu) (C.packet.1.mono hu))
  obtain ⟨q,g,_,hg,eg⟩ := append_blocks C.m.pos hw (p := C.pDim) hψ (fun _ ↦ C.k) τ
    (fun i ↦ ⟨C.compact.2.1.isBounded.subset ((ht i).2.1.mono_left hs).image_subset,
      C.S.defMap_subset C.m.pos C.k.pos (ht i).2.2 hd hs,(ht i).1.mono hs⟩)
  let a := 4 * C.m.val * Real.sqrt C.k.val * M
  have ha : 0 ≤ a := by
    have hK := Metric.diam_nonneg (s := C.K)
    unfold a
    rw [hm]
    positivity
  let F := fun i y ↦ a • φ i y
  have hF (i : Fin r) := scale_block hw (p := d i)
    ⟨(hφ i).1,(hφ i).2.1,(hφ i).2.2.1⟩ ha
  obtain ⟨p,u,_,hu',eu⟩ :=
    append_blocks C.m.pos hw (p := q) hg d F (fun i ↦ (hF i).1)
  let A := Real.sqrt (1 + (s : ℝ) + r)
  obtain ⟨hρ,eρ⟩ := scale_block hw (p := p) hu' (show 0 ≤ A from Real.sqrt_nonneg _)
  refine ⟨W,hW,hw,hs,p,fun x ↦ A • u x,hρ,?_⟩
  intro y hy c v h
  rw [eρ y hy c]
  refine le_trans (add_le_add le_rfl (Finset.sum_le_sum (g := fun i ↦
    ‖fderiv ℝ (F i) y c‖) ?_)) (position_sum _ (fun i ↦ ‖fderiv ℝ (τ i) y c‖)
      (fun i ↦ ‖fderiv ℝ (F i) y c‖) (norm_nonneg _) ?_)
  · intro i _
    exact ((hφ i).2.2.2 y hy v h c).trans_eq ((hF i).2 y hy c).symm
  · rw [eu y hy c,eg y hy c]

#print axioms position_packet

end DefinableGradient.Levels.WorkOrder
