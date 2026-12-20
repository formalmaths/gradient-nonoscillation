module

public import DefinableGradient.WorkOrderSections

/-! # Strict contact on interior strips of a work band -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Reserve) {e : Point C.m × ℝ → ℝ} {σ : Point C.m × ℝ → Point C.k}
  {M : ℝ} {y : Point C.m} {v : ℝ}

/-- Theorem 3.32 (nri:tilted:order, eq:work-contact).
Restrict visits to a smaller member, keeping the same state. -/
theorem visit_mono {A B : Set (Point C.m)} (hb : B ∈ C.T) (hs : A ⊆ B) :
    C.visits A ⊆ C.visits B := by
  have hu := (C.family.members _ hb).1
  rw [C.restriction _ (hs.trans hu),C.restriction _ hu]
  exact fun _ h ↦ ⟨h.1,hs h.2.1,h.2.2⟩

/-- Theorem 3.32 (nri:tilted:order, eq:work-contact).
Apply Theorem 3.30 to the constructed density. On its strip
the band chain identity guarantees strict positivity of ‖A*‖. -/
theorem contact_strip {V : Set (Point C.m)} (hv : V ∈ C.T) (hM : 1 ≤ M)
    (he : ContDiffOn ℝ 2 e (C.V ×ˢ Ioo 0 1))
    (hσ : ContDiffOn ℝ 2 σ (C.V ×ˢ Ioo 0 1))
    (hd : Cap.DefGraph C.S (C.V ×ˢ Ioo 0 1) (singletonCoord ∘ e))
    (hdσ : Cap.DefGraph C.S (C.V ×ˢ Ioo 0 1) σ)
    (hc : ∀ y ∈ C.V, ∀ v ∈ Ioo 0 1, (y, e (y, v)) ∈ C.levelsV ∧
      ‖deriv (fun t ↦ σ (y, t)) v‖ ≤ M ∧ Chain C.toProfile e σ y v (e (y, v)))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ W ∈ C.T, W ⊆ C.V ∧ ∀ y ∈ W, ∀ v ∈ Ioo 0 1, ∀ c,
      ‖fderiv ℝ C.ψ y c‖ + ‖fderiv ℝ (fun x ↦ σ (x, v)) y c‖ ≤ ε * ‖fderiv ℝ C.j y c‖)
    (hf : Density C.S C.V M (kernel C e))
    {d : ℝ → ℝ} (hdc : ContinuousOn d (Icc 0 1))
    (hu : Uniform C.T C.V (primitive (kernel C e)) d) :
    ∀ s ∈ Icc 0 1, ∀ t ∈ Icc 0 1, s < t → d s < d t →
    ∃ l ∈ Ioo s t, ∃ h ∈ Ioo s t, ∃ W ∈ C.T, l < h ∧ W ⊆ V ∧
      ∀ z ∈ C.visits W, ∀ v ∈ Icc l h, C.H z = e (z.1, v) →
        contact C.toComparison e z v ≤ -‖C.Astar (z.1, e (z.1, v))‖ ^ 2 / 4 ∧
          -‖C.Astar (z.1, e (z.1, v))‖ ^ 2 / 4 < 0 := by
  intro s hs t ht hst hdt
  have hder (y) (hy : y ∈ C.V) (v) (h : v ∈ Ioo (0 : ℝ) 1) :
      deriv (fun u ↦ e (y,u)) v = C.a y * C.μ (y,e (y,v)) * kernel C e (y,v) := by
    obtain ⟨hl,hb,hh⟩ := hc y hy v h
    exact (kernel_bounds C hy hl hh hb).2.2.1
  obtain ⟨l,hl,h,hh,W,hW,hlt,hsu,hneg⟩ :=
    strict_original C M hM e σ he hσ hd hdσ (by rintro y hy v h _ rfl; exact hc y hy v h)
      hsmall _ hf hder d hdc hu s hs t ht hst hdt
  refine ⟨l,hl,h,hh,W ∩ V,C.family.inter_mem hW hv,hlt,inter_subset_right,?_⟩
  intro z hz v hmem hE
  have hzw := visit_mono C hW inter_subset_left hz
  have hzv := visit_mono C C.mem.1 hsu hzw
  have hy := (WorkSquare.actual C hzv hE.symm).2.1
  have h₀ := Icc_subset_Ioo (hs.1.trans_lt hl.1) (hh.2.trans_le ht.2) hmem
  obtain ⟨hlv,hb,hh'⟩ := hc _ hy v h₀
  have hA := (positive C hy hlv hh' hb).2.2.2.2.2.1
  have hS := (WorkSquare.bounds C hzv hE.symm).2.2.2
  exact ⟨(hneg z hzw v hmem hE).1.trans
    (div_le_div_of_nonneg_right (neg_le_neg (pow_le_pow_left₀ hA.le hS _)) (by norm_num)),
    div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hA)) (by norm_num)⟩

#print axioms visit_mono
#print axioms contact_strip

end DefinableGradient.Levels.WorkOrder
