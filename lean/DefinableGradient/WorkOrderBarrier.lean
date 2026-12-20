module

public import DefinableGradient.WorkOrderContact

/-! # Strict barriers between two definable sections -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Reserve) {V W : Set (Point C.m)} {r : ℕ} {M : ℝ}
    {e f v : Fin r → Point C.m × ℝ → ℝ} {d : Fin r → ℝ → ℝ}

/-- Theorem 3.32 (nri:tilted:order, it:work-barrier).
A positive work gain implies a strict increase on one limiting
band, so the corresponding limiting labels are strictly ordered. -/
theorem increasing_index (hw : W ∈ C.T) (hs : W ⊆ V)
    (hv : ∀ i, MapsTo (v i) (V ×ˢ univ) (Icc 0 1) ∧
      Cap.DefGraph C.S (V ×ˢ univ) (singletonCoord ∘ v i))
    (hd : ∀ i, ContinuousOn (d i) (Icc 0 1) ∧
      ContinuousOn (Function.uncurry (primitive (f i))) (C.V ×ˢ Icc 0 1) ∧
      Uniform C.T C.V (primitive (f i)) (d i))
    (hm : ∀ i, MonotoneOn (d i) (Icc 0 1))
    {g h : Point C.m → ℝ} (hg : C.S.DefScalar W g) (hh : C.S.DefScalar W h)
    {c : ℝ} (hc : 0 < c) (hgain : ∀ y ∈ W, c ≤ work f v (y, h y) - work f v (y, g y)) :
    ∃ i, ∃ a ∈ Icc 0 1, ∃ b ∈ Icc 0 1, a < b ∧ d i a < d i b ∧
      Tendsto (fun y ↦ v i (y,g y)) (along C) (𝓝 a) ∧
      Tendsto (fun y ↦ v i (y,h y)) (along C) (𝓝 b) := by
  obtain ⟨a,ha,ta,_,la⟩ := section_limit C hw hs hg hv hd
  obtain ⟨b,hb,tb,_,lb⟩ := section_limit C hw hs hh hv hd
  have := proper C
  have hs' : c ≤ (∑ i, d i (b i)) - ∑ i, d i (a i) :=
    ge_of_tendsto (((family_limit_iff C hw).mp lb).sub ((family_limit_iff C hw).mp la))
      ⟨W,hw,fun y hy ↦ hgain y hy⟩
  have hi : ∃ i, d i (a i) < d i (b i) := by
    by_contra! he
    exact (sub_pos.mp (hc.trans_le hs')).not_ge (Finset.sum_le_sum fun i _ ↦ he i)
  obtain ⟨i,hi⟩ := hi
  have hlt : a i < b i :=
    lt_of_not_ge (fun h ↦ hi.not_ge (hm i (hb i) (ha i) h))
  exact ⟨i,a i,ha i,b i,hb i,hlt,hi,ta i,tb i⟩

/-- Theorem 3.32 (nri:tilted:order, eq:work-barrier).
Use the two limiting labels to place the entire closed strip
strictly between the given definable sections. -/
theorem between_sections (hw : W ∈ C.T) (hs : W ⊆ V)
    (hv : ∀ i, MapsTo (v i) (V ×ˢ univ) (Icc 0 1) ∧
      Cap.DefGraph C.S (V ×ˢ univ) (singletonCoord ∘ v i))
    (hd : ∀ i, ContinuousOn (d i) (Icc 0 1) ∧
      ContinuousOn (Function.uncurry (primitive (f i))) (C.V ×ˢ Icc 0 1) ∧
      Uniform C.T C.V (primitive (f i)) (d i))
    (hm : ∀ i, MonotoneOn (d i) (Icc 0 1))
    (hcut : ∀ i, ∀ y ∈ V, ∀ E : ℝ, ∀ t ∈ Ioo (0 : ℝ) 1,
      (v i (y, E) < t ↔ E < e i (y, t)) ∧ (t < v i (y, E) ↔ e i (y, t) < E))
    (hcontact : ∀ i, ∀ s ∈ Icc 0 1, ∀ t ∈ Icc 0 1, s < t → d i s < d i t →
    ∃ l ∈ Ioo s t, ∃ h ∈ Ioo s t, ∃ W ∈ C.T, l < h ∧ W ⊆ V ∧
      ∀ z ∈ C.visits W, ∀ v ∈ Icc l h, C.H z = e i (z.1, v) →
        contact C.toComparison (e i) z v ≤ -‖C.Astar (z.1, e i (z.1, v))‖ ^ 2 / 4 ∧
          -‖C.Astar (z.1, e i (z.1, v))‖ ^ 2 / 4 < 0)
    {g h : Point C.m → ℝ} (hg : C.S.DefScalar W g) (hh : C.S.DefScalar W h)
    {c : ℝ} (hc : 0 < c) (hgain : ∀ y ∈ W, c ≤ work f v (y, h y) - work f v (y, g y)) :
    ∃ i, ∃ a ∈ Ioo (0 : ℝ) 1, ∃ b ∈ Ioo (0 : ℝ) 1, ∃ A ∈ C.T, a < b ∧ A ⊆ W ∧
      (∀ y ∈ A, ∀ t ∈ Icc a b, e i (y, t) ∈ Ioo (g y) (h y)) ∧
      ∀ z ∈ C.visits A, ∀ t ∈ Icc a b, C.H z = e i (z.1, t) →
        contact C.toComparison (e i) z t ≤ -‖C.Astar (z.1, e i (z.1, t))‖ ^ 2 / 4 ∧
          -‖C.Astar (z.1, e i (z.1, t))‖ ^ 2 / 4 < 0 := by
  obtain ⟨i,x,hx,y,hy,hxy,hdxy,tx,ty⟩ := increasing_index C hw hs hv hd hm hg hh hc hgain
  obtain ⟨a,ha,b,hb,B,hB,hab,_,hstrip⟩ := hcontact i x hx y hy hxy hdxy
  obtain ⟨D,hD,hd⟩ := tx.eventually (gt_mem_nhds ha.1)
  obtain ⟨F,hF,hf⟩ := ty.eventually (lt_mem_nhds hb.2)
  have hA := C.family.inter_mem hw (C.family.inter_mem hB (C.family.inter_mem hD hF))
  have ha' : 0 < a := hx.1.trans_lt ha.1
  have hb' : b < 1 := hb.2.trans_le hy.2
  refine ⟨i,a,⟨ha',hab.trans hb'⟩,b,⟨ha'.trans hab,hb'⟩,_,hA,hab,inter_subset_left,?_,?_⟩
  · intro z hz t ht
    have hcuts := hcut i z (hs hz.1)
    have h₁ : v i (z,g z) < a := hd hz.2.2.1
    have h₂ : b < v i (z,h z) := hf hz.2.2.2
    have hi := Icc_subset_Ioo ha' hb' ht
    exact ⟨(hcuts _ _ hi).1.mp (h₁.trans_le ht.1),(hcuts _ _ hi).2.mp (ht.2.trans_lt h₂)⟩
  · exact fun z hz ↦ hstrip z (visit_mono C hB (A := W ∩ (B ∩ (D ∩ F))) (fun _ h ↦ h.2.1) hz)

#print axioms increasing_index
#print axioms between_sections

end DefinableGradient.Levels.WorkOrder
