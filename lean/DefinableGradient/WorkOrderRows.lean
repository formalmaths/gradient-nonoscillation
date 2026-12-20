module

public import DefinableGradient.WorkOrderSelection
public import DefinableGradient.DiskMetricConcat

/-! # The position derivatives in the open bands -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Comparison) {V W : Set (Point C.m)} {M : ℝ} {r s : ℕ}

/-- Theorem 3.32 (nri:tilted:order, eq:work-position-rows).
Apply 3.10 with the constant weight M to one band in ℝ¹. -/
theorem position_row (hv : V ∈ C.T) (ho : IsOpen V) (hm : 1 ≤ M)
    {σ : Point C.m × ℝ → Point C.k}
    (hc : ContDiffOn ℝ 2 σ (V ×ˢ Ioo 0 1)) (hk : MapsTo σ (V ×ˢ Ioo 0 1) C.K)
    (hd : Cap.DefGraph C.S (V ×ˢ Ioo 0 1) σ)
    (hb : ∀ y ∈ V, ∀ t ∈ Ioo (0 : ℝ) 1, ‖deriv (fun u ↦ σ (y, u)) t‖ ≤ M) :
    ∃ W ∈ C.T, IsOpen W ∧ W ⊆ V ∧ ∃ (p : ℕ+) (φ : Point C.m → Point p),
      Bornology.IsBounded (φ '' W) ∧ C.S.DefMap W φ ∧ ContDiffOn ℝ 2 φ W ∧
      ∀ y ∈ W, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ c, ‖fderiv ℝ (fun x ↦ σ (x,t)) y c‖ ≤
        4 * C.m.val * Real.sqrt C.k.val * M * ‖fderiv ℝ φ y c‖ := by
  let Z := {z : Point 1 | z 0 ∈ Ioo (0 : ℝ) 1}
  let F := fun p : Point C.m × Point 1 ↦ σ (p.1,p.2 0)
  let P : Point 1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  have he (z : Point 1) : singletonCoord (z 0) = z := by
    ext i
    exact congrArg (fun j ↦ z j) (Subsingleton.elim 0 i)
  have hz : C.S.DefSet Z := (coord 0).inSet C.S (convex_Ioo _ _)
  have hz' : Bornology.IsBounded Z := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1,fun z h ↦ ?_⟩
    have hn : ‖Barrier.scalarIsometry (z 0)‖ = ‖z 0‖ := Barrier.scalarIsometry.norm_map _
    rw [show Barrier.scalarIsometry (z 0) = z from he z] at hn
    rw [hn,Real.norm_of_nonneg h.1.le]
    exact h.2.le
  have hdv := (C.family.members V hv).2
  have hdom : C.S.DefSet ((fun x ↦ concatenate x.1 x.2) '' (V ×ˢ Z)) := by
    have hn := Nat.add_pos_left C.m.pos 1
    apply iff_test (((first C.m 1).mem hn C.m.pos hdv).conj
      ((second C.m 1).mem hn (by decide) hz))
    intro x
    constructor
    · exact fun h ↦ ⟨(fstCoord _ _ x,last _ _ x),h,split_coords x⟩
    · rintro ⟨⟨y,z⟩,hx,rfl⟩
      simp only [fstCoord_concat,last_concat]
      exact hx
  have ht : DefPairMap C.S (V ×ˢ Z) (fun _ ↦ singletonCoord M) := by
    apply DiskMetric.product_graph C.m.pos
    intro n y z v hn hy hZ hV
    exact ((hy.mem hn C.m.pos hdv).conj (hZ.mem hn (by decide) hz)).conj
      (hV.eq (fun _ ↦ Formula.const M) C.S)
  have hF : DefPairMap C.S (V ×ˢ Z) F := by
    unfold DefPairMap
    convert hd using 1
    apply iff_of_eq
    apply congrArg C.S.DefSet
    ext x
    constructor
    · rintro ⟨⟨y,z⟩,h,rfl⟩
      exact ⟨(y,z 0),h,by simp only [Cap.pair,he,F]⟩
    · rintro ⟨⟨y,t⟩,h,rfl⟩
      exact ⟨(y,singletonCoord t),h,rfl⟩
  have hP : ContDiff ℝ 1 (fun p : Point C.m × Point 1 ↦ (p.1,p.2 0)) :=
    contDiff_fst.prodMk (contDiff_euclidean.mp contDiff_snd 0)
  have hcF : ContDiffOn ℝ 1 F (V ×ˢ Z) :=
    (hc.of_le (by norm_num)).comp hP.contDiffOn (fun _ h ↦ h)
  have hK : MapsTo F (V ×ˢ Z) C.K := fun ⟨y,z⟩ h ↦ hk (show (y,z 0) ∈ V ×ˢ Ioo 0 1 from h)
  have hbF (y) (hy : y ∈ V) (z) (h : z ∈ Z) :
      1 ≤ M ∧ ‖fderiv ℝ (fun w ↦ F (y,w)) z‖ ≤ M := by
    have hσ : ContDiffOn ℝ 2 (fun t ↦ σ (y,t)) (Ioo 0 1) :=
      hc.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ h ↦ ⟨hy,h⟩)
    have hh := (hσ.contDiffAt (isOpen_Ioo.mem_nhds h)).differentiableAt (by norm_num)
    have hder := (hh.hasDerivAt.hasFDerivAt.comp z (P.hasFDerivAt (x := z))).fderiv
    refine ⟨hm,ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hm) ?_⟩
    intro v
    rw [show fderiv ℝ (fun w ↦ F (y,w)) z = _ from hder]
    change ‖v 0 • deriv (fun u ↦ σ (y, u)) (z 0)‖ ≤ _
    rw [norm_smul,mul_comm]
    exact mul_le_mul (hb y hy _ h) (PiLp.norm_apply_le v 0) (norm_nonneg _) (zero_le_one.trans hm)
  obtain ⟨W,hW,hw,p,φ,hφ⟩ :=
    differential_rows_original C.S C.m 1 C.k V _ (family_on C hv ho) Z
      ⟨singletonCoord (1/2),by change (1/2 : ℝ) ∈ Ioo 0 1; norm_num⟩ hz' hz (V ×ˢ Z)
      (fun _ h ↦ ⟨h.1,mem_univ _⟩) (ho.prod (isOpen_Ioo.preimage P.continuous)) hdom
      Subset.rfl F hcF hF (C.compact.2.1.isBounded.subset hK.image_subset) (fun _ ↦ M) ht hbF
  exact ⟨W,hW.1,hw,hW.2,p,φ,hφ.1,hφ.2.1,hφ.2.2.1,
    fun y hy t h ↦ hφ.2.2.2 y hy (singletonCoord t) h⟩

/-- Theorem 3.32 (nri:tilted:order, eq:work-position-rows).
Use one open member for all positions, retaining arbitrary labels. -/
theorem position_rows (hv : V ∈ C.T) (ho : IsOpen V)
    (hm : M = 1 + C.k.val * Metric.diam C.K)
    (σ : Fin r → Point C.m × ℝ → Point C.k)
    (hc : ∀ i, ContDiffOn ℝ 2 (σ i) (V ×ˢ Ioo 0 1) ∧ MapsTo (σ i) (V ×ˢ Ioo 0 1) C.K ∧
      Cap.DefGraph C.S (V ×ˢ Ioo 0 1) (σ i))
    (hb : ∀ i, ∀ y ∈ V, ∀ t ∈ Ioo (0 : ℝ) 1, ‖deriv (fun u ↦ σ i (y, u)) t‖ ≤
      C.k.val * Metric.diam C.K) :
    ∃ W ∈ C.T, IsOpen W ∧ W ⊆ V ∧ ∃ (d : Fin r → ℕ+) (φ : ∀ i, Point C.m → Point (d i)),
      ∀ i, Bornology.IsBounded (φ i '' W) ∧ C.S.DefMap W (φ i) ∧ ContDiffOn ℝ 2 (φ i) W ∧
      ∀ y ∈ W, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ c, ‖fderiv ℝ (fun x ↦ σ i (x, t)) y c‖ ≤
        4 * C.m.val * Real.sqrt C.k.val * M * ‖fderiv ℝ (φ i) y c‖ := by
  have hm' : 1 ≤ M := hm ▸ le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) Metric.diam_nonneg)
  have h (i : Fin r) := position_row C hv ho hm' (hc i).1 (hc i).2.1 (hc i).2.2
    (fun y hy t ht ↦ (hb i y hy t ht).trans (hm ▸ le_add_of_nonneg_left zero_le_one))
  choose A ha hA using h
  choose d φ hφ using fun i ↦ (hA i).2.2
  obtain ⟨W,hW,hw,hs,hi⟩ := common C hv ho ha
  refine ⟨W,hW,hw,hs,d,φ,fun i ↦ ?_⟩
  obtain ⟨hbφ,hd,hcφ,he⟩ := hφ i
  exact ⟨hbφ.subset (image_mono (hi i)),C.S.defMap_subset C.m.pos (d i).pos hd
    (C.family.members _ hW).2 (hi i),hcφ.mono (hi i),fun y hy ↦ he y (hi i hy)⟩

#print axioms position_row
#print axioms position_rows

end DefinableGradient.Levels.WorkOrder
