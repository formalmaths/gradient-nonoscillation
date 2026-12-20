module

public import DefinableGradient.WorkOrderRanges
public import DefinableGradient.StrictBarrierOriginal

/-! # Uniform primitive limits and simultaneous integral rows -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Reserve) {M : ℝ} {r : ℕ} {V Z : Set (Point C.m)}
    {f : Fin r → Point C.m × ℝ → ℝ}

/-- Theorem 3.32 (nri:tilted:order, eq:work-uniform-limit).
Pass the primitive increment bound to d by the triangle inequality. -/
theorem limit_increments {g : Point C.m × ℝ → ℝ} {d : ℝ → ℝ}
    (hm : MonotoneOn d (Icc 0 1)) (hc : ContinuousOn d (Icc 0 1))
    (hp : ContinuousOn (Function.uncurry (primitive g)) (C.V ×ˢ Icc 0 1))
    (hu : Uniform C.T C.V (primitive g) d)
    (hi : ∀ y ∈ C.V, ∀ s ∈ Icc 0 1, ∀ t ∈ Icc 0 1, s ≤ t →
      primitive g y t - primitive g y s ∈ Icc 0 (M * (t - s))) :
    ∀ s ∈ Icc 0 1, ∀ t ∈ Icc 0 1, s ≤ t → d t - d s ∈ Icc 0 (M * (t - s)) := by
  intro s hs t ht hst
  refine ⟨sub_nonneg.mpr (hm hs ht hst),?_⟩
  by_contra! h
  have he : 0 < (d t - d s - M * (t - s))/3 := by linarith
  obtain ⟨A,ha,hsu,hA⟩ := StrictBarrier.evaluation C hc hp hu he
  obtain ⟨y,hy⟩ := C.family.member_nonempty ha
  linarith [(hi y (hsu hy) s hs t ht hst).2,abs_le.mp (hA y hy s hs),abs_le.mp (hA y hy t ht)]

/-- Theorem 3.32 (nri:tilted:order, eq:work-uniform-limit and
eq:work-kernel-rows). Apply 3.29 to every band, retaining d on
the closed interval and taking a common open member inside Z. -/
theorem primitive_rows (hM : 1 ≤ M) (hz : Z ∈ C.T)
    (hf : ∀ i, Density C.S C.V M (f i)) :
    ∃ d : Fin r → ℝ → ℝ,
    (∀ i, MonotoneOn (d i) (Icc 0 1) ∧ ContinuousOn (d i) (Icc 0 1) ∧
      MapsTo (d i) (Icc 0 1) (Icc 0 M) ∧
      ContinuousOn (Function.uncurry (primitive (f i))) (C.V ×ˢ Icc 0 1) ∧
      (∀ y ∈ C.V, ∀ s ∈ Icc 0 1, ∀ t ∈ Icc 0 1, s ≤ t →
        primitive (f i) y t - primitive (f i) y s ∈ Icc 0 (M * (t - s))) ∧
      Uniform C.T C.V (primitive (f i)) (d i) ∧
      ∀ s ∈ Icc 0 1, ∀ t ∈ Icc 0 1, s ≤ t → d i t - d i s ∈ Icc 0 (M * (t - s))) ∧
    ∃ V ∈ C.T, IsOpen V ∧ V ⊆ Z ∧ ∃ (p : Fin r → ℕ+) (L : Fin r → ℝ)
      (g : ∀ i, Point C.m → Point (p i)),
    ∀ i, 1 ≤ L i ∧ (Bornology.IsBounded (g i '' V) ∧ C.S.DefMap V (g i) ∧
      ContDiffOn ℝ 2 (g i) V) ∧
      ∀ y ∈ V, ∀ c, IntervalIntegrable (fun v ↦ |fderiv ℝ (fun x ↦ f i (x, v)) y c|) volume 0 1 ∧
        (∫ v in (0 : ℝ)..1, |fderiv ℝ (fun x ↦ f i (x, v)) y c|) ≤
          L i * ‖fderiv ℝ (g i) y c‖ := by
  have h (i : Fin r) := work_primitive_original C.S C.m M hM C.U C.T C.family C.V
    C.mem.1 C.mem.2 (f i) (hf i) (Function.uncurry (primitive (f i))) (fun _ _ _ _ ↦ rfl)
  choose A ha hA using h
  choose p L hL using fun i ↦ (hA i).2.2
  choose g hg using fun i ↦ (hL i).2
  choose d hd using fun i ↦ (hg i).2.2.2
  refine ⟨d,fun i ↦ ?_,?_⟩
  · obtain ⟨hm,hc,hr,hp,hi,hu,_⟩ := hd i
    exact ⟨hm,hc,hr,hp,hi,hu,limit_increments C hm hc hp hu hi⟩
  · obtain ⟨V,hV,hvo,hv,hi⟩ := common C.toComparison (C.family.interior_mem hz)
      isOpen_interior ha
    have hvz := hv.trans interior_subset
    refine ⟨V,hV,hvo,hvz,p,L,g,fun i ↦ ?_⟩
    obtain ⟨hc,hb,hdef,_⟩ := hg i
    exact ⟨(hL i).1,⟨hb.subset (image_mono (hi i)),C.S.defMap_subset C.m.pos (p i).pos hdef
      (C.family.members _ hV).2 (hi i),hc.mono (hi i)⟩,
      fun y hy ↦ (hd i).2.2.2.2.2.2.1 y (hi i hy)⟩

#print axioms limit_increments
#print axioms primitive_rows

end DefinableGradient.Levels.WorkOrder
