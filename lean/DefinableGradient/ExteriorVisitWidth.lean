module

public import DefinableGradient.ExteriorVisitChart

/-! # The restricted normal chart as a cleared width -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.WidthVisits
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits

variable (C : Data) {a : Point C.m → ℝ} {W O : Set (Point C.m)}
    {K : ℝ} {u : ℝ → Point C.k}

/-- Lemma 4.2 (lem:exterior-visits). Restrict Setting 2.50 to the
open base from eq:exterior-smooth. Keep the same normal coordinates
and restrict the visit domain, without changing the time filter. -/
def normal (hm : 1 ≤ C.m) (hW : W ∈ C.baseFamily) (ho : IsOpen W) : Normal := by
  let D := C.𝓙 ∩ C.B ⁻¹' W
  have hD : D ∈ C.𝓓 := hW.2.2
  have hs : D ⊆ C.𝓙 := inter_subset_left
  have sub : C.Φ '' tube C W ⊆ C.V := by
    rintro _ ⟨z,hz,rfl⟩
    exact C.chart.2.2.1 hz.1
  have inv : MapsTo C.invΦ (C.Φ '' tube C W) (tube C W) := by
    rintro _ ⟨z,hz,rfl⟩
    rw [C.chart.2.2.2.2.1 hz.1]
    exact hz
  refine { C.toNormal with
    U := W
    base := ⟨ho,hW.2.1⟩
    graph := ⟨C.graph.1.mono hW.1,C.S.defMap_subset hm C.k.pos C.graph.2.1 hW.2.1 hW.1,
      C.graph.2.2.choose,C.graph.2.2.choose_spec.mono hW.1⟩
    frame := ⟨C.frame.1.mono hW.1,C.S.defMap_subset hm
      (Nat.mul_pos (dim C.m C.k).pos C.k.pos) C.frame.2 hW.2.1 hW.1⟩
    position := ⟨C.position.1.mono_left hW.1,fun _ h ↦ C.position.2 _ (hW.1 h)⟩
    metric := fun _ h ↦ C.metric _ (hW.1 h)
    normalFrame := fun _ h ↦ C.normalFrame _ (hW.1 h)
    T := tube C W
    tube := tube_data C hm hW ho
    V := C.Φ '' tube C W
    openV := (visits C ho).1
    chart := ⟨C.chart.1.mono inter_subset_left,C.chart.2.1.mono sub,
      fun _ h ↦ mem_image_of_mem _ h,inv,fun _ h ↦ C.chart.2.2.2.2.1 h.1,
      fun _ h ↦ C.chart.2.2.2.2.2 (sub h)⟩
    expression := fun _ h ↦ C.expression _ h.1
    𝓙 := D
    visits := ⟨hD,(visits C ho).2⟩
    coords := fun t h ↦ ⟨⟨(C.coords _ h.1).1,h.2,trivial⟩,(C.coords _ h.1).2⟩
    complete := ?_
    clearance := ?_
    vanishing := ?_
    radii := ⟨C.radii.1.mono hs,C.radii.2.1.mono hs,fun t h ↦ C.radii.2.2 t h.1⟩
    direction := fun _ h ↦ C.direction _ ⟨h.1.1,h.2⟩ }
  · intro E he
    have hn : C.J \ (C.𝓙 ∩ C.B ⁻¹' E) ⊆ C.J \ (D ∩ C.B ⁻¹' E) :=
      fun _ h ↦ ⟨h.1,fun h' ↦ h.2 ⟨hs h'.1,h'.2⟩⟩
    obtain ⟨hc,hd⟩ := C.complete E he
    refine ⟨hc.imp (fun h ↦ ?_) (fun h ↦ C.time.upward h hn sdiff_subset),
      fun h ↦ C.time.upward (hd h) hn sdiff_subset⟩
    exact C.time.upward (C.time.inter hD h) (fun _ ht ↦ ⟨ht.1,ht.2.2⟩)
      (fun _ ht ↦ C.time.domain hD ht.1)
  · intro E he ε hε
    exact C.time.upward (C.time.inter hD (C.clearance E he ε hε))
      (fun _ ht ↦ ⟨ht.1,ht.2.2⟩) (fun _ ht ↦ C.time.domain hD ht.1)
  · intro ε hε
    exact C.time.upward (C.time.inter hD (C.vanishing ε hε))
      (fun _ ht ↦ ⟨ht.1,ht.2.2⟩) (fun _ ht ↦ C.time.domain hD ht.1)

/-- Lemma 4.2 (lem:exterior-visits, eq:exterior-smooth), the cleared width of Setting 3.7. -/
def width (ha : a ∈ C.accessed) (hm : 1 ≤ C.m)
    (hW : W ∈ C.baseFamily) (ho : IsOpen W)
    (hc : ContDiffOn ℝ 3 a W)
    (hcol : ∀ y ∈ W, ∀ v : Point C.k, ‖v‖ < C.η * Metric.infDist y Wᶜ → (y,v) ∈ tube C W) :
    Width := by
  have hlim := (access C ha).2.1
  have hclear := (access C ha).2.2
  have h0 : (0 : Point C.m) ∈ Wᶜ := fun h ↦ C.originAvoidance hm (hW.1 h)
  refine { toNormal := normal C hm hW ho
           positiveDim := hm
           avoidsOrigin := h0
           origin := ?_
           smoothH := (C.smoothH.mono hW.1).of_le (by norm_num)
           smoothN := (C.smoothN.mono hW.1).of_le (by norm_num)
           smoothM := (C.smoothM.mono hW.1).of_le (by norm_num)
           δ := fun y ↦ Metric.infDist y Wᶜ
           η := C.η
           collar := ⟨fun _ h ↦ ⟨(ho.isClosed_compl.notMem_iff_infDist_pos ⟨0,h0⟩).mp
             (notMem_compl_iff.mpr h),rfl⟩,C.bounds.2,hcol⟩
           a := a
           width := ⟨hc,fun _ h ↦ ha.1.1 _ (hW.1 h),
             C.S.defMap_subset hm one_pos ha.1.2 hW.2.1 hW.1⟩
           small := ?_
           cleared := ?_ }
  · intro ε hε
    exact C.time.upward (C.time.inter hW.2.2 (C.limit ε hε))
      (fun _ ht ↦ ⟨ht.1,ht.2.2⟩) (fun _ ht ↦ C.time.domain hW.2.2 ht.1)
  · intro ε hε
    exact C.time.upward (C.time.inter hW.2.2 (hlim ε hε))
      (fun _ ht ↦ ⟨ht.1,ht.2.2⟩) (fun _ ht ↦ C.time.domain hW.2.2 ht.1)
  · intro E he ε hε
    exact C.time.upward (C.time.inter hW.2.2 (hclear E he ε hε))
      (fun _ ht ↦ ⟨ht.1,ht.2.2⟩) (fun _ ht ↦ C.time.domain hW.2.2 ht.1)

#print axioms normal
#print axioms width

end DefinableGradient.Excursions.WidthVisits
