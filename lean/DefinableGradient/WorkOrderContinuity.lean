module

public import DefinableGradient.WorkOrderLabels

/-! # Continuity of the extended inverse and regularity on its active band -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable {m : ℕ} {V : Set (Point m)} {α β : Point m → ℝ}
    {e : Point m × ℝ → ℝ} {y : Point m} {v E : ℝ}

/-- Theorem 3.32 (nri:tilted:order, eq:work-cuts).
Continuity on the entire cylinder by the open rays, also at
the two ends of each band and off the energy levels. -/
theorem label_continuous (he : ContinuousOn e (V ×ˢ Ioo 0 1))
    (hb : ∀ y ∈ V, StrictMonoOn (fun t ↦ e (y, t)) (Ioo 0 1) ∧
      BijOn (fun t ↦ e (y, t)) (Ioo 0 1) (Ioo (α y) (β y))) :
    ContinuousOn (label α β e) (V ×ˢ univ) := by
  rintro ⟨y,E⟩ hz
  let T := V ×ˢ (univ : Set ℝ)
  have hloc (t) (ht : t ∈ Ioo (0 : ℝ) 1) :
      ContinuousWithinAt (fun z ↦ e (z.1,t)) T (y,E) :=
    (he.comp (show ContinuousOn (fun z : Point m × ℝ ↦ (z.1,t)) T from
      continuousOn_fst.prodMk continuousOn_const) (fun _ h ↦ ⟨h.1,ht⟩)) _ hz
  have hE : ContinuousWithinAt Prod.snd T (y,E) := continuous_snd.continuousWithinAt
  have hr := (label_active (hb y hz.1).2 E).1
  apply tendsto_order.mpr
  constructor
  · intro t ht
    by_cases h : t < 0
    · filter_upwards [self_mem_nhdsWithin] with z hZ
      exact h.trans_le (label_active (hb z.1 hZ.1).2 z.2).1.1
    obtain ⟨v,hv,hv'⟩ := exists_between ht
    have hi : v ∈ Ioo (0 : ℝ) 1 := ⟨(le_of_not_gt h).trans_lt hv,hv'.trans_le hr.2⟩
    have hlt := ((cuts (hb y hz.1).1 (hb y hz.1).2 E hi).2.mp hv')
    filter_upwards [self_mem_nhdsWithin,
      Tendsto.eventually_lt (hloc v hi) hE hlt] with z hZ he'
    exact hv.trans ((cuts (hb z.1 hZ.1).1 (hb z.1 hZ.1).2 z.2 hi).2.mpr he')
  · intro t ht
    by_cases h : 1 < t
    · filter_upwards [self_mem_nhdsWithin] with z hZ
      exact (label_active (hb z.1 hZ.1).2 z.2).1.2.trans_lt h
    obtain ⟨v,hv,hv'⟩ := exists_between ht
    have hi : v ∈ Ioo (0 : ℝ) 1 := ⟨hr.1.trans_lt hv,hv'.trans_le (le_of_not_gt h)⟩
    have hlt := ((cuts (hb y hz.1).1 (hb y hz.1).2 E hi).1.mp hv)
    filter_upwards [self_mem_nhdsWithin,
      Tendsto.eventually_lt hE (hloc v hi) hlt] with z hZ he'
    exact ((cuts (hb z.1 hZ.1).1 (hb z.1 hZ.1).2 z.2 hi).1.mpr he').trans hv'

/-- Theorem 3.32 (nri:tilted:order, eq:work-inverse).
On the active band use the implicit function theorem on
e(y,t)−E, with strictly positive last derivative. -/
theorem label_regular (ho : IsOpen V)
    (ha : ContinuousOn α V) (hc : ContinuousOn β V)
    (he : ContDiffOn ℝ 2 e (V ×ˢ Ioo 0 1))
    (hb : ∀ y ∈ V, StrictMonoOn (fun t ↦ e (y, t)) (Ioo 0 1) ∧
      BijOn (fun t ↦ e (y, t)) (Ioo 0 1) (Ioo (α y) (β y)))
    (hp : ∀ y ∈ V, ∀ t ∈ Ioo 0 1, 0 < deriv (fun v ↦ e (y, v)) t) :
    let B := {z : Point m × ℝ | z.1 ∈ V ∧ z.2 ∈ Ioo (α z.1) (β z.1)}
    IsOpen B ∧ ContDiffOn ℝ 2 (label α β e) B := by
  intro B
  have hB : IsOpen B := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hl := (ha.continuousAt (ho.mem_nhds hz.1)).comp (x := z) continuousAt_fst
    have hr := (hc.continuousAt (ho.mem_nhds hz.1)).comp (x := z) continuousAt_fst
    filter_upwards [continuousAt_fst (ho.mem_nhds hz.1),
      Tendsto.eventually_lt hl continuousAt_snd hz.2.1,
      Tendsto.eventually_lt continuousAt_snd hr hz.2.2] with w hw h₁ h₂
    exact ⟨hw,h₁,h₂⟩
  have hm (z) (hz : z ∈ B) := (label_active (hb z.1 hz.1).2 z.2).2.1.mpr hz.2
  refine ⟨hB,EnergyBands.implicit_height (L := fun _ ↦ 1) (ho.prod isOpen_Ioo)
    hB he contDiffOn_const (fun z hz ↦ ⟨hz.1,hm z hz⟩) ?_ (fun z hz ↦ hp _ hz.1 _ (hm z hz))⟩
  intro z hz t ht
  rw [mul_one]
  have h := (label_active (hb z.1 hz.1).2 z.2).2.2 hz.2
  exact ⟨fun h' ↦ (hb z.1 hz.1).2.injOn ht.2 (hm z hz) (h'.trans h.symm),
    fun h' ↦ h' ▸ h⟩

#print axioms label_continuous
#print axioms label_regular

end DefinableGradient.Levels.WorkOrder
