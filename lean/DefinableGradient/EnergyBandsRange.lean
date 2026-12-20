module

public import DefinableGradient.EnergyBandsIncreasing

/-! # Limits, monotonicity and bijectivity of the signed coordinate -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.EnergyBands
open Matrix OMinimal Formula Minimum NormalChart BandCells

variable (C : Profile) {V : Set (Point C.m)} {a c : Point C.m → ℝ}
  {l u : Point C.m → Point C.k} {ε : Point C.k} {B : Set (Point C.m × ℝ)}

/-- Lemma 3.25 (lem:bands). Mean value theorem for strict increase,
then the intermediate value theorem with the two one-sided limits.
No continuity at an excluded endpoint is assumed. -/
theorem interval_range {a c L : ℝ} {g : ℝ → ℝ} (ha : a < c)
    (hc : ContinuousOn g (Ioo a c)) (hd : ∀ x ∈ Ioo a c, 0 < deriv g x)
    (hl : Tendsto g (𝓝[>] a) (𝓝 0)) (hu : Tendsto g (𝓝[<] c) (𝓝 L)) :
    0 < L ∧ StrictMonoOn g (Ioo a c) ∧ BijOn g (Ioo a c) (Ioo 0 L) := by
  have hmono := strictMonoOn_of_deriv_pos (convex_Ioo a c) hc
    (fun x hx ↦ hd x (interior_subset hx))
  have hmap : MapsTo g (Ioo a c) (Ioo 0 L) := by
    intro x hx
    obtain ⟨u,hau,hux⟩ := exists_between hx.1
    obtain ⟨v,hxv,hvc⟩ := exists_between hx.2
    have hu' : u ∈ Ioo a c := ⟨hau,hux.trans hx.2⟩
    have hv' : v ∈ Ioo a c := ⟨hx.1.trans hxv,hvc⟩
    constructor
    · refine lt_of_le_of_lt (le_of_tendsto hl ?_) (hmono hu' hx hux)
      filter_upwards [Ioo_mem_nhdsGT hau] with t ht
      exact (hmono ⟨ht.1,ht.2.trans hu'.2⟩ hu' ht.2).le
    · refine lt_of_lt_of_le (hmono hx hv' hxv) (ge_of_tendsto hu ?_)
      filter_upwards [Ioo_mem_nhdsLT hvc] with t ht
      exact (hmono hv' ⟨hv'.1.trans ht.1,ht.2⟩ ht.1).le
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr ha
  exact ⟨(hmap hx).1.trans (hmap hx).2,hmono,hmap,hmono.injOn,
    isPreconnected_Ioo.intermediate_value_Ioo
      (le_principal_iff.mpr (Ioo_mem_nhdsGT ha))
      (le_principal_iff.mpr (Ioo_mem_nhdsLT ha)) hc hl hu⟩

/-- Lemma 3.25 (lem:bands). Both traces lie in K by compactness.
Apply the open-interval argument to the signed height g. -/
theorem height_range (he : ∀ i, IsSign (ε i)) {y : Point C.m}
    (ha : a y < c y)
    (hm : ∀ E ∈ Ioo (a y) (c y), (y, E) ∈ C.E)
    (hc : ContinuousOn (fun E ↦ height C ε l (y, E)) (Ioo (a y) (c y)))
    (hd : ∀ E ∈ Ioo (a y) (c y), 0 < deriv (fun t ↦ height C ε l (y, t)) E)
    (hl : Tendsto (fun t ↦ ‖C.σ (y, t) - l y‖) (𝓝[>] (a y)) (𝓝 0))
    (hu : Tendsto (fun t ↦ ‖C.σ (y, t) - u y‖) (𝓝[<] (c y)) (𝓝 0)) :
    let g := fun t ↦ height C ε l (y, t)
    let L := span C ε l u y
    l y ∈ C.K ∧ u y ∈ C.K ∧ 0 < L ∧ L ≤ C.k.val * Metric.diam C.K ∧
      StrictMonoOn g (Ioo (a y) (c y)) ∧ BijOn g (Ioo (a y) (c y)) (Ioo 0 L) := by
  have hlow := tendsto_iff_norm_sub_tendsto_zero.mpr hl
  have hhigh := tendsto_iff_norm_sub_tendsto_zero.mpr hu
  have hmem := fun x hx ↦ C.definitions.2.2.2.1 (hm x hx)
  have hlK := C.compact.2.1.isClosed.mem_of_tendsto hlow
    (Filter.Eventually.mono (Ioo_mem_nhdsGT ha) hmem)
  have huK := C.compact.2.1.isClosed.mem_of_tendsto hhigh
    (Filter.Eventually.mono (Ioo_mem_nhdsLT ha) hmem)
  have ht : Tendsto (fun t ↦ height C ε l (y,t)) (𝓝[>] (a y)) (𝓝 0) := by
    simpa only [height,sub_self,inner_zero_right] using
      (tendsto_const_nhds (x := ε)).inner (𝕜 := ℝ) (hlow.sub_const (l y))
  have ht' : Tendsto (fun t ↦ height C ε l (y,t)) (𝓝[<] (c y)) (𝓝 (span C ε l u y)) :=
    (tendsto_const_nhds (x := ε)).inner (𝕜 := ℝ) (hhigh.sub_const (l y))
  obtain ⟨hpos,hg⟩ := interval_range ha hc hd ht ht'
  exact ⟨hlK,huK,hpos,span_bound C he hlK huK,hg⟩

#print axioms interval_range
#print axioms height_range

end DefinableGradient.Levels.EnergyBands
