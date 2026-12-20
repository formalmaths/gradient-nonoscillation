module

public import DefinableGradient.ReturnExclusionEndProjections

/-! # The open band image and the two endpoint positions -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion.End
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

variable {m k l n : ℕ}
local notation "δ" => (1 + (k + (m + k)))

variable (D : CapData)
local notation "μ" => (D.C.m + 1)
local notation "κ" => D.C.k.val

/-- Proposition 6.8 (prop:return, eq:return-band-image).
Use the mean value theorem for strict increase. The intermediate value
theorem with the two endpoint limits gives the whole open interval. -/
theorem labels {O : Set (Point μ)} {F : Point μ × ℝ → ℝ} {y : Point μ}
    (hy : y ∈ O) (E : ℝ → Point μ → ℝ)
    (hd : ∀ s ∈ Ioo 0 D.radius, 0 < deriv (fun t ↦ F (y, t)) s)
    (he : ∀ s ∈ Ioo 0 D.radius, F (y, s) ∈ D.energies D.cap y)
    (hl : ∀ r ∈ ({0, D.radius} : Set ℝ),
      Tendsto F (𝓝[O ×ˢ Ioo 0 D.radius] (y, r)) (𝓝 (E r y))) :
    let I := Ioo (E 0 y) (E D.radius y)
    E 0 y < E D.radius y ∧ StrictMonoOn (fun s ↦ F (y, s)) (Ioo 0 D.radius) ∧
    BijOn (fun s ↦ F (y, s)) (Ioo 0 D.radius) I ∧ I ⊆ D.energies D.cap y := by
  intro I
  let g := fun s ↦ F (y, s)
  have ht (r) (hr : r ∈ ({0, D.radius} : Set ℝ)) :
      Tendsto g (𝓝[Ioo 0 D.radius] r) (𝓝 (E r y)) := by
    apply (hl r hr).comp (f := fun t ↦ (y,t))
    exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds,
      Eventually.mono self_mem_nhdsWithin fun _ h ↦ ⟨hy,h⟩⟩
  have hl' := ht 0 (by simp)
  have hu' := ht D.radius (by simp)
  rw [nhdsWithin_Ioo_eq_nhdsGT D.size.1] at hl'
  rw [nhdsWithin_Ioo_eq_nhdsLT D.size.1] at hu'
  have hc : ContinuousOn g (Ioo 0 D.radius) :=
    fun s hs ↦ (differentiableAt_of_deriv_ne_zero (hd s hs).ne').continuousAt.continuousWithinAt
  have hm := strictMonoOn_of_deriv_pos (convex_Ioo 0 D.radius) hc
    (fun s hs ↦ hd s (interior_subset hs))
  have hmap : MapsTo g (Ioo 0 D.radius) I := by
    intro s hs
    obtain ⟨u,hu,hu'₀⟩ := exists_between hs.1
    obtain ⟨v,hv,hv'⟩ := exists_between hs.2
    have ha : u ∈ Ioo 0 D.radius := ⟨hu,hu'₀.trans hs.2⟩
    have hb : v ∈ Ioo 0 D.radius := ⟨hs.1.trans hv,hv'⟩
    constructor
    · refine lt_of_le_of_lt (le_of_tendsto hl' ?_) (hm ha hs hu'₀)
      filter_upwards [Ioo_mem_nhdsGT hu] with t ht
      exact (hm ⟨ht.1,ht.2.trans ha.2⟩ ha ht.2).le
    · refine lt_of_lt_of_le (hm hs hb hv) (ge_of_tendsto hu' ?_)
      filter_upwards [Ioo_mem_nhdsLT hv'] with t ht
      exact (hm hb ⟨hb.1.trans ht.1,ht.2⟩ ht.1).le
  have hon : SurjOn g (Ioo 0 D.radius) I := isPreconnected_Ioo.intermediate_value_Ioo
    (le_principal_iff.mpr (Ioo_mem_nhdsGT D.size.1))
    (le_principal_iff.mpr (Ioo_mem_nhdsLT D.size.1)) hc hl' hu'
  obtain ⟨s,hs⟩ := nonempty_Ioo.mpr D.size.1
  refine ⟨(hmap hs).1.trans (hmap hs).2,hm,⟨hmap,hm.injOn,hon⟩,?_⟩
  intro t ht
  obtain ⟨u,hu,rfl⟩ := hon ht
  exact he u hu

/-- Proposition 6.8 (prop:return, eq:return-band-positions).
The cap is closed. The norm bound of the compactified coordinates
also passes to either endpoint. -/
theorem positions {O : Set (Point μ)} {y : Point μ} {r : ℝ} (hy : y ∈ O)
    (hr : r ∈ ({0, D.radius} : Set ℝ)) {σ : Point μ × ℝ → Point κ}
    {w : Point μ × ℝ → Point (μ + κ)} {z : Point κ} {h : Point (μ + κ)}
    (hs : MapsTo σ (O ×ˢ Ioo 0 D.radius) D.cap)
    (hσ : Tendsto σ (𝓝[O ×ˢ Ioo 0 D.radius] (y, r)) (𝓝 z))
    (hw : Tendsto (fun t ↦ compactify (w t)) (𝓝[O ×ˢ Ioo 0 D.radius] (y, r)) (𝓝 h)) :
    z ∈ D.cap ∧ ‖h‖ ≤ 1 := by
  have : NeBot (𝓝[O ×ˢ Ioo 0 D.radius] (y, r)) :=
    (Cap.Endpoint.approaches (j := ⟨μ,Nat.succ_pos _⟩) (w := r) (O := O) (y := y) D.size.1
    (by simpa only [mem_insert_iff,mem_singleton_iff] using hr) hy).2
  have hc : IsClosed D.cap := (isClosed_eq continuous_norm continuous_const).inter
    (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
  refine ⟨hc.mem_of_tendsto hσ (Eventually.mono self_mem_nhdsWithin fun _ ht ↦ hs ht),?_⟩
  exact le_of_tendsto hw.norm (Eventually.of_forall fun t ↦ (compact_lt (w t)).le)

#print axioms labels
#print axioms positions

end DefinableGradient.Polar.Exclusion.End
