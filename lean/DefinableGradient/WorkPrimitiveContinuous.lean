module

public import DefinableGradient.WorkPrimitiveIncrements

/-! # Continuity with both base and upper limit moving -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkPrimitive
open Matrix OMinimal Formula Minimum NormalChart

variable {S : OMinimal} {m : ℕ} {V : Set (Point m)} {M : ℝ}
  {f D : Point m × ℝ → ℝ}

/-- Lemma 3.29(i) (lem:work-primitive, it:primitive-cont), write the
moving upper limit as a cutoff on the fixed open unit interval. -/
theorem cutoff (f : Point m × ℝ → ℝ) (y : Point m) {t} (ht : t ∈ Icc (0 : ℝ) 1) :
    primitive f y t =
      ∫ v in Ioo (0 : ℝ) 1, (Iio t).indicator (fun r ↦ f (y,r)) v := by
  have he : Iio t ∩ Ioo (0 : ℝ) 1 = Ioo 0 t := by
    ext v
    exact ⟨fun h ↦ ⟨h.2.1,h.1⟩,fun h ↦ ⟨h.2,h.1,h.2.trans_le ht.2⟩⟩
  rw [primitive,intervalIntegral.integral_of_le ht.1,integral_Ioc_eq_integral_Ioo,
    integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,he]

/-- Lemma 3.29(i) (lem:work-primitive, it:primitive-cont), dominated
convergence at each (y,t), omitting only the null singleton v = t. -/
theorem continuous (hM : 1 ≤ M) (hf : Density S V M f)
    (hD : ∀ y ∈ V, ∀ t ∈ Icc 0 1, D (y, t) = primitive f y t) :
    ContinuousOn D (V ×ˢ Icc 0 1) := by
  let A := V ×ˢ Icc (0 : ℝ) 1
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  let g := fun x : Point m × ℝ ↦ (Iio x.2).indicator (fun r ↦ f (x.1,r))
  have hi : Integrable (fun _ : ℝ ↦ M) μ :=
    show IntegrableOn _ _ _ from integrableOn_const (by simp)
  have hg : ContinuousOn (fun x ↦ ∫ r, g x r ∂μ) A := by
    intro x hx
    refine continuousWithinAt_of_dominated (F := g) ?_ ?_ hi ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact (integrable hf hz.1).aestronglyMeasurable.indicator measurableSet_Iio
    · filter_upwards [self_mem_nhdsWithin] with z hz
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      have hu := hf.2.1 (show (z.1,v) ∈ V ×ˢ Ioo 0 1 from ⟨hz.1,hv⟩)
      dsimp only [g]
      by_cases h : v ∈ Iio z.2
      · rw [indicator_of_mem h,Real.norm_of_nonneg hu.1.le]
        exact hu.2
      · rw [indicator_of_notMem h,norm_zero]
        exact zero_le_one.trans hM
    · have hne : ∀ᵐ v ∂μ, v ≠ x.2 := compl_mem_ae_iff.mpr (measure_singleton _)
      filter_upwards [ae_restrict_mem measurableSet_Ioo,hne] with v hv hn
      rcases hn.lt_or_gt with h | h
      · have hc : ContinuousOn (fun z ↦ f (z.1,v)) A :=
          hf.1.continuousOn.comp (continuousOn_fst.prodMk continuousOn_const)
            (fun _ hz ↦ ⟨hz.1,hv⟩)
        apply (hc x hx).congr_of_eventuallyEq _ (indicator_of_mem h _)
        filter_upwards [mem_nhdsWithin_of_mem_nhds
          (continuous_snd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds h))] with z hz
        exact indicator_of_mem (show v ∈ Iio z.2 from hz) _
      · have hz : ContinuousWithinAt (fun _ : Point m × ℝ ↦ (0 : ℝ)) A x :=
          continuousWithinAt_const
        refine hz.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [mem_nhdsWithin_of_mem_nhds
            (continuous_snd.continuousAt.preimage_mem_nhds (Iio_mem_nhds h))] with z hz
          exact indicator_of_notMem (show v ∉ Iio z.2 from not_lt.mpr (le_of_lt hz)) _
        · exact indicator_of_notMem (show v ∉ Iio x.2 from not_lt.mpr h.le) _
  apply hg.congr
  intro z hz
  exact (hD _ hz.1 _ hz.2).trans (cutoff _ _ hz.2)

#print axioms cutoff
#print axioms continuous

end DefinableGradient.Levels.WorkPrimitive
