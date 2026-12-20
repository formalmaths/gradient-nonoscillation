module

public import DefinableGradient.CapRecoveryDistance

/-! # Finiteness of the distant labels and convergence -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar
variable (B : Band) {y : Point (B.C.m + 1)} {r : ℝ}

/-- Lemma 5.6(i) (lem:cap-limits, it:cap-label-limit). For every
fixed interior distance t the set of indices staying that far from
the endpoint is finite, by the strictly positive signed gap. -/
theorem cap_far_finite (hy : y ∈ B.O) (hr : r ∈ ({0,B.radius} : Set ℝ))
    (u : ℕ → Point (B.C.m + 1) × ℝ) (hu : ∀ i, u i ∈ B.O ×ˢ Ioo 0 B.radius)
    (hu' : Tendsto (fun i ↦ (u i).1) atTop (𝓝 y))
    (hf : Tendsto (B.F ∘ u) atTop (𝓝 (B.E r y))) (t : ℝ) (ht : t ∈ Ioo 0 B.radius) :
    {i | t ≤ |(u i).2 - r|}.Finite := by
  let ε := 1 - 2*r/B.radius
  let v := r + ε*t
  obtain ⟨s,hs,hd⟩ : ∃ s ∈ Ioo 0 B.radius, t ≤ |s - r| := by
    rcases mem_insert_iff.mp hr with he|he
    · exact ⟨t,ht,by rw [he,sub_zero,abs_of_pos ht.1]⟩
    · have h := mem_singleton_iff.mp he
      exact ⟨B.radius - t,⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩,by
        rw [h,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos ht.1]⟩
  obtain ⟨hv,hp,_⟩ := cap_distance B hr hy hs ht hd
  have hE := ((B.ends r hr).1.continuousOn y hy).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hu',Eventually.of_forall fun i ↦ (hu i).1⟩)
  have hF : Tendsto (fun i ↦ B.F ((u i).1, v)) atTop (𝓝 (B.F (y, v))) :=
    (B.regular.1.continuousOn (y, v) ⟨hy,hv⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hu'.prodMk_nhds tendsto_const_nhds,Eventually.of_forall fun i ↦ ⟨(hu i).1,hv⟩⟩)
  have he := ((hf.sub hE).const_mul ε).eventually_lt ((hF.sub hE).const_mul ε)
    (by rw [sub_self,mul_zero]; exact hp)
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  refine (Set.finite_Iio N).subset fun i hi ↦ mem_Iio.mpr ?_
  apply lt_of_not_ge
  intro hge
  exact (hN i hge).not_ge (cap_distance B hr (hu i).1 (hu i).2 ht hi).2.2

/-- Lemma 5.6(i) (lem:cap-limits, it:cap-label-limit). Convert
finiteness at all interior thresholds to convergence at the endpoint. -/
theorem cap_label_limit (hy : y ∈ B.O) (hr : r ∈ ({0,B.radius} : Set ℝ))
    (u : ℕ → Point (B.C.m + 1) × ℝ) (hu : ∀ i, u i ∈ B.O ×ˢ Ioo 0 B.radius)
    (hu' : Tendsto (fun i ↦ (u i).1) atTop (𝓝 y))
    (hf : Tendsto (B.F ∘ u) atTop (𝓝 (B.E r y))) :
    Tendsto (fun i ↦ (u i).2) atTop (𝓝 r) := by
  apply Metric.tendsto_nhds.mpr
  intro d hd
  obtain ⟨t,ht,h⟩ := exists_between (lt_min hd B.size.1)
  obtain ⟨htd,htb⟩ := lt_min_iff.mp h
  have hh := cap_far_finite B hy hr u hu hu' hf t ⟨ht,htb⟩
  obtain ⟨N,hN⟩ := hh.bddAbove
  filter_upwards [eventually_gt_atTop N] with i hi
  rw [Real.dist_eq]
  exact (lt_of_not_ge (fun he ↦ hi.not_ge (hN (show i ∈ _ from he)))).trans htd

#print axioms cap_far_finite
#print axioms cap_label_limit

end DefinableGradient.Bands
