module

public import DefinableGradient.ThresholdGap

/-! # Excluding ordered visits across the cut -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.Threshold
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits FrameWeighted

variable {A D H : Set ℝ} {Δ ξ : ℝ → ℝ} {s t : ℝ}

/-- Lemma 4.5 (nri:glorder:transfer, after eq:threshold-gap).
A minimizing pair spans a deep return, forcing local negativity at
its right endpoint. -/
theorem no_interval (ho : IsOpen A) (hc : ContDiffOn ℝ 1 Δ A) (hs : D ⊆ A)
    (hd : ∀ t ∈ D, Δ t = 0 → deriv Δ t < 0)
    (hξ : ContinuousOn ξ H) (hsub : ∀ v ∈ H, 0 ≤ ξ v → v ∈ D)
    (hdeep : ∀ v w : ℝ, v < w → Icc v w ⊆ H → ξ v = 0 → ξ w = 0 →
      (∀ b ∈ Icc v w, ξ b ≤ 0) → Δ v ≤ 0 → 0 ≤ Δ w → Icc v w ⊆ D)
    (hst : s < t) (hl : 0 ≤ ξ s ∧ Δ s ≤ 0) (hr : 0 ≤ ξ t ∧ 0 ≤ Δ t) :
    ¬ Icc s t ⊆ H := by
  intro hi
  have hx := hξ.mono hi
  have hk := pairs_closed ho hc hs hd hx (fun v hv ↦ hsub v (hi hv))
  have hp : (s, t) ∈ pairs ξ Δ s t :=
    ⟨⟨left_mem_Icc.mpr hst.le,hl⟩,⟨right_mem_Icc.mpr hst.le,hr⟩,hst⟩
  obtain ⟨⟨v,w⟩,hvw,hm,_⟩ := minimum_pair hk hp
  obtain ⟨_,hv,hw,hsup⟩ := gap hx hvw hm
  have hseg : Icc v w ⊆ H := (Icc_subset_Icc hvw.1.1.1 hvw.2.1.1.2).trans hi
  have hD := hdeep v w hvw.2.2 hseg hv hw (fun _ h ↦ hsup.2 (mem_image_of_mem _ h))
    hvw.1.2.2 hvw.2.1.2.2
  exact (local_sign ho hc hs hd hvw.2.2 hD hvw.1.2.2).not_ge hvw.2.1.2.2

/-- Lemma 4.5 (nri:glorder:transfer, eq:exterior-sign).
Apply the ordered recurrence of Lemma 2.29 to the two weak sign
sets. Their failures of recurrence give the opposite strict signs. -/
theorem ordered (C : Data) (hh : H ∈ C.𝓓) {B : Set ℝ}
    (hb : B ∈ C.exterior) (hs : B ⊆ A) (ha : A ⊆ C.J)
    (hn : ∀ s ∈ B, ∀ t ∈ B, s < t → Δ s ≤ 0 → 0 ≤ Δ t → ¬ Icc s t ⊆ H) :
    A ∩ Δ ⁻¹' Iio 0 ∈ C.exterior ∨ A ∩ Δ ⁻¹' Ioi 0 ∈ C.exterior := by
  let L := {v ∈ B | Δ v ≤ 0}
  let R := {v ∈ B | 0 ≤ Δ v}
  have h : C.J \ L ∈ C.𝓓 ∨ C.J \ R ∈ C.𝓓 := by
    by_contra! h
    have hmax : MaximalTimeFilter (d := dim C.m C.k) C.J C.𝓓 C.x C.A :=
      ⟨C.time,C.alternation,C.maximal⟩
    let E := fun i : Fin 2 ↦ if i = 0 then L else R
    have hJ (i) : E i ⊆ C.J := by
      unfold E
      split <;> exact fun _ ht ↦ ha (hs ht.1)
    have hrec (i) : Recurrent C.J C.𝓓 (E i) := by
      unfold E
      split
      · exact h.1
      exact h.2
    obtain ⟨I,⟨x,_,y,_,_,rfl⟩,hi,t,ht,hm⟩ :=
      ordered_visits hmax hh (by decide : 0 < 2) E hJ hrec
    have hl : t 0 ∈ L := (ht 0).2
    have hr : t 1 ∈ R := (ht 1).2
    exact hn _ hl.1 _ hr.1 (hm (by decide : (0 : Fin 2) < 1)) hl.2 hr.2
      ((Icc_subset_Icc (ht 0).1.1 (ht 1).1.2).trans hi)
  have hf := (exterior_original C).1.1
  rcases h with hl|hr
  · refine .inr (hf.upward (hf.inter hb (C.inclusion hl)) ?_ (inter_subset_left.trans ha))
    exact fun _ ht ↦ ⟨hs ht.1,lt_of_not_ge (fun h ↦ ht.2.2 ⟨ht.1,h⟩)⟩
  refine .inl (hf.upward (hf.inter hb (C.inclusion hr)) ?_ (inter_subset_left.trans ha))
  exact fun _ ht ↦ ⟨hs ht.1,lt_of_not_ge (fun h ↦ ht.2.2 ⟨ht.1,h⟩)⟩

#print axioms no_interval
#print axioms ordered

end DefinableGradient.Excursions.Threshold
