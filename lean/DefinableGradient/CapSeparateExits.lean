module

public import DefinableGradient.CapSeparateContinuity

/-! # The exit interval and bracketing of the slow energies -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Separation
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar
variable (D : HessianData) {y : Point (D.C.m + 1)} {s r lam a b : ℝ}
  {z : Fin 2 → Point D.C.k} {p : ℝ × ℝ}

/-- Lemma 5.19 (nri:separator, eq:cap-exits). The maximal open interval
around the chosen label is obtained by taking extrema of the two compact
complements. Inside the label domain each exit attains the threshold. -/
theorem exits (hy : y ∈ D.B) (hr : r ∈ Ioo 0 D.radius) (hl : D.b < lam)
    (hu : D.ratio y r < D.b) :
    let S := {s ∈ Ioo 0 D.radius | D.ratio y s < lam}
    ∃ a b, 0 ≤ a ∧ a < r ∧ r < b ∧ b ≤ D.radius ∧ Ioo a b ⊆ S ∧
      Icc a b ⊆ closure S ∧
      (∀ s ∈ ({a,b} : Set ℝ) ∩ Ioo 0 D.radius, D.ratio y s = lam) := by
  intro S
  have hc := ratio_continuous D hy
  have hs : IsOpen S := hc.isOpen_inter_preimage isOpen_Ioo (isOpen_Iio (a := lam))
  have hm : r ∈ S := ⟨hr,hu.trans hl⟩
  have hL : (Icc 0 r \ S).Nonempty :=
    ⟨0,left_mem_Icc.mpr hr.1.le,fun h ↦ (lt_irrefl _ h.1.1)⟩
  have hR : (Icc r D.radius \ S).Nonempty :=
    ⟨D.radius,right_mem_Icc.mpr hr.2.le,fun h ↦ (lt_irrefl _ h.1.2)⟩
  obtain ⟨a,ha⟩ := (isCompact_Icc.diff hs).exists_isGreatest hL
  obtain ⟨b,hb⟩ := (isCompact_Icc.diff hs).exists_isLeast hR
  have har := ha.1.1.2.lt_of_ne fun h ↦ ha.1.2 (h.symm ▸ hm)
  have hrb := hb.1.1.1.lt_of_ne fun h ↦ hb.1.2 (h ▸ hm)
  have hi : Ioo a b ⊆ S := by
    intro s h
    by_contra hn
    rcases le_total s r with hl | hl
    · exact h.1.not_ge (ha.2 ⟨⟨ha.1.1.1.trans h.1.le,hl⟩,hn⟩)
    · exact h.2.not_ge (hb.2 ⟨⟨hl,h.2.le.trans hb.1.1.2⟩,hn⟩)
  have hcl : Icc a b ⊆ closure S := by
    rw [← closure_Ioo (har.trans hrb).ne]
    exact closure_mono hi
  refine ⟨a,b,ha.1.1.1,har,hrb,hb.1.1.2,hi,hcl,?_⟩
  rintro s ⟨he,hs⟩
  have hmem : s ∈ Icc a b ∧ s ∉ S := by
    rcases he with rfl | h
    · exact ⟨left_mem_Icc.mpr (har.trans hrb).le,ha.1.2⟩
    · rw [mem_singleton_iff] at h
      rw [h]
      exact ⟨right_mem_Icc.mpr (har.trans hrb).le,hb.1.2⟩
  have : (𝓝[S] s).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hcl hmem.1)
  exact le_antisymm (le_of_tendsto ((hc s hs).mono (show S ⊆ _ from fun _ h ↦ h.1)).tendsto
    (eventually_mem_nhdsWithin.mono fun _ h ↦ h.2.le))
      (le_of_not_gt fun h ↦ hmem.2 ⟨hs,h⟩)

/-- Lemma 5.19 (nri:separator, eq:cap-bracket). By the speed test neither
slow energy is attained inside the closed exit interval away from the
two possible ends of the label domain. Apply the intermediate
value theorem on each side of the chosen label. -/
theorem bracket (hy : y ∈ D.B) (hl : lam < 2 * D.b)
    (hz : ∀ i, z i ∈ D.cap ∩ D.dirs y ∧
      ‖D.L.Z (y, z i)‖ ≤ |fderiv ℝ D.u y (D.L.Y (y, z i))|)
    (h₀ : D.L.f (y, z 0) < D.F (y, r)) (h₁ : D.F (y, r) < D.L.f (y, z 1))
    (ha : 0 ≤ a) (har : a < r) (hrb : r < b) (hb : b ≤ D.radius)
    (hi : Ioo a b ⊆ {s ∈ Ioo 0 D.radius | D.ratio y s < lam})
    (he : ∀ s ∈ ({a,b} : Set ℝ) ∩ Ioo 0 D.radius, D.ratio y s = lam) :
    D.L.f (y, z 0) ≤ upsilon D y a ∧ upsilon D y a < upsilon D y b ∧
      upsilon D y b ≤ D.L.f (y, z 1) := by
  have hnr (s : ℝ) (hs : s ∈ Icc a b) (hd : s ∈ Ioo 0 D.radius) (i : Fin 2) :
      upsilon D y s ≠ D.L.f (y, z i) := by
    have ht : D.ratio y s ≤ lam := by
      by_cases h : s ∈ ({a,b} : Set ℝ)
      · exact (he s ⟨h,hd⟩).le
      simp only [mem_insert_iff,mem_singleton_iff,not_or] at h
      exact (hi ⟨hs.1.lt_of_ne (Ne.symm h.1),hs.2.lt_of_ne h.2⟩).2.le
    rw [upsilon,ite_eq_left hd]
    exact fun h ↦ (slow_position speed_original D.toComparisonData hy hd (hz i).1
      h.symm (hz i).2).not_ge (ht.trans hl.le)
  obtain ⟨hc,hm⟩ := energy_coordinate D hy
  have hab := har.trans hrb
  have hsub : Icc a b ⊆ Icc 0 D.radius := Icc_subset_Icc ha hb
  have hval : upsilon D y r = D.F (y, r) := ite_eq_left (hi ⟨har,hrb⟩).1
  rw [← hval] at h₀ h₁
  refine ⟨le_of_not_gt fun h ↦ ?_,hm (hsub (left_mem_Icc.mpr hab.le))
    (hsub (right_mem_Icc.mpr hab.le)) hab,le_of_not_gt fun h ↦ ?_⟩
  · obtain ⟨s,hs,he⟩ := intermediate_value_Ioo har.le
      (hc.mono (Icc_subset_Icc ha (hrb.le.trans hb))) ⟨h,h₀⟩
    have hi' : s ∈ Ioo a b := ⟨hs.1,hs.2.trans hrb⟩
    exact hnr s (Ioo_subset_Icc_self hi') (hi hi').1 0 he
  · obtain ⟨s,hs,he⟩ := intermediate_value_Ioo hrb.le
      (hc.mono (Icc_subset_Icc (ha.trans har.le) hb)) ⟨h₁,h⟩
    have hi' : s ∈ Ioo a b := ⟨har.trans hs.1,hs.2⟩
    exact hnr s (Ioo_subset_Icc_self hi') (hi hi').1 1 he

#print axioms exits
#print axioms bracket

end DefinableGradient.Bands.Separation
