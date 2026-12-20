module

public import DefinableGradient.CapSeparateOrientation

/-! # A separator label between the two energy positions -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Separation
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar
variable (D : HessianData) {y : Point (D.C.m + 1)} {s r lam a b : ℝ}
  {z : Fin 2 → Point D.C.k} {p : ℝ × ℝ}

/-- Lemma 5.19 (nri:separator, eq:cap-hessian-boundary). A connected
interval meeting the open positive sign set and the exterior of its
closure must meet its boundary. Openness of the negative sign set and
disjointness rule out the left endpoint, and the right one is interior
to the positive set. Use the boundary sections of Setting 5.17. -/
theorem boundary_label (hy : y ∈ D.B) (hab : a < b)
    (ha : a ∈ D.signSet (-1) y) (hb : b ∈ D.signSet 1 y)
    (hminus : IsOpen (D.signSet (-1) y)) (hplus : IsOpen (D.signSet 1 y))
    (hdisjoint : D.signSet 1 y ∩ D.signSet (-1) y = ∅) :
    ∃ i ∈ D.I, D.α i y ∈ Ioo a b ∩ frontier (D.signSet 1 y) := by
  have hleft : a ∉ closure (D.signSet 1 y) := by
    intro hc
    obtain ⟨s,hs,ht⟩ := mem_closure_iff.mp hc _ hminus ha
    exact eq_empty_iff_forall_notMem.mp hdisjoint s ⟨ht,hs⟩
  have hm : (Icc a b ∩ frontier (D.signSet 1 y)).Nonempty := by
    rw [hplus.frontier_eq]
    by_contra hn
    have hsub : Icc a b ⊆ (closure (D.signSet 1 y))ᶜ ∪ D.signSet 1 y := by
      intro s hs
      exact or_iff_not_imp_right.mpr fun h ht ↦ hn ⟨s,hs,ht,h⟩
    obtain ⟨s,_,hnc,hp⟩ := isPreconnected_Icc _ _ isClosed_closure.isOpen_compl hplus hsub
      ⟨a,left_mem_Icc.mpr hab.le,hleft⟩ ⟨b,right_mem_Icc.mpr hab.le,hb⟩
    exact hnc (subset_closure hp)
  obtain ⟨s,hs,hf⟩ := hm
  have hfc := hf
  rw [hplus.frontier_eq] at hfc
  have hi : s ∈ Ioo a b :=
    ⟨hs.1.lt_of_ne fun he ↦ hleft (he.symm ▸ hfc.1),hs.2.lt_of_ne fun he ↦ hfc.2 (he.symm ▸ hb)⟩
  have hd : s ∈ Ioo 0 D.radius := ⟨ha.1.1.trans hi.1,hi.2.trans hb.1.2⟩
  obtain ⟨i,hI,rfl⟩ := D.boundary y (D.regularity.2.2.2.1 hy) ⟨hf,hd⟩
  exact ⟨i,hI,hi,hf⟩

/-- Lemma 5.19 (nri:separator, eq:cap-bracket, eq:cap-labels, eq:cap-range).
Assemble the exits and select a boundary label strictly between them.
Its energy lies strictly between the two slow energies and is attained
by a direction in the cap. -/
theorem choose (hdetect : DetectionStatement) (hy : y ∈ D.B) (hr : r ∈ Ioo 0 D.radius)
    (hl : lam ∈ Ioo D.b (2 * D.b))
    (hz : ∀ i, z i ∈ D.cap ∩ D.dirs y ∧
      ‖D.L.Z (y, z i)‖ ≤ |fderiv ℝ D.u y (D.L.Y (y, z i))|)
    (h₀ : D.L.f (y, z 0) < D.F (y, r)) (h₁ : D.F (y, r) < D.L.f (y, z 1))
    (hu : D.ratio y r < D.b)
    (hreg : ∀ s ∈ Ioo 0 D.radius, ∀ j, |D.φ j y s| = lam → D.reg y s j)
    (hp : p ∈ D.pairs) (hi : Icc p.1 p.2 ⊆ D.J)
    (horder : ∀ G ∈ D.graphs, ∀ i : Fin 2,
      Real.sign (D.diff G (if i = 0 then p.1 else p.2)) = Real.sign (D.L.f (y, z i) - G y))
    (hminus : IsOpen (D.signSet (-1) y)) (hplus : IsOpen (D.signSet 1 y))
    (hdisjoint : D.signSet 1 y ∩ D.signSet (-1) y = ∅) :
    ∃ i ∈ D.I, D.L.f (y, z 0) < D.energyGraph i y ∧ D.energyGraph i y < D.L.f (y, z 1) ∧
      D.ratio y (D.α i y) < 2 * D.b ∧
      ∃ w ∈ D.cap ∩ D.dirs y, D.L.f (y, w) = D.F (y, D.α i y) := by
  obtain ⟨a,b,ha,har,hrb,hb,hs,hc,he⟩ := exits D hy hr hl.1 hu
  have hab := har.trans hrb
  have hbr := bracket D hy hl.2 hz h₀ h₁ ha har hrb hb hs he
  obtain ⟨ha',hb'⟩ := interior_exits D hy hl.2 hp hi horder ha hab hb hc hbr
  obtain ⟨hneg,hpos⟩ := signed_exits D hdetect hy hl hreg ha' hab hb' hs he
  obtain ⟨i,hI,hα,_⟩ := boundary_label D hy hab hneg hpos hminus hplus hdisjoint
  obtain ⟨hdom,hratio⟩ := hs hα
  have hm := (energy_coordinate D hy).2
  have hx := Ioo_subset_Icc_self hdom
  have hL := hbr.1.trans_lt (hm ⟨ha,(hab.trans hb').le⟩ hx hα.1)
  have hR := (hm hx ⟨(ha'.trans hab).le,hb⟩ hα.2).trans_le hbr.2.2
  have heq : upsilon D y (D.α i y) = D.energyGraph i y := ite_eq_left hdom
  rw [heq] at hL hR
  have hlabels := D.labels y (Square.domain D.toComparisonData hy).1
  have hatt : D.energyGraph i y ∈ D.energies D.cap y :=
    hlabels.2.2.2 (hlabels.2.2.1.mapsTo hdom)
  exact ⟨i,hI,hL,hR,hratio.trans hl.2,hatt⟩

#print axioms boundary_label
#print axioms choose

end DefinableGradient.Bands.Separation
