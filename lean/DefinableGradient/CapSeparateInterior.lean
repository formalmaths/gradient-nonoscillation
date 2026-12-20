module

public import DefinableGradient.CapSeparateExits

/-! # The two endpoint tests force interior exits -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Separation
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar
variable (D : HessianData) {y : Point (D.C.m + 1)} {s r lam a b : ℝ}
  {z : Fin 2 → Point D.C.k} {p : ℝ × ℝ}

/-- Lemma 5.19 (nri:separator, eq:cap-order). Read the weak and strict
order of the two time differences from the prescribed signs. -/
theorem graph_order {G : Point (D.C.m + 1) → ℝ}
    (horder : ∀ G ∈ D.graphs, ∀ i : Fin 2,
      Real.sign (D.diff G (if i = 0 then p.1 else p.2)) = Real.sign (D.L.f (y, z i) - G y))
    (hG : G ∈ D.graphs) :
    (D.L.f (y, z 0) ≤ G y → D.diff G p.1 ≤ 0) ∧
    (D.L.f (y, z 0) < G y → D.diff G p.1 < 0) ∧
    (G y ≤ D.L.f (y, z 1) → 0 ≤ D.diff G p.2) ∧
    (G y < D.L.f (y, z 1) → 0 < D.diff G p.2) := by
  have hs₀ : Real.sign (D.C.energy p.1 - G (D.C.Q p.1)) =
      Real.sign (D.L.f (y, z 0) - G y) := horder G hG 0
  have hs₁ : Real.sign (D.C.energy p.2 - G (D.C.Q p.2)) =
      Real.sign (D.L.f (y, z 1) - G y) := horder G hG 1
  have ha := ScalarCounts.order_of_equal_sign hs₀
  have hb := ScalarCounts.order_of_equal_sign hs₁
  exact ⟨fun h ↦ sub_nonpos.mpr (le_of_not_gt fun hn ↦ h.not_gt (ha.2.2.mp hn)),
    fun h ↦ sub_neg.mpr (ha.1.mpr h),
    fun h ↦ sub_nonneg.mpr (le_of_not_gt fun hn ↦ h.not_gt (hb.1.mp hn)),
    fun h ↦ sub_pos.mpr (hb.2.2.mpr h)⟩

/-- Lemma 5.19 (nri:separator, eq:cap-at-ends). At the lower end equality
is permitted at the first time and at the upper end at the second time.
Both cases contradict the no-passage conclusion of Lemma 5.15. -/
theorem interior_exits (hy : y ∈ D.B) (hl : lam < 2 * D.b)
    (hp : p ∈ D.pairs) (hi : Icc p.1 p.2 ⊆ D.J)
    (horder : ∀ G ∈ D.graphs, ∀ i : Fin 2,
      Real.sign (D.diff G (if i = 0 then p.1 else p.2)) = Real.sign (D.L.f (y, z i) - G y))
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ D.radius)
    (hc : Icc a b ⊆ closure {s ∈ Ioo 0 D.radius | D.ratio y s < lam})
    (hbr : D.L.f (y, z 0) ≤ upsilon D y a ∧ upsilon D y a < upsilon D y b ∧
      upsilon D y b ≤ D.L.f (y, z 1)) :
    0 < a ∧ b < D.radius := by
  have hcl : Icc a b ⊆ closure {s ∈ Ioo 0 D.radius | D.ratio y s ≤ 2 * D.b} :=
    hc.trans (closure_mono fun _ h ↦ ⟨h.1,(h.2.trans hl).le⟩)
  obtain ⟨h₀,h,h₁⟩ := hbr
  constructor
  · refine ha.lt_of_ne fun he ↦ ?_
    subst a
    have hr : (0 : ℝ) ∈ ({0,D.radius} : Set ℝ) := by simp
    have hg : D.E 0 ∈ D.graphs := Or.inr (mem_image_of_mem D.E hr)
    have ho := graph_order D horder hg
    have ht := h.trans_le h₁
    simp only [upsilon,mem_Ioo,lt_self_iff_false,false_and,ite_false] at h₀ ht
    have hn := (passage_original D.toComparisonData y hy 0 hr
      (hcl (left_mem_Icc.mpr hab.le))).2
    exact eq_empty_iff_forall_notMem.mp hn p ⟨hp,hi,Or.inl ⟨rfl,ho.1 h₀,ho.2.2.2 ht⟩⟩
  · refine hb.lt_of_ne fun he ↦ ?_
    subst b
    have hr : D.radius ∈ ({0,D.radius} : Set ℝ) := by simp
    have hg : D.E D.radius ∈ D.graphs := Or.inr (mem_image_of_mem D.E hr)
    have ho := graph_order D horder hg
    have ht := h₀.trans_lt h
    simp only [upsilon,mem_Ioo,lt_self_iff_false,and_false,ite_false] at ht h₁
    have hn := (passage_original D.toComparisonData y hy D.radius hr
      (hcl (right_mem_Icc.mpr hab.le))).2
    exact eq_empty_iff_forall_notMem.mp hn p ⟨hp,hi,Or.inr ⟨rfl,ho.2.1 ht,ho.2.2.1 h₁⟩⟩

#print axioms graph_order
#print axioms interior_exits

end DefinableGradient.Bands.Separation
