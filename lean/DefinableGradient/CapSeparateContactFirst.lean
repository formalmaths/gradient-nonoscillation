module

public import DefinableGradient.CapSeparateChoice

/-! # The strict section test and first zero of the energy difference -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Separation
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar
variable (D : HessianData) {y : Point (D.C.m + 1)} {s r lam a b : ℝ}
  {z : Fin 2 → Point D.C.k} {p : ℝ × ℝ}

variable {i : ℕ+}

/-- Lemma 5.19 (nri:separator, eq:cap-order). The attained direction
permits the strict section clause of Lemma 5.13. Use the prescribed
signs for the selected section at both ends of the time interval. -/
theorem strict_section (hy : y ∈ D.B)
    (horder : ∀ G ∈ D.graphs, ∀ i : Fin 2,
      Real.sign (D.diff G (if i = 0 then p.1 else p.2)) = Real.sign (D.L.f (y, z i) - G y))
    (hI : i ∈ D.I) (h₀ : D.L.f (y, z 0) < D.energyGraph i y)
    (h₁ : D.energyGraph i y < D.L.f (y, z 1)) (hu : D.ratio y (D.α i y) < 2 * D.b)
    (hw : ∃ w ∈ D.cap ∩ D.dirs y, D.L.f (y, w) = D.F (y, D.α i y)) :
    D.W ⊆ D.X i ∧ D.diff (D.energyGraph i) p.1 < 0 ∧ 0 < D.diff (D.energyGraph i) p.2 := by
  have ho := (Square.domain D.toComparisonData hy).1
  have hs := (D.sections i hI).2.1 ho
  have hd := (D.derivatives y ho _ hs).2.1
  let l := fun w ↦ (D.rate y w - fderiv ℝ (fun x ↦ D.F (x, D.α i y)) y (D.L.Y (y, w))) /
    deriv (fun t ↦ D.F (y, t)) (D.α i y)
  have h := downward_original D.toComparisonData y hy _ hs hu.le l
    (fun _ _ ↦ mul_div_cancel₀ _ hd.ne')
  obtain ⟨w,hw,hf⟩ := hw
  have hx := (h.2.2.2.2 i hI w hw rfl hf).2
  have hg : D.energyGraph i ∈ D.graphs := Or.inl (mem_image_of_mem D.energyGraph hI)
  have hord := graph_order D horder hg
  exact ⟨hx,hord.2.1 h₀,hord.2.2.2 h₁⟩

/-- Lemma 5.19 (nri:separator, eq:cap-path). Apply the intermediate
value theorem and take the minimum of the compact zero set. A nonnegative
value at any earlier time would give an earlier zero. -/
theorem first_zero (hp : p ∈ D.pairs) (hi : Icc p.1 p.2 ⊆ D.J)
    (hI : i ∈ D.I) (ha : D.diff (D.energyGraph i) p.1 < 0) (hb : 0 < D.diff (D.energyGraph i) p.2) :
    ∃ c ∈ Ioo p.1 p.2, D.diff (D.energyGraph i) c = 0 ∧
      ∀ t ∈ Ico p.1 c, D.diff (D.energyGraph i) t < 0 := by
  have hg : D.energyGraph i ∈ D.graphs := Or.inl (mem_image_of_mem D.energyGraph hI)
  have hd : ContDiffOn ℝ 1 (D.diff (D.energyGraph i)) (times D.C D.O) :=
    (Threshold.regular D.C D.base.2.1 (Decision.graph_data D.toSections hg).1
      (Δ := D.diff (D.energyGraph i)) (fun _ _ ↦ rfl)).2
  have hc := hd.continuousOn.mono
    (show Icc p.1 p.2 ⊆ times D.C D.O from fun _ h ↦ (Passage.location D.toComparisonData (hi h)).1)
  obtain ⟨w,hw,hz⟩ := intermediate_value_Icc hp.2.2.le hc
    (show (0 : ℝ) ∈ Icc _ _ from ⟨ha.le,hb.le⟩)
  obtain ⟨c,hc'⟩ := (compact_zero_set isCompact_Icc hc).exists_isLeast ⟨w,hw,hz⟩
  have he := hc'.1.2
  have hL := hc'.1.1.1.lt_of_ne fun h ↦ ha.ne (h.symm ▸ he)
  have hR := hc'.1.1.2.lt_of_ne fun h ↦ hb.ne' (h ▸ he)
  refine ⟨c,⟨hL,hR⟩,he,?_⟩
  intro t ht
  by_contra! h
  have hsub := Icc_subset_Icc (le_refl p.1) (ht.2.trans hR).le
  obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc ht.1 (hc.mono hsub)
    (show (0 : ℝ) ∈ Icc _ _ from ⟨ha.le,h⟩)
  exact (hv.2.trans_lt ht.2).not_ge (hc'.2 ⟨hsub hv,hv'⟩)

#print axioms strict_section
#print axioms first_zero

end DefinableGradient.Bands.Separation
