module

public import DefinableGradient.CapSeparateContactFirst

/-! # The contradictory derivative signs at the first zero -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Separation
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar
variable (D : HessianData) {y : Point (D.C.m + 1)} {s r lam a b : ℝ}
  {z : Fin 2 → Point D.C.k} {p : ℝ × ℝ}

variable {i : ℕ+} {c : ℝ}

/-- Lemma 5.19 (nri:separator, eq:cap-path). On the time interval the
physical energy and the graph evaluated along Q are differentiable.
Subtract the two derivative identities from Lemma 5.10. -/
theorem difference_rate (hI : i ∈ D.I) (ht : c ∈ D.J) :
    DifferentiableAt ℝ (D.diff (D.energyGraph i)) c ∧
    deriv (D.diff (D.energyGraph i)) c = D.rate (D.C.Q c) (D.C.ω c) -
      fderiv ℝ (D.energyGraph i) (D.C.Q c) (D.L.Y (D.C.Q c, D.C.ω c)) := by
  have hc := (Passage.location D.toComparisonData ht).1
  have hg : D.energyGraph i ∈ D.graphs := Or.inl (mem_image_of_mem D.energyGraph hI)
  obtain ⟨he,_,hd⟩ := (decisions_original D.toSections).2 _ hg c hc
  obtain ⟨hop,_,hq⟩ := Comparison.path_smooth D.C
  have hE : ContDiffOn ℝ 1 D.C.energy D.C.J :=
    D.C.flow.regular.comp D.C.flow.path D.C.flow.range
  have h₁ := ((hE.mono (show D.C.positiveTimes ⊆ D.C.J from
    fun _ h ↦ D.C.time.domain D.C.visits.1 h.1)).contDiffAt
      (hop.mem_nhds hc.1)).differentiableAt one_ne_zero
  have h₂ : DifferentiableAt ℝ (D.energyGraph i ∘ D.C.Q) c :=
    (((Decision.graph_data D.toSections hg).1.contDiffAt
      (D.base.2.1.mem_nhds hc.2)).differentiableAt one_ne_zero).comp c
        ((hq.contDiffAt (hop.mem_nhds hc.1)).fst.differentiableAt one_ne_zero)
  exact ⟨h₁.sub h₂,(deriv_sub h₁ h₂).trans (by rw [he,hd])⟩

/-- Lemma 5.19 (nri:separator, eq:cap-order, eq:cap-section-test).
At the first zero the actual direction belongs to the selected fiber.
The difference has nonnegative derivative by the slopes from the left,
whereas the strict section test forces its derivative to be negative. -/
theorem impossible (hy : y ∈ D.B) (hp : p ∈ D.pairs) (hi : Icc p.1 p.2 ⊆ D.J)
    (horder : ∀ G ∈ D.graphs, ∀ i : Fin 2,
      Real.sign (D.diff G (if i = 0 then p.1 else p.2)) = Real.sign (D.L.f (y, z i) - G y))
    (hI : i ∈ D.I) (h₀ : D.L.f (y, z 0) < D.energyGraph i y)
    (h₁ : D.energyGraph i y < D.L.f (y, z 1)) (hu : D.ratio y (D.α i y) < 2 * D.b)
    (hw : ∃ w ∈ D.cap ∩ D.dirs y, D.L.f (y, w) = D.F (y, D.α i y)) : False := by
  obtain ⟨hx,ha,hb⟩ := strict_section D hy horder hI h₀ h₁ hu hw
  obtain ⟨c,hc,he,hneg⟩ := first_zero D hp hi hI ha hb
  have ht := hi (Ioo_subset_Icc_self hc)
  have hX : D.C.Q c ∈ D.X i := hx ht.1.2
  obtain ⟨_,hω,hE⟩ := Passage.location D.toComparisonData ht
  have hf : D.L.f (D.C.Q c, D.C.ω c) = D.energyGraph i (D.C.Q c) :=
    hE.symm.trans (sub_eq_zero.mp he)
  have hmem : D.C.ω c ∈ D.fiber (D.energyGraph i) (D.C.Q c) := ⟨hω,hf⟩
  obtain ⟨hd,hr⟩ := difference_rate D hI ht
  have hpos : 0 ≤ deriv (D.diff (D.energyGraph i)) c := by
    apply ge_of_tendsto (hd.hasDerivAt.tendsto_slope.mono_left (nhdsLT_le_nhdsNE c))
    filter_upwards [Ico_mem_nhdsLT hc.1] with t ht'
    rw [slope_comm,slope_def_field,he]
    exact div_nonneg (sub_nonneg.mpr (hneg t ht').le) (sub_nonneg.mpr ht'.2.le)
  have hlt : deriv (D.diff (D.energyGraph i)) c < 0 :=
    hr.trans_lt (sub_neg.mpr (hX.2 _ hmem))
  exact hlt.not_ge hpos

#print axioms difference_rate
#print axioms impossible

end DefinableGradient.Bands.Separation
