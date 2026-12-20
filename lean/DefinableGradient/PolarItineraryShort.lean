module

public import DefinableGradient.PolarItineraryCover
public import DefinableGradient.VisitCostSum

/-! # The itinerary on exterior intervals of small angular length -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Height
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open FrameRows ExteriorOrder

variable (C : Excursions.Data) {t : ℝ} {y : Point C.m}

open FrameCalc FrameSmooth
variable {Ξ : Mat C.k} {S : Matrix (Fin C.k) (Fin C.m) ℝ}

variable {E : Set (Point (C.m + 1))} {τ : ℝ}

variable {φ : ℝ → Point (C.m + 1)}

variable {p : ℕ+} {l : Point (C.m + 1) → Point p}

variable {𝓐 𝓒 : Set (Set (Point (dim C.m C.k)))}
  {f : Point (dim C.m C.k) → Point p}

variable {v : Point C.k}

variable {G : Set (Set ℝ)}

variable {D : Set ℝ} {m : ℕ+}

/-- Theorem 4.8 (nri:polar, eq:polar-short). The fundamental theorem
of calculus bounds each angular displacement by the whole length. -/
theorem arc {s t b : ℝ} (hi : Icc s t ⊆ C.positiveTimes) (hb : b ∈ Icc s t) :
    ‖C.ω b - C.ω s‖ ≤ ∫ u in s..t, ‖deriv C.ω u‖ := by
  obtain ⟨ho,_,hc⟩ := Comparison.path_smooth C
  have hw : ContDiffOn ℝ 1 C.ω C.positiveTimes := hc.snd
  have hu : uIcc s b ⊆ C.positiveTimes := by
    rw [uIcc_of_le hb.1]
    exact (Icc_subset_Icc le_rfl hb.2).trans hi
  have hd (x) (hx : x ∈ uIcc s b) : DifferentiableAt ℝ C.ω x :=
    (hw.contDiffAt (ho.mem_nhds (hu hx))).differentiableAt one_ne_zero
  have hcont := hw.continuousOn_deriv_of_isOpen ho le_rfl
  have hit : uIcc s t ⊆ C.positiveTimes := by rwa [uIcc_of_le (hb.1.trans hb.2)]
  rw [← intervalIntegral.integral_deriv_eq_sub hd (hcont.mono hu).intervalIntegrable]
  exact (intervalIntegral.norm_integral_le_integral_norm hb.1).trans
    (intervalIntegral.integral_mono_interval le_rfl hb.1 hb.2 (ae_of_all _ fun _ ↦ norm_nonneg _)
      (hcont.norm.mono hit).intervalIntegrable)

/-- Theorem 4.8 (nri:polar, eq:polar-short). Pick a half-radius ball
containing ω(s). All subsequent directions stay in its full ball with
a common strict margin, including when the angular length equals τ. -/
theorem short (hE : E ∈ family C) (ha : 𝓒 ∈ Blocks.Part univ)
    (hfin : 𝓒.Finite) (hd : ∀ A ∈ 𝓒, C.S.DefSet A) :
    ∃ D ∈ C.exterior, D ⊆ times C E ∧ ∃ (m : ℕ+) (τ : ℝ), 0 < τ ∧
      ∀ s t : ℝ, s ≤ t → Icc s t ⊆ D →
      (∫ b in s..t, ‖deriv C.ω b‖) ≤ τ →
        Icc s t ∈ PieceBlocks (d := dim C.m C.k) C.J C.x 𝓒 m := by
  obtain ⟨hg,hl⟩ := local_pieces C hE ha hfin hd
  obtain ⟨B,hB,p,δ,hδ,Y,υ,_,hs,hmin,hc,h⟩ := cover C hg hl
  obtain ⟨F,hF,hsub,himage⟩ := eventual_cover C hB hs
    (isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball) hc
  have ht : F ⊆ times C E := hsub.trans (hs.trans (sep_subset _ _))
  have hj := (exterior_original C).1.1.domain hF
  refine ⟨F,hF,ht,p,δ,hδ,?_⟩
  intro s t hst hi hlen
  have hl' := hi (left_mem_Icc.mpr hst)
  obtain ⟨v,hv,h₁⟩ := mem_iUnion₂.mp (himage (mem_image_of_mem C.ω hl'))
  rw [Metric.mem_ball,dist_eq_norm] at h₁
  apply h v hv _ ⟨s,hj hl',t,hj (hi (right_mem_Icc.mpr hst)),hst,rfl⟩ (hi.trans hsub)
  refine lt_of_le_of_lt (csSup_le ((nonempty_Icc.mpr hst).image _)
    (a := δ + ‖C.ω s - v.val‖) ?_) (by linarith [hmin v hv])
  rintro _ ⟨b,hb,rfl⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ (C.ω s) _).trans (add_le_add
    ((arc C (hi.trans (ht.trans inter_subset_left)) hb).trans hlen) le_rfl)

#print axioms arc
#print axioms short

end DefinableGradient.Polar.Height
