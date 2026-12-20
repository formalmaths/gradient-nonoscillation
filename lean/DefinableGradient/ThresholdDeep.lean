module

public import DefinableGradient.ThresholdSection

/-! # The half-threshold cut throughout a return interval -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.Threshold
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits FrameWeighted

variable (C : Data) {a : Point C.m → ℝ} {W : Set (Point C.m)}
    {O : Set (Point (C.m + 1))} {f : Point (C.m + 1) → ℝ}
    {D G : Set ℝ} {Δ : ℝ → ℝ}

/-- Lemma 4.5 (nri:glorder:transfer, eq:threshold-deep). For
accessed a, use the boundary return of Lemma 4.2 with the threshold
section. If a vanishes identically the buffered cut is automatic. -/
theorem deep (hw : W ∈ C.baseFamily) (ha : a ∈ insert 0 C.accessed)
    (hO : O ∈ C.polarFamily) (hf : C.S.DefScalar O f)
    (hΔ : ∀ t ∈ C.positiveTimes ∩ C.Q ⁻¹' O, Δ t = C.energy t - f (C.Q t))
    (hg : G ∈ C.𝓓) (hs : G ⊆ C.𝓙 ∩ C.B ⁻¹' W)
    (hbuf : G ∩ C.cut a (1 / 2) ⊆ C.positiveTimes ∩ C.Q ⁻¹' O) :
    ∃ H ∈ C.𝓓, H ⊆ G ∧ ∀ s t : ℝ, s < t → Icc s t ⊆ H →
      C.ρ s - a (C.B s) = 0 → C.ρ t - a (C.B t) = 0 →
      (∀ v ∈ Icc s t, C.ρ v - a (C.B v) ≤ 0) → Δ s ≤ 0 → 0 ≤ Δ t →
        Icc s t ⊆ C.cut a (1 / 2) := by
  obtain ⟨φ,hφ,he⟩ := section_def C hw ha hO hf
  rcases mem_insert_iff.mp ha with rfl|ha
  · refine ⟨G,hg,Subset.rfl,?_⟩
    rw [C.cut_zero]
    exact fun _ _ _ hi _ _ _ _ _ _ ht ↦ (hs (hi ht)).1
  let u := fun t ↦ (a (C.B t))⁻¹ • C.n t
  have hr {t} (ht : t ∈ G) : C.ρ t = a (C.B t) * ‖u t‖ :=
    WidthVisits.radius C ha (fun _ _ ↦ rfl) (hs ht).1
  have hp {t} (ht : t ∈ G) : 0 < a (C.B t) := ha.1.1 _ (hw.1 (hs ht).2)
  have hb (t) (ht : t ∈ G) (heq : C.ρ t - a (C.B t) = 0) :
      ‖u t‖ = 1 ∧ Δ t = C.energy t - φ (C.B t) := by
    have he' := sub_eq_zero.mp heq
    have hcut : t ∈ C.cut a (1 / 2) := ⟨(hs ht).1,by linarith [hp ht]⟩
    have ht' := hbuf ⟨ht,hcut⟩
    have hQ : C.Q t = concatenate (C.B t) (singletonCoord (a (C.B t))) := by
      rw [Data.Q,he']
    refine ⟨mul_left_cancel₀ (hp ht).ne' ((hr ht).symm.trans (he'.trans (mul_one _).symm)),?_⟩
    have hmem : C.Q t ∈ O := ht'.2
    rw [hΔ _ ht',hQ,(he _ (hs ht).2).1 (hQ ▸ hmem)]
  obtain ⟨L,hL,_,hret⟩ := (visits_original C a ha u (fun _ _ ↦ rfl)).2 W hw φ hφ
  refine ⟨_,C.time.inter hg hL,inter_subset_left,?_⟩
  intro s t hst hi h₁ h₂ hle hneg hpos
  have hsg := hi (left_mem_Icc.mpr hst.le)
  have htg := hi (right_mem_Icc.mpr hst.le)
  obtain ⟨hs₁,hΔs⟩ := hb s hsg.1 h₁
  obtain ⟨ht₁,hΔt⟩ := hb t htg.1 h₂
  rw [hΔs] at hneg
  rw [hΔt] at hpos
  have hnorm (v) (hv : v ∈ Icc s t) : ‖u v‖ ≤ 1 := by
    apply (mul_le_mul_iff_right₀ (hp (hi hv).1)).mp
    rw [← hr (hi hv).1,mul_one]
    exact sub_nonpos.mp (hle _ hv)
  obtain ⟨r,hmin,hl⟩ := hret _ hsg.2 _ htg.2 hst (hi.trans inter_subset_right)
    hs₁ ht₁ hnorm (sub_nonpos.mp hneg) (sub_nonneg.mp hpos)
  intro v hv
  have hvg := (hi hv).1
  refine ⟨(hs hvg).1,?_⟩
  rw [hr hvg,mul_comm (1/2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (hl.le.trans (hmin.2 (mem_image_of_mem _ hv))) (hp hvg).le

#print axioms deep

end DefinableGradient.Excursions.Threshold
