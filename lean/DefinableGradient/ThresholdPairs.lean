module

public import DefinableGradient.ThresholdContact

/-! # Compactness and positive separation of the ordered sign pairs -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.Threshold
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits FrameWeighted

variable {A D H : Set ℝ} {Δ ξ : ℝ → ℝ} {s t : ℝ}

/-- Lemma 4.5 (nri:glorder:transfer, eq:threshold-pairs).
The ordered pairs K on a fixed closed subinterval of the selected
visit, writing the unit cut as the nonnegative locus of ξ. -/
def pairs (ξ Δ : ℝ → ℝ) (s t : ℝ) : Set (ℝ × ℝ) :=
  {p | (p.1 ∈ Icc s t ∧ 0 ≤ ξ p.1 ∧ Δ p.1 ≤ 0) ∧
    (p.2 ∈ Icc s t ∧ 0 ≤ ξ p.2 ∧ 0 ≤ Δ p.2) ∧ p.1 < p.2}

/-- Lemma 4.5 (nri:glorder:transfer, eq:threshold-pairs). Both
weak sign conditions persist in the closure. On the diagonal they
force a zero, where strictly decreasing values exclude nearby pairs. -/
theorem pairs_closed (ho : IsOpen A) (hc : ContDiffOn ℝ 1 Δ A) (hs : D ⊆ A)
    (hd : ∀ t ∈ D, Δ t = 0 → deriv Δ t < 0)
    (hξ : ContinuousOn ξ (Icc s t)) (hsub : ∀ v ∈ Icc s t, 0 ≤ ξ v → v ∈ D) :
    closure (pairs ξ Δ s t) = pairs ξ Δ s t := by
  let B := Icc s t ∩ ξ ⁻¹' Ici 0
  have hb : IsClosed B := by
    obtain ⟨L,hL,he⟩ := continuousOn_iff_isClosed.mp hξ _ (isClosed_Ici (a := 0))
    unfold B
    rw [inter_comm,he]
    exact hL.inter isClosed_Icc
  have hd' : ContinuousOn Δ B := hc.continuousOn.mono (fun _ hv ↦ hs (hsub _ hv.1 hv.2))
  have hsign (T : Set ℝ) (ht : IsClosed T) : IsClosed (B ∩ Δ ⁻¹' T) := by
    obtain ⟨L,hL,he⟩ := continuousOn_iff_isClosed.mp hd' T ht
    rw [inter_comm,he]
    exact hL.inter hb
  have hcl := ((hsign _ (isClosed_Iic (a := 0))).prod (hsign _ (isClosed_Ici (a := 0)))).inter
    (isClosed_le (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ)) continuous_snd)
  have hle : pairs ξ Δ s t ⊆ ((B ∩ Δ ⁻¹' Iic 0) ×ˢ (B ∩ Δ ⁻¹' Ici 0)) ∩
      {p : ℝ × ℝ | p.1 ≤ p.2} :=
    fun _ hp ↦ ⟨⟨⟨⟨hp.1.1,hp.1.2.1⟩,hp.1.2.2⟩,⟨⟨hp.2.1.1,hp.2.1.2.1⟩,hp.2.1.2.2⟩⟩,hp.2.2.le⟩
  apply Subset.antisymm _ subset_closure
  rintro ⟨v,w⟩ hp
  obtain ⟨⟨⟨⟨hv,hv₀⟩,hv₁⟩,⟨⟨hw,hw₀⟩,hw₁⟩⟩,hvw⟩ := closure_minimal hle hcl hp
  refine ⟨⟨hv,hv₀,hv₁⟩,⟨hw,hw₀,hw₁⟩,?_⟩
  change v ≤ w at hvw
  apply hvw.lt_of_ne
  rintro rfl
  obtain ⟨ε,hε,_,ha⟩ := decrease ho hc hs hd v (hsub v hv hv₀) (le_antisymm hv₁ hw₁)
  have hmem : v ∈ Ioo (v-ε) (v+ε) := ⟨by linarith,by linarith⟩
  obtain ⟨p,⟨h₁,h₂⟩,hp'⟩ := mem_closure_iff.mp hp _ (isOpen_Ioo.prod isOpen_Ioo) ⟨hmem,hmem⟩
  exact (ha h₁ h₂ hp'.2.2).not_ge (hp'.1.2.2.trans hp'.2.1.2.2)

/-- Lemma 4.5 (nri:glorder:transfer, eq:threshold-pairs). Attainment
and strict positivity of the minimum distance between ordered signs. -/
theorem minimum_pair (hk : closure (pairs ξ Δ s t) = pairs ξ Δ s t)
    (hst : (s, t) ∈ pairs ξ Δ s t) :
    ∃ p ∈ pairs ξ Δ s t, IsLeast ((fun p ↦ p.2 - p.1) '' pairs ξ Δ s t) (p.2 - p.1) ∧
      0 < p.2 - p.1 := by
  have hsub : pairs ξ Δ s t ⊆ Icc s t ×ˢ Icc s t := fun _ h ↦ ⟨h.1.1,h.2.1.1⟩
  have hK := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (isClosed_of_closure_subset hk.subset) hsub
  obtain ⟨p,hp,hmin⟩ := hK.exists_isMinOn ⟨_,hst⟩
    (continuous_snd.sub continuous_fst).continuousOn
  refine ⟨p,hp,⟨mem_image_of_mem _ hp,?_⟩,sub_pos.mpr hp.2.2⟩
  rintro _ ⟨q,hq,rfl⟩
  exact hmin hq

#print axioms pairs
#print axioms pairs_closed
#print axioms minimum_pair

end DefinableGradient.Excursions.Threshold
