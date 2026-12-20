module

public import DefinableGradient.VisitCostRadius

/-! # Cost of displacement -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits
open Matrix OMinimal Formula Minimum Time NormalChart Blocks ScalarCounts

open Cost

/-- Lemma 3.37 (nri:debit), cost of displacement. Conclude by Lemma 3.36
at ν = ε/(1+2c), retaining the maximum of both diameters. -/
theorem cost_original : CostStatement := by
  intro C hp p K c R hK hc hr O hO ho H hH hu z hz j hj α W f hf hvel hw herr
  have hvisit := hH.trans hO
  obtain ⟨Γ,hΓ,hfinite,hsign⟩ := sign_pieces C hp hK hvisit hu hf
  have hloc := local_result C hc hr ho hz hj hvel hH hw herr hsign
  have hcont := profile_continuous C hvisit
  have hball : MapsTo (profile C) H (Metric.closedBall 0 K) :=
    fun _ ht ↦ Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le (hu _ ht))
  have hup (τ) (hτ : 0 < τ) : ∃ D ∈ C.𝓓, ∀ s ∈ H, ∀ t ∈ H ∩ Ici s,
      Icc s t ⊆ D ∩ H → W t - W s ≤ τ := by
    obtain ⟨D,hD,h⟩ := herr τ hτ
    refine ⟨D,hD,?_⟩
    rintro s _ t ⟨_,hst⟩ hI
    exact (h s (hI (left_mem_Icc.mpr hst)) t (hI (right_mem_Icc.mpr hst))).2 hst hI
  intro ε hε
  let ν := ε / (1 + 2 * c)
  have hn : 0 < ν := by unfold ν; positivity
  have he : (1 + 2 * c) * ν = ε := mul_div_cancel₀ _ (by positivity)
  obtain ⟨D,hD,hd⟩ := Grid.local_to_diameter C.k K c (zero_lt_one.trans_le hK) hc
    Γ hΓ hfinite C.J C.𝓓 C.time H (hvisit.trans (C.time.domain C.visits.1))
    (profile C) hcont hball W hup hloc ν hn
  obtain ⟨V,hV,hv⟩ := herr _ hn
  refine ⟨_,C.time.inter hD hV,?_⟩
  intro s hs t ht hst hI
  have h₁ : Icc s t ⊆ D ∩ H := fun _ hb ↦ ⟨(hI hb).1.1,(hI hb).2⟩
  have h₂ : Icc s t ⊆ V ∩ H := fun _ hb ↦ ⟨(hI hb).1.2,(hI hb).2⟩
  have h₃ := diameters C (z := z) (hcont.mono (h₁.trans inter_subset_right)) hn
    (fun b hb ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hv b (h₂ hb) b (h₂ hb)).1)
  linarith [hd _ hs _ ht hst h₁,mul_le_mul_of_nonneg_left h₃ hc.le]

#check @cost_original
#print axioms cost_original

end DefinableGradient.Visits
